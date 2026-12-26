#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 Int;

typedef struct {
    Int num, den;
} Rat;

typedef struct {
    FILE *file;
    int next;
} Input;

enum { POINTWISE, ATTAIN, ZERODIAG, PHASE, RECORD_TYPES };

static const char *const tags[RECORD_TYPES] = {
    "POINTWISE", "ATTAIN", "ZERODIAG", "PHASE"
};
static const Rat zero = {0, 1}, one = {1, 1};
static size_t counts[RECORD_TYPES];
static size_t line = 1;

static int report(bool passed)
{
    printf("{\"pointwise_verified\":%zu,\"attain_verified\":%zu,"
           "\"zerodiag_verified\":%zu,\"phase_verified\":%zu,"
           "\"failures\":%d,\"all_verified\":%s}\n",
           counts[POINTWISE], counts[ATTAIN], counts[ZERODIAG], counts[PHASE],
           passed ? 0 : 1, passed ? "true" : "false");
    return passed ? 0 : 1;
}

static void require(bool condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "line %zu: %s\n", line, message);
        exit(report(false));
    }
}

static Int add_int(Int a, Int b)
{
    Int result;
    require(!__builtin_add_overflow(a, b, &result), "integer addition overflow");
    return result;
}

static Int mul_int(Int a, Int b)
{
    Int result;
    require(!__builtin_mul_overflow(a, b, &result), "integer multiplication overflow");
    return result;
}

static Int gcd(Int a, Int b)
{
    while (b != 0) {
        Int remainder = a % b;
        a = b;
        b = remainder;
    }
    return a;
}

static Rat fraction(Int num, Int den)
{
    require(den > 0, "zero denominator");
    Int common = gcd(num, den);
    return (Rat){num / common, den / common};
}

static Rat whole(Int value)
{
    return (Rat){value, 1};
}

static Rat combine(Rat a, Rat b, bool subtract)
{
    Int shared = gcd(a.den, b.den);
    Int left = mul_int(a.num, b.den / shared);
    Int right = mul_int(b.num, a.den / shared);
    require(!subtract || left >= right, "negative rational");
    Int num = subtract ? left - right : add_int(left, right);
    /* With reduced operands, only the shared factor can still cancel. */
    Int common = gcd(num, shared);
    return (Rat){num / common, mul_int(a.den / shared, b.den / common)};
}

static Rat add(Rat a, Rat b)
{
    return combine(a, b, false);
}

static Rat subtract(Rat a, Rat b)
{
    return combine(a, b, true);
}

static Rat multiply(Rat a, Rat b)
{
    Int left = gcd(a.num, b.den);
    Int right = gcd(b.num, a.den);
    return (Rat){mul_int(a.num / left, b.num / right),
                 mul_int(a.den / right, b.den / left)};
}

static Rat divide(Rat a, Rat b)
{
    require(b.num != 0, "division by zero");
    return multiply(a, (Rat){b.den, b.num});
}

static int compare(Rat a, Rat b)
{
    /* Compare continued fractions so comparisons need no cross products. */
    int sign = 1;
    for (;;) {
        Int left = a.num / a.den, right = b.num / b.den;
        if (left != right)
            return left > right ? sign : -sign;
        left = a.num % a.den;
        right = b.num % b.den;
        if (left == 0 || right == 0)
            return left == right ? 0 : (left == 0 ? -sign : sign);
        a = (Rat){a.den, left};
        b = (Rat){b.den, right};
        sign = -sign;
    }
}

static Rat square(Rat a)
{
    return multiply(a, a);
}

static Rat positive_difference(Rat a, Rat b)
{
    return compare(a, b) > 0 ? subtract(a, b) : zero;
}

static Rat max_rat(Rat a, Rat b)
{
    return compare(a, b) >= 0 ? a : b;
}

static Rat subset_mass(size_t k, size_t s, Rat r)
{
    return add(multiply(whole(s), r), whole(k - s));
}

static Rat subset_collision(size_t k, size_t s, Rat r)
{
    Rat numerator = add(multiply(whole(s), square(r)), whole(k - s));
    return divide(numerator, square(subset_mass(k, s, r)));
}

static Rat best_collision(size_t k, Rat r)
{
    Rat best = zero;
    for (size_t s = 1; s < k; ++s)
        best = max_rat(best, subset_collision(k, s, r));
    return best;
}

static Rat *allocate(size_t rows, size_t columns)
{
    require(rows <= SIZE_MAX / sizeof(Rat) / columns, "matrix size overflow");
    Rat *values = malloc(rows * columns * sizeof(*values));
    require(values != NULL, "allocation failed");
    return values;
}

static Rat channel_leakage(size_t k, size_t outputs, const Rat *w, Rat r)
{
    Rat worst = zero;
    for (size_t i = 0; i < k; ++i) {
        const Rat *row = w + i * outputs;
        Rat total = zero;
        for (size_t y = 0; y < outputs; ++y)
            total = add(total, row[y]);
        require(compare(total, one) == 0, "channel row does not sum to one");

        for (size_t j = 0; j < k; ++j) {
            const Rat *other = w + j * outputs;
            Rat event = zero;
            for (size_t y = 0; y < outputs; ++y)
                event = add(event, positive_difference(row[y], multiply(r, other[y])));
            worst = max_rat(worst, event);
        }
    }
    return worst;
}

static Rat posterior_collision(size_t k, size_t outputs, const Rat *w,
                               bool need_zero_min)
{
    Rat result = zero;
    for (size_t y = 0; y < outputs; ++y) {
        Rat mass = zero, squared = zero;
        bool has_zero = false;
        for (size_t i = 0; i < k; ++i) {
            Rat entry = w[i * outputs + y];
            has_zero = has_zero || entry.num == 0;
            mass = add(mass, entry);
            squared = add(squared, square(entry));
        }
        require(!need_zero_min || has_zero, "column minimum is positive");
        if (mass.num > 0)
            result = add(result, divide(squared, mass));
    }
    return divide(result, whole(k));
}

static void advance(Input *in)
{
    in->next = fgetc(in->file);
    require(in->next != EOF || !ferror(in->file), "input read failed");
}

static void skip_space(Input *in)
{
    while (in->next != '\n' && isspace(in->next))
        advance(in);
}

static Int read_integer(Input *in)
{
    skip_space(in);
    if (in->next == '+')
        advance(in);
    require(in->next >= '0' && in->next <= '9', "expected nonnegative integer");
    Int value = 0;
    do {
        value = add_int(mul_int(value, 10), in->next - '0');
        advance(in);
    } while (in->next >= '0' && in->next <= '9');
    require(in->next == EOF || isspace(in->next), "invalid integer token");
    return value;
}

static size_t read_size(Input *in)
{
    Int value = read_integer(in);
    require(value <= (Int)SIZE_MAX, "size exceeds platform limit");
    return (size_t)value;
}

static Rat read_fraction(Input *in)
{
    Int num = read_integer(in);
    return fraction(num, read_integer(in));
}

static int read_tag(Input *in)
{
    char tag[sizeof("POINTWISE") - 1];
    size_t length = 0;
    while (in->next != EOF && !isspace(in->next)) {
        require(length < sizeof(tag), "unknown record tag");
        tag[length++] = (char)in->next;
        advance(in);
    }
    for (int type = 0; type < RECORD_TYPES; ++type)
        if (length == strlen(tags[type]) && memcmp(tag, tags[type], length) == 0)
            return type;
    require(false, "unknown record tag");
    return -1;
}

static void verify_pointwise(Input *in, size_t k, Rat r)
{
    Rat *p = allocate(k, 1);
    Int total = 0;
    for (size_t i = 0; i < k; ++i) {
        p[i] = whole(read_integer(in));
        total = add_int(total, p[i].num);
    }
    require(total > 0, "zero total weight");
    for (size_t i = 0; i < k; ++i)
        p[i] = fraction(p[i].num, total);

    Rat collision = zero, divergence = zero;
    for (size_t j = 0; j < k; ++j) {
        collision = add(collision, square(p[j]));
        Rat scaled = multiply(r, p[j]);
        for (size_t i = 0; i < k; ++i)
            divergence = add(divergence, positive_difference(p[i], scaled));
    }
    free(p);
    Rat best = best_collision(k, r);
    Rat slope = divide(subtract(one, best), whole(k - 1));
    require(compare(collision, add(best, multiply(slope, divergence))) <= 0,
            "pointwise collision bound failed");
}

static void verify_attain(size_t k, size_t s, Rat r, Rat delta)
{
    require(compare(delta, one) <= 0, "delta exceeds one");
    require(k <= SIZE_MAX / 2, "output count overflow");
    size_t outputs = 2 * k;
    Rat *w = allocate(k, outputs);
    Rat best = best_collision(k, r);
    require(compare(subset_collision(k, s, r), best) == 0, "subset is not optimal");

    Rat pure_weight = subtract(one, delta);
    Rat low = divide(pure_weight, subset_mass(k, s, r));
    Rat high = multiply(r, low);
    for (size_t i = 0; i < k; ++i) {
        Rat *row = w + i * outputs;
        for (size_t y = 0; y < k; ++y) {
            size_t offset = i >= y ? i - y : k - (y - i);
            row[y] = offset < s ? high : low;
            row[k + y] = i == y ? delta : zero;
        }
    }
    require(compare(channel_leakage(k, outputs, w, r), delta) <= 0,
            "attainment channel exceeds delta");
    Rat collision = posterior_collision(k, outputs, w, false);
    free(w);
    require(compare(collision, add(multiply(pure_weight, best), delta)) == 0,
            "attainment collision equality failed");
}

static void verify_zerodiag(size_t k, Rat r)
{
    Rat delta = fraction(1, k - 1);
    Rat *w = allocate(k, k);
    for (size_t i = 0; i < k; ++i)
        for (size_t y = 0; y < k; ++y)
            w[i * k + y] = i == y ? zero : delta;

    require(compare(channel_leakage(k, k, w, r), delta) == 0,
            "zero-diagonal leakage equality failed");
    Rat collision = posterior_collision(k, k, w, true);
    free(w);
    require(compare(collision, delta) == 0, "zero-diagonal collision equality failed");
    Rat best = best_collision(k, r);
    require(compare(collision, add(multiply(subtract(one, delta), best), delta)) <= 0,
            "zero-diagonal collision bound failed");
}

static void verify_phase(size_t k, size_t s, Rat r)
{
    bool rises = compare(subset_collision(k, s + 1, r), subset_collision(k, s, r)) >= 0;
    Rat left = multiply(square(r), multiply(whole(s), whole(s + 1)));
    Rat right = multiply(whole(k - s), whole(k - s - 1));
    require(rises == (compare(left, right) <= 0), "adjacent-subset equivalence failed");
    Rat envelope = divide(square(add(r, one)), multiply(whole(4), multiply(whole(k), r)));
    require(compare(best_collision(k, r), envelope) <= 0, "continuous envelope failed");
}

static void verify_record(Input *in, int type)
{
    size_t k = read_size(in);
    require(k >= (type == ZERODIAG || type == PHASE ? 3u : 2u), "k is too small");
    size_t s = 0;
    if (type == ATTAIN || type == PHASE) {
        s = read_size(in);
        require(s >= 1 && s < k - (type == PHASE), "subset size out of range");
    }
    Rat r = read_fraction(in);
    require(compare(r, one) >= (type == PHASE), "R is out of range");
    switch (type) {
    case POINTWISE: verify_pointwise(in, k, r); break;
    case ATTAIN: verify_attain(k, s, r, read_fraction(in)); break;
    case ZERODIAG: verify_zerodiag(k, r); break;
    case PHASE: verify_phase(k, s, r); break;
    }
    skip_space(in);
    require(in->next == '\n' || in->next == EOF, "trailing fields");
    require(counts[type] < SIZE_MAX, "record count overflow");
    ++counts[type];
}

int main(int argc, char **argv)
{
    require(argc >= 2, "usage: tier_x_verifier2_aldp CERTIFICATE_FILE");
    Input in = {fopen(argv[1], "r"), 0};
    require(in.file != NULL, "cannot open certificate file");
    advance(&in);
    bool seen_record = false;
    while (in.next != EOF) {
        skip_space(&in);
        if (in.next != '\n' && in.next != EOF) {
            verify_record(&in, read_tag(&in));
            seen_record = true;
        }
        if (in.next == '\n') {
            require(line < SIZE_MAX, "line count overflow");
            ++line;
            advance(&in);
        }
    }
    require(fclose(in.file) == 0, "input close failed");
    require(seen_record, "input contains no records");
    return report(true);
}
