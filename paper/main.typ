#set document(
  title: "The Reveal-Mixture Law for Posterior Collision Information under Approximate Local Differential Privacy",
  author: "Christopher J. Hamilton",
)
#set page(
  paper: "us-letter",
  margin: (x: 0.80in, y: 0.72in),
  numbering: "1",
)
#set text(font: "Liberation Serif", size: 9.5pt, fill: rgb("#111827"))
#set par(justify: true, leading: 0.55em)
#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): it => {
  v(0.8em, weak: true)
  text(font: "Liberation Sans", size: 12pt, weight: "bold", fill: rgb("#0f172a"), it)
  v(0.35em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.6em, weak: true)
  text(font: "Liberation Sans", size: 10.5pt, weight: "bold", fill: rgb("#1e293b"), it)
  v(0.25em, weak: true)
}

#let thmbox(title, body) = block(
  width: 100%,
  inset: (x: 10pt, y: 8pt),
  radius: 3pt,
  fill: rgb("#f8fafc"),
  stroke: (left: 2.5pt + rgb("#1b4f72"), rest: 0.5pt + rgb("#cbd5e1")),
  breakable: true,
)[
  #text(font: "Liberation Sans", weight: "bold", fill: rgb("#0f172a"), title)
  #h(0.35em)
  #body
]

#align(center)[
  #text(font: "Liberation Sans", size: 15.5pt, weight: "bold", fill: rgb("#0f172a"))[
    The Reveal-Mixture Law for Posterior Collision Information\ under Approximate Local Differential Privacy
  ]
  #v(0.55em)
  #text(size: 10.5pt, weight: "semibold")[Christopher J. Hamilton]
  #v(0.2em)
  #text(size: 9pt, fill: rgb("#475569"))[
    Independent Researcher, Tampa, FL, USA · ORCID: 0009-0007-5367-8615 · December 25, 2026
  ]
]

#v(0.6em)
#block(
  width: 100%,
  inset: (x: 14pt, y: 9pt),
  fill: rgb("#f1f5f9"),
  radius: 3pt,
)[
  #text(font: "Liberation Sans", size: 9.5pt, weight: "bold")[Abstract.] #h(0.3em)
  #text(size: 9.5pt)[
    We establish the exact sharp frontier for expected posterior collision probability under approximate $(epsilon, delta)$-local differential privacy across every finite alphabet size $k >= 2$, every privacy ratio $R = e^epsilon >= 1$, and every failure probability $delta in [0, 1]$. For uniform input $X$ and any finite-output $(R, delta)$-locally private channel $W$, we prove that
    $EE [sum_(i=1)^k Pr(X = i | Y)^2] <= (1 - delta) C_k (R) + delta$,
    where $C_k (R) = max_(1 <= s < k) (s R^2 + k - s) / (s R + k - s)^2$ is the pure-privacy subset ceiling. This sharp law yields immediate tight bounds on Pearson $chi^2$ mutual information, Bayesian one-hot $L^2$ minimum mean-squared error, and averaged-collision Rényi-2 conditional entropy. Exact equality is attained for all $(k, R, delta)$ by a cyclic $s^*$-subset and $delta$-reveal channel using only $2k$ output symbols rather than $binom(k, s^*)$. The affine frontier holds even though $(R, delta)$-locally private channels need not decompose as convex combinations of a pure $R$-locally private channel and a residual channel: for every $k >= 3$ and $R >= 1$, the zero-diagonal uniform channel satisfies $(R, 1/(k-1))$-local privacy yet admits zero pure-$R$-private mixture component ($alpha >= 1$, separation ratio $alpha / delta >= k - 1$). We also establish the exact adjacent subset-size transition criterion $R^2 s(s+1) <= (k-s)(k-s-1)$ (implying the global Randomized Response threshold $R >= sqrt(((k-1)(k-2))/2)$) and the universal continuous envelope $C_k (R) <= (R+1)^2 / (4 k R)$. The pointwise defect bound, channel collision law, rescaled information inequalities, $2k$-output attainment, zero-diagonal separation, adjacent-subset criterion, continuous envelope, nine definitional `rfl` locks, and thirteen public theorem types are proved unconditionally in pure-kernel Lean 4.33.1 (`RevealMixtureALDP`, 74 elaborated constants across 40 source declarations, plus `LockRevealMixtureALDP`, standard axioms only), while the textbook information-measure identifications and global square-root threshold are elementary consequences derived in the text. Results are cross-checked by dual Z3/cvc5 SMT proofs and dual Python/GNU C99 exact rational verifiers across 1,512 certificates.
  ]
]

= Introduction

Local differential privacy (LDP) constrains every user's randomized report $Y = W(X)$ before data collection. Under pure $epsilon$-LDP ($delta = 0$, with $R = e^epsilon >= 1$), extremal mechanisms for discrete utility maximization reduce via linear programming to staircase channels [1], and symmetric subset-selection mechanisms achieve optimal discrete estimation risk across intermediate privacy regimes [3]. In practical protocols and sparse-support randomizers, however, approximate $(epsilon, delta)$-LDP allows an additive failure probability $delta in [0, 1]$ per output event:
$ sum_(y in S) W(y | i) <= R sum_(y in S) W(y | j) + delta quad forall S subset.eq cal(Y), space forall i, j in {1, ..., k}. $ <eq-aldp>

When $k = 2$, every approximate two-input mechanism is a post-processing of a canonical binary reveal-mixture channel [2], so any jointly convex posterior utility is bounded immediately by an affine combination of the pure endpoint and the trivial reveal endpoint. For $k >= 3$ and $delta > 0$, this reduction fails because support-mismatched local channels satisfy approximate LDP without admitting a common pure-LDP base [7, 8]. Existing approximate-to-pure conversions incur constant-factor losses [4], while $f$-divergence contraction characterizations [5, 6] bound worst-case divergence ratios rather than the exact uniform-prior posterior collision functional.

This paper closes that gap across all $(k, R, delta)$ with a self-contained algebraic proof that bypasses channel decomposition entirely. Instead of decomposing the channel $W$, we prove a sharp pointwise inequality on every posterior probability vector $p in Delta_k$ linking its squared $ell_2$ collision norm to its pairwise $R$-likelihood defect $D_R (p) = sum_(i,j) max(p_i - R p_j, 0)$, and average the resulting certificate over all output columns of $W$.

#figure(
  image("../figures/fig1_reveal_mixture_frontier.pdf", width: 95%),
  caption: [Exact Reveal-Mixture Law at $k = 10$ (Panel A) showing the sharp affine frontier $(1-delta)C_k (R) + delta$ attained by $2k$-output cyclic subset-reveal channels against the loose additive bound $C_k (R) + delta$, the violated pure-LDP baseline $C_k (R)$, and the non-decomposable zero-diagonal channel $W_("ZD")$ at $delta = 1/9$; and exact subset-size phase boundaries $R_s (k)$ across alphabet sizes $k = 3$–$40$ (Panel B).],
) <fig-frontier>

As shown in @fig-frontier, the exact frontier cuts strictly below the naive additive bound $C_k (R) + delta$ by $delta C_k (R)$ across every $delta in (0, 1)$, while the optimal subset size $s^*(k, R)$ undergoes discrete phase transitions along exact algebraic curves $R_s (k)$ until Generalized Randomized Response ($s^* = 1$) becomes globally optimal for $R >= sqrt(((k-1)(k-2))/2)$.

= Main Theorems

Let $k >= 2$ be an integer, $R >= 1$, and $delta in [0, 1]$. For each integer $s$ with $1 <= s < k$, define the $s$-subset collision value and the pure-privacy collision ceiling by
$ C_(k,s) (R) := (s R^2 + k - s) / (s R + k - s)^2, quad C_k (R) := max_(1 <= s < k) C_(k,s) (R). $
For any vector $p in RR^k$, define its $R$-defect by $D_R (p) := sum_(i=1)^k sum_(j=1)^k max(p_i - R p_j, 0)$. For a finite output alphabet $cal(Y)$ and row-stochastic channel $W : {1, ..., k} times cal(Y) -> RR_(>= 0)$, let $X ~ "Unif"({1, ..., k})$ and define expected posterior collision under the zero-column convention $0 / 0 = 0$ by
$ Phi(W) := 1/k sum_(y in cal(Y)) (sum_(i=1)^k W(y | i)^2) / (sum_(i=1)^k W(y | i)). $

#thmbox("Theorem 1 (Pointwise Posterior Defect Law).")[
  For every integer $k >= 2$, every real $R >= 1$, and every probability vector $p in Delta_k$ ($p_i >= 0$, $sum_i p_i = 1$),
  $ sum_(i=1)^k p_i^2 <= C_k (R) + (1 - C_k (R)) / (k - 1) D_R (p). $ <eq-pointwise>
]

#thmbox("Theorem 2 (Reveal-Mixture Channel Law and Corollaries).")[
  For every $k >= 2$, every finite output alphabet $cal(Y)$, every $R >= 1$, every $delta in [0, 1]$, and every row-stochastic channel $W$ satisfying @eq-aldp,
  $ 1/k <= Phi(W) <= (1 - delta) C_k (R) + delta. $ <eq-channel>
  Consequently, via the standard uniform-prior identities $I_(chi^2)(X; Y) = k Phi(W) - 1$, $"MMSE"_(L^2)(X | Y) = 1 - Phi(W)$, and the averaged-collision Rényi-2 conditional entropy $H_2^(("avg"))(X | Y) := -ln Phi(W)$ (distinct from Arimoto's conditional Rényi entropy),
  $ I_(chi^2)(X; Y) <= k[(1 - delta) C_k (R) + delta] - 1, $
  $ "MMSE"_(L^2)(X | Y) >= (1 - delta)(1 - C_k (R)), $
  $ H_2^(("avg"))(X | Y) >= -ln[(1 - delta) C_k (R) + delta]. $
]

#thmbox("Theorem 3 (Linear-Alphabet Sharp Attainment).")[
  For every $k >= 2$, every $R >= 1$, and every $delta in [0, 1]$, there exists an explicit row-stochastic $(R, delta)$-LDP channel $W : {1, ..., k} times {0, ..., 2k - 1} -> RR_(>= 0)$ with only $2k$ outputs that attains exact equality $Phi(W) = (1 - delta) C_k (R) + delta$.
]

#thmbox("Theorem 4 (Unbounded Non-Decomposability Separation).")[
  For every $k >= 3$ and every $R >= 1$, define the zero-diagonal uniform channel $W_("ZD")(y | i) = 0$ if $i = y$ and $1/(k - 1)$ otherwise. Then $W_("ZD")$ is row-stochastic and satisfies $(R, 1/(k - 1))$-LDP. Yet for any $alpha >= 0$, any row-stochastic pure $(R, 0)$-LDP channel $P$, and any entrywise nonnegative residual $L$ satisfying $W_("ZD") = (1 - alpha) P + alpha L$, we necessarily have $alpha >= 1$.
]

#thmbox("Theorem 5 (Subset Phase Transitions and Continuous Envelope).")[
  For every integer $k >= 2$, every $1 <= s <= k - 2$, and every $R > 1$,
  $ C_(k, s) (R) <= C_(k, s+1) (R) <==> R^2 s(s + 1) <= (k - s)(k - s - 1). $ <eq-phase>
  Because the ratio $((k - s)(k - s - 1))/(s(s + 1))$ decreases strictly with $s$, $C_(k, s) (R)$ is unimodal in $s$, so $s^*(k, R)$ switches to $s^* = 1$ (Generalized Randomized Response) if and only if $R >= sqrt(((k - 1)(k - 2)) / 2)$. Moreover, for every $k >= 2$ and every $R >= 1$,
  $ C_k (R) <= (R + 1)^2 / (4 k R). $ <eq-envelope>
]

= Proof Architecture

Every theorem above is proved without convex-duality black boxes, measure theory, or external finite catalogs. The complete proof requires four elementary algebraic steps, each mirrored directly in our formal Lean 4.33.1 development.

== Pointwise Certificate

For a fixed probability vector $p in Delta_k$, consider the continuous scalar function
$ f(t) := sum_(i=1)^k max(t - p_i, 0) - R sum_(i=1)^k max(p_i - t, 0). $
Since $f(0) <= 0$ and $f(1) >= 0$, the Intermediate Value Theorem on $[0, 1]$ yields a threshold $t in [0, 1]$ with $f(t) = 0$. Setting $H := {i : t < p_i}$ gives the exact balance identity $sum_(j in.not H) (t - p_j) = R sum_(i in H) (p_i - t)$. If $H$ is empty, then $p_i <= t <= 1/k$ for all $i$, so $sum_i p_i^2 <= t <= 1/k <= C_k (R)$ immediately.

When $H$ is nonempty with cardinality $s = |H|$, balance forces $H^c$ to be nonempty as well, so $1 <= s < k$. Setting $Z := s R + (k - s) > 0$ and $A := sum_(i in H)(p_i - t) > 0$, summing the balance identity with $sum_i p_i = 1$ gives $Z t = 1 + (R - 1) sum_(i in H) p_i <= R$. Expanding the cross-sum yields the exact bilinear identity
$ sum_(i in H) sum_(j in.not H) (p_i - t)(t - p_j)(p_i - R p_j) = R A (sum_(i=1)^k p_i^2 - t). $
Because $0 <= p_i - t <= A$ and $Z(t - p_j) <= Z t <= R$, every pair weight obeys $Z (p_i - t)(t - p_j) <= R A$, yielding
$ Z (sum_(i=1)^k p_i^2 - t) <= sum_(i in H) sum_(j in.not H) max(p_i - R p_j, 0) <= D_R (p). $
Similarly, multiplying $Z t = 1 + (R - 1) sum_(i in H) p_i$ by $Z$ and subtracting $s R^2 + (k - s)$ yields
$ Z^2 t - (s R^2 + k - s) = (R - 1) sum_(i in H) sum_(j in.not H) (p_i - R p_j) <= (R - 1) D_R (p). $
Combining both bounds gives $Z^2 sum_i p_i^2 <= s R^2 + (k - s) + (Z + R - 1) D_R (p)$. Clearing positive denominators $(k - 1) Z^2$ against the target coefficient $(1 - C_(k,s) (R))/(k - 1)$ leaves the exact nonnegative polynomial slack $(R - 1)(s - 1)(Z - 1) D_R (p) >= 0$. Finally, because diagonal terms satisfy $p_i - R p_i <= 0$, we have $D_R (p) <= (k - 1) sum_i p_i = k - 1$, so replacing $C_(k,s) (R)$ by $C_k (R) >= C_(k,s) (R)$ preserves the inequality and proves @eq-pointwise.

== Channel Law and Separation

For any finite channel $W$, the event-level privacy condition @eq-aldp is equivalent to $sum_y max(W(y | i) - R W(y | j), 0) <= delta$ for all $i, j$, because the threshold event $S_(i,j) = {y : W(y | i) > R W(y | j)}$ maximizes the difference. Summing over all $k(k - 1)$ ordered distinct pairs $(i, j)$ gives $sum_y D_R (W(y | dot)) <= k(k - 1) delta$. Scaling @eq-pointwise by each column sum $m_y = sum_i W(y | i)$ (handling $m_y = 0$ identically as $0 <= 0$) and summing over $y in cal(Y)$ immediately proves @eq-channel. The lower bound $Phi(W) >= 1/k$ follows from Cauchy–Schwarz on each nonzero column, making $-ln Phi(W)$ unconditional.

For Theorem 3, pick $s^*$ attaining $C_k (R)$ and define `cyclicSubsetRevealChannel` on $2k$ outputs: for $0 <= y < k$, set $W(y | i) = delta bold(1)_(i = y)$; for $k <= y < 2k$, set $W(y | i) = (1 - delta) R / Z$ when $(i + k - (y - k)) mod k < s^*$ and $(1 - delta) / Z$ otherwise. Cyclic translation invariance makes every row sum equal to $1$ and every cyclic column carry exactly $s^*$ entries of $(1 - delta) R / Z$ and $k - s^*$ entries of $(1 - delta) / Z$, attaining $(1 - delta) C_k (R) + delta$ with linear output alphabet size $2k$.

For Theorem 4 (making quantitative the support-mismatch incompatibility noted in [7, 8]), $W_("ZD")$ is row-stochastic and achieves maximum pairwise positive discrepancy $1/(k - 1)$ on the single coordinate $y = j$. Suppose $W_("ZD") = (1 - alpha) P + alpha L$ with $0 <= alpha < 1$, $P$ pure $(R, 0)$-LDP, and $L >= 0$. Evaluating on the diagonal $i = y$ forces $(1 - alpha) P(y | y) = 0$, hence $P(y | y) = 0$ for every $y$. Applying pure $(R, 0)$-LDP to the singleton event ${y}$ then yields $P(y | i) <= R P(y | y) = 0$ for all $i, y$, contradicting row-stochasticity $sum_y P(y | 1) = 1$. Thus $alpha >= 1$ for every $k >= 3$ and $R >= 1$, giving an unbounded separation ratio $alpha / delta >= k - 1$.

For Theorem 5, clearing the positive squared denominators of $C_(k, s+1) (R) - C_(k, s) (R)$ factors out $(R - 1)^2 > 0$, yielding @eq-phase directly; since $((k-s)(k-s-1))/(s(s+1))$ strictly decreases in $s$, unimodality and the global GRR threshold $R >= sqrt(((k-1)(k-2))/2)$ follow immediately. Clearing denominators in @eq-envelope leaves the single square $[(R + 1)(s R + k - s) - 2 k R]^2 >= 0$.

= Formal Verification and Validation

We formalize all core definitions and kernel-checked inequalities in standalone pure-kernel Lean 4.33.1 (`RevealMixtureALDP.lean`, 608 lines: 40 source declarations elaborating to 74 kernel constants) paired with a separate definitional and type-signature lock module (`LockRevealMixtureALDP.lean`, 119 lines). Specifically, Lean proves unconditionally: `pointwise_posterior_defect_bound` (Theorem 1), `reveal_mixture_channel_law`, `posterior_collision_pos`, and the three rescaled inequalities `pearson_chi2_mutual_info_bound`, `bayes_l2_mmse_floor`, and `renyi2_collision_entropy_floor` (Theorem 2), `cyclic_reveal_subset_attains_frontier` (Theorem 3), `zero_diagonal_non_decomposable` (Theorem 4), and `optimal_subset_phase_transition` plus `continuous_envelope_bound` (Theorem 5). The textbook uniform-prior information-measure identifications ($I_(chi^2) = k Phi - 1$, $"MMSE"_(L^2) = 1 - Phi$, $H_2^(("avg")) = -ln Phi$) and the global unimodality square-root threshold are elementary consequences stated in the text rather than separate Lean definitions. The lock module pins all nine definitions via definitional equality (`rfl`) and all thirteen public theorem types, and rejects both a weakened-conclusion mutant and a dropped-hypothesis mutant with compiler type-mismatch errors. Both modules pass `-DwarningAsError=true`, standalone `leanchecker -v` kernel replay, an exhaustive `collectAxioms` audit across every constant in both modules confirming only `{propext, Classical.choice, Quot.sound}`, and static guards verifying zero totalized division or natural-subtraction defects.

#figure(
  table(
    columns: (auto, auto, auto, auto),
    inset: (x: 6pt, y: 4.5pt),
    stroke: none,
    align: (left, left, right, left),
    table.hline(stroke: 1.1pt),
    table.header([*Verification Layer*], [*Scope*], [*Result*], [*Artifact / Oracle*]),
    table.hline(stroke: 0.6pt),
    [Lean 4.33.1 Pure Kernel], [74+22 constants, 13 thms, 9 `rfl` locks], [PASS (0 `sorry`)], [`RevealMixtureALDP` + `Lock` + `leanchecker`],
    [Lock Negative Mutants], [2 mutated locks (weak / drop hyp)], [2 / 2 rejected], [Type-mismatch failure in `LockRevealMixtureALDP`],
    [Dual SMT (`QF_NRA`)], [4 universal + 2 fixed-$k$ ($k = 3, 4$)], [6 / 6 `unsat`], [Z3 5.4.1 + cvc5 1.4.2 (libpoly CAD)],
    [Dual Exact Rational], [1,512 records (4 theorem classes)], [0 failures], [Python `Fraction` + blind GNU C99 `__int128`],
    [4-Arm Formula Benchmark], [40 $(k, R, delta)$ cases vs Thm 3], [0.000% slack], [vs 40/40 pure violations; 7.46% additive slack],
    [Frozen Large-$k$ Transfer], [160 channels ($k = 12$–$100$, 5 fams)], [0 violations], [Max excess $1.67 times 10^(-16)$; 32/32 tight hits],
    [Adversarial Sweep], [220k float64 C + 500 `Fraction` + 120 NM], [0 violations], [Exact rational & float64 max excess $= 0$],
    table.hline(stroke: 1.1pt),
  ),
  caption: [Summary of clean-room multi-tier verification, baseline comparison, and frozen out-of-sample transfer results for the Reveal-Mixture Law.],
) <tab-verif>

As detailed in @tab-verif, independent zero-shared-code verification confirms exact agreement across three independent tiers (Lean kernel, exact rational Python and GNU C99, and dual Z3/cvc5 SMT) in a clean-room `env -i` replay. In the 4-arm formula comparison against the attained Theorem 3 optimum across 40 operating points ($k in {4, 6, 8, 10, 20}$, $R in {1.5, 2, 3, 5}$, $delta in {0.05, 0.25}$), the pure-LDP baseline $C_k (R)$ violates the attained optimum on 40/40 cases (mean error 39.27%), the $s = 1$ GRR reveal-mixture violates 30/40 cases (max violation 0.0128), and the naive additive bound $C_k (R) + delta$ remains strictly loose (mean slack 7.46%, max slack 18.92%), whereas @eq-channel achieves zero violations and 0.000% slack against the attained cyclic channel. On the pre-hashed frozen large-alphabet transfer benchmark ($k in {12, 16, 20, 26, 32, 50, 64, 100}$, 160 channels across GRR-reveal, cyclic subset-reveal, zero-diagonal non-decomposable, bucketed OUE with support zeros, and truncated discrete Laplace mechanisms), all four transferred metrics—posterior collision, Pearson $chi^2$ mutual information, Bayes $L^2$ MMSE, and averaged-collision Rényi-2 entropy—hold without exception.

#figure(
  table(
    columns: (auto, auto, auto, auto, auto, auto),
    inset: (x: 6pt, y: 4.5pt),
    stroke: none,
    align: (right, right, right, right, right, right),
    table.hline(stroke: 1.1pt),
    table.header([*$k$*], [*$R$*], [*$delta$*], [*$s^*$*], [*Exact $(1-delta)C_k (R)+delta$*], [*Naive $C_k (R)+delta$*]),
    table.hline(stroke: 0.6pt),
    [3], [2.0], [0.10], [1], [0.437500], [0.475000],
    [4], [3.0], [0.10], [1], [0.400000], [0.433333],
    [10], [2.0], [0.10], [3], [0.201183], [0.212426],
    [10], [4.0], [0.10], [2], [0.240625], [0.256250],
    [26], [3.0], [0.10], [7], [0.146125], [0.151250],
    [50], [2.0], [0.25], [17], [0.266875], [0.272499],
    [100], [5.0], [0.10], [17], [0.116199], [0.117999],
    table.hline(stroke: 1.1pt),
  ),
  caption: [Representative values from `reproducible_law_calculator.py` comparing the sharp Reveal-Mixture Law ceiling against the naive additive bound and showing the optimal cyclic subset size $s^*(k, R)$.],
) <tab-examples>

@tab-examples illustrates exact numerical evaluations across small and large alphabets, including the $k = 10, R = 4, delta = 0.1$ operating point where $(R + 1) = 5$ divides $k = 10$ and $C_(10) (4) = 5/32 = 0.15625$ meets the continuous envelope $(R + 1)^2 / (4 k R)$ with equality.

= Conclusion

The Reveal-Mixture Law resolves the exact uniform-prior posterior collision, Pearson $chi^2$ mutual information, Bayesian $L^2$ MMSE, and averaged-collision Rényi-2 entropy limits of approximate $(epsilon, delta)$-local differential privacy for all finite alphabets $k >= 2$, all $R >= 1$, and all $delta in [0, 1]$, with a linear $2k$-output achieving mechanism and an explicit machine-checked witness showing why pure-LDP mixture decomposition fails for every $k >= 3$. Open directions include extending the pointwise defect certificate to non-uniform priors and general Rényi orders $alpha != 2$.

= References

#set par(hanging-indent: 1.4em, first-line-indent: 0pt)
#text(size: 9pt)[
  [1] P. Kairouz, S. Oh, and P. Viswanath, "Extremal mechanisms for local differential privacy," _Journal of Machine Learning Research_, vol. 17, no. 17, pp. 1–51, 2016.

  [2] P. Kairouz, S. Oh, and P. Viswanath, "The composition theorem for differential privacy," _IEEE Transactions on Information Theory_, vol. 63, no. 6, pp. 4037–4049, 2017.

  [3] M. Ye and A. Barg, "Optimal schemes for discrete distribution estimation under locally differential privacy," _IEEE Transactions on Information Theory_, vol. 64, no. 8, pp. 5662–5676, 2018.

  [4] M. Bun, J. Nelson, and U. Stemmer, "Heavy hitters and the structure of local privacy," in _Proceedings of ACM PODS_, pp. 435–447, 2018.

  [5] S. Asoodeh, M. Aliakbarpour, and F. P. Calmon, "Local differential privacy is equivalent to contraction of an $f$-divergence," in _Proceedings of IEEE ISIT_, pp. 545–550, 2021.

  [6] B. Zamanlooy and S. Asoodeh, "Strong data processing inequalities for locally differentially private mechanisms," in _Proceedings of IEEE ISIT_, 2023.

  [7] A. Zamani, P. Sadeghi, and M. Skoglund, "Sparse kernel mechanisms for locally differentially private discrete channels," arXiv:2610.07993v1, October 2026.

  [8] A. Zamani, P. Sadeghi, and M. Skoglund, "Support-constrained local randomizers for robust private distribution learning," arXiv:2611.30812v1, November 2026.
]
