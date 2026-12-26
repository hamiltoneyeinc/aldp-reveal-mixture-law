#!/usr/bin/env python3
"""Reproducible Calculator for the Reveal-Mixture Law under Approximate (eps, delta)-LDP.

Computes exact rational (Fraction) optimal subset size s*(k, R), pure-LDP ceiling C_k(R),
reveal-mixture posterior collision bound (1-delta)*C_k(R) + delta, Pearson chi^2 mutual
information ceiling, Bayes L^2 one-hot MMSE floor, averaged-collision Renyi-2 entropy floor,
continuous envelope, AND explicitly constructs and audits the full k x 2k cyclic s*-subset +
delta-reveal channel matrix in exact rational arithmetic (verifying every row sum, every
pairwise event-level (R, delta)-LDP discrepancy, and the exact column-averaged collision!).
"""
from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction


def subset_collision_q(k: int, s: int, R: Fraction) -> Fraction:
    Z = s * R + (k - s)
    return (s * R * R + (k - s)) / (Z * Z)


def optimal_subset_size_q(k: int, R: Fraction) -> int:
    if k < 2:
        raise ValueError("k must be >= 2")
    if R < Fraction(1):
        raise ValueError("R = exp(eps) must be >= 1")
    s = 1
    while s < k - 1 and (R * R) * s * (s + 1) <= (k - s) * (k - s - 1):
        s += 1
    return s


def compute_frontier(k: int, R_in: float | str | Fraction, delta_in: float | str | Fraction) -> dict[str, object]:
    R = R_in if isinstance(R_in, Fraction) else Fraction(str(R_in))
    delta = delta_in if isinstance(delta_in, Fraction) else Fraction(str(delta_in))
    if not (Fraction(0) <= delta <= Fraction(1)):
        raise ValueError("delta must lie in [0, 1]")
    s_star = optimal_subset_size_q(k, R)
    ck = subset_collision_q(k, s_star, R)
    coll_max = (Fraction(1) - delta) * ck + delta
    cont_env = (Fraction(1) - delta) * ((R + 1) ** 2 / (Fraction(4 * k) * R)) + delta

    # Explicitly construct and audit the full k x 2k cyclic s*-subset + delta-reveal matrix W!
    Z = s_star * R + (k - s_star)
    W = [[Fraction(0) for _ in range(2 * k)] for _ in range(k)]
    for i in range(k):
        W[i][i] = delta
    for y in range(k):
        for i in range(k):
            in_sub = ((i + k - y) % k) < s_star
            W[i][k + y] = (Fraction(1) - delta) * (R if in_sub else Fraction(1)) / Z

    # Independent matrix-level checks (exact rational, zero closed-form shortcut!)
    row_sums_ok = all(sum(W[i]) == Fraction(1) for i in range(k))
    max_pair_delta = Fraction(0)
    for i in range(k):
        for j in range(k):
            if i == j:
                continue
            d_ij = sum(max(Fraction(0), W[i][y] - R * W[j][y]) for y in range(2 * k))
            if d_ij > max_pair_delta:
                max_pair_delta = d_ij
    aldp_ok = max_pair_delta <= delta
    attained_coll = Fraction(0)
    for y in range(2 * k):
        cs = sum(W[i][y] for i in range(k))
        if cs > 0:
            attained_coll += sum(W[i][y] * W[i][y] for i in range(k)) / cs
    attained_coll /= Fraction(k)
    exact_attainment = (attained_coll == coll_max) and row_sums_ok and aldp_ok

    return {
        "inputs": {"k": k, "R_exact": str(R), "epsilon_float": round(math.log(float(R)), 8), "delta_exact": str(delta)},
        "optimal_subset_size_s_star": s_star,
        "pure_ldp_collision_Ck_R_exact": str(ck),
        "pure_ldp_collision_Ck_R": float(ck),
        "reveal_mixture_collision_max_exact": str(coll_max),
        "reveal_mixture_collision_max": float(coll_max),
        "pearson_chi2_mi_max": float(k * coll_max - 1),
        "bayes_l2_mmse_min": float((Fraction(1) - delta) * (Fraction(1) - ck)),
        "renyi2_averaged_collision_entropy_min_nats": -math.log(float(coll_max)),
        "continuous_envelope_upper": float(cont_env),
        "grr_threshold_R1_k": math.sqrt((k - 1) * (k - 2) / 2.0) if k >= 3 else 1.0,
        "explicit_2k_channel_audit": {
            "outputs": 2 * k,
            "row_sums_all_one": row_sums_ok,
            "max_event_delta_exact": str(max_pair_delta),
            "satisfies_event_aldp": aldp_ok,
            "attained_collision_exact": str(attained_coll),
            "matches_frontier_exactly": exact_attainment,
        },
        "zero_diag_non_decomp_delta": f"1/{k - 1}" if k >= 3 else None,
        "zero_diag_non_decomp_min_ratio": (k - 1) if k >= 3 else None,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Compute and audit exact Reveal-Mixture Law bounds for (k, eps/R, delta)-LDP.")
    ap.add_argument("--k", type=int, default=10, help="Alphabet size k >= 2")
    ap.add_argument("--R", type=str, default=None, help="Exact rational/decimal privacy ratio R = exp(eps) >= 1")
    ap.add_argument("--eps", type=float, default=None, help="Privacy budget eps >= 0 (sets R = exp(eps))")
    ap.add_argument("--delta", type=str, default="1/10", help="Exact rational/decimal failure probability delta in [0, 1]")
    args = ap.parse_args()
    R_val: str | float = args.R if args.R is not None else (math.exp(args.eps) if args.eps is not None else "2")
    print(json.dumps(compute_frontier(args.k, R_val, args.delta), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
