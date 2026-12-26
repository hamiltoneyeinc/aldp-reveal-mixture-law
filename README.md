# The Reveal-Mixture Law for Posterior Collision Information under Approximate Local Differential Privacy

**Author:** Christopher J. Hamilton, OD ([ORCID 0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Preprint PDF:** [paper/Hamilton_2026_ALDP_Reveal_Mixture_Law.pdf](paper/Hamilton_2026_ALDP_Reveal_Mixture_Law.pdf) (5 pages)  
**Zenodo Archive DOI:** [10.5281/zenodo.25645466](https://doi.org/10.5281/zenodo.25645466)  
**Release Tag:** `v1.0.0`

![Visual Proof Card](visual_proof_card.png)

## Abstract

We establish the exact sharp frontier for expected posterior collision probability under approximate (ε, δ)-local differential privacy across every finite alphabet size k ≥ 2, every privacy ratio R = exp(ε) ≥ 1, and every failure probability δ ∈ [0, 1]. For uniform input X and any finite-output (R, δ)-locally private channel W, we prove that

    E[ sum_{i=1..k} Pr(X = i | Y)^2 ]  ≤  (1 − δ) C_k(R) + δ,

where C_k(R) = max_{1 ≤ s < k} (s R² + k − s) / (s R + k − s)² is the pure-privacy subset ceiling. This sharp law yields immediate tight bounds on Pearson χ² mutual information, Bayesian one-hot L² minimum mean-squared error, and averaged-collision Rényi-2 conditional entropy. Exact equality is attained for all (k, R, δ) by a cyclic s*-subset and δ-reveal channel using only **2k output symbols** rather than C(k, s*).

The affine frontier holds even though (R, δ)-locally private channels need not decompose as convex combinations of a pure R-locally private channel and a residual channel: for every k ≥ 3 and R ≥ 1, the zero-diagonal uniform channel satisfies (R, 1/(k − 1))-local privacy yet admits zero pure-R-private mixture component (α ≥ 1, separation ratio α/δ ≥ k − 1). We also establish the exact adjacent subset-size transition criterion R² s(s + 1) ≤ (k − s)(k − s − 1) (implying the global Generalized Randomized Response threshold R ≥ sqrt((k − 1)(k − 2)/2)) and the universal continuous envelope C_k(R) ≤ (R + 1)² / (4 k R).

## Main Results & Explicit Formalization Scope

- **Proved unconditionally in pure-kernel Lean 4.33.1** (`lean/RevealMixtureALDP.lean`, 608 lines, 40 source declarations / 74 elaborated constants, 0 `sorry`, 0 `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, locked by `lean/LockRevealMixtureALDP.lean` with 9 definitional `rfl` locks and 13 public theorem type locks):
  1. `pointwise_posterior_defect_bound` — Pointwise posterior defect inequality (Theorem 1).
  2. `reveal_mixture_channel_law`, `posterior_collision_pos`, `pearson_chi2_mutual_info_bound`, `bayes_l2_mmse_floor`, `renyi2_collision_entropy_floor` — Channel collision frontier and rescaled information inequalities (Theorem 2).
  3. `cyclic_reveal_subset_attains_frontier` — Linear-alphabet 2k-output sharp attainment (Theorem 3).
  4. `zero_diagonal_non_decomposable` — Quantitative zero-diagonal non-decomposability separation for all k ≥ 3 and R ≥ 1 (Theorem 4).
  5. `optimal_subset_phase_transition` and `continuous_envelope_bound` — Adjacent subset-size phase-transition equivalence and universal continuous envelope (Theorem 5).
- **Elementary consequences derived in the manuscript text:** the standard uniform-prior information-measure identifications I_χ²(X; Y) = k Φ(W) − 1, MMSE_L²(X | Y) = 1 − Φ(W), and averaged-collision Rényi-2 conditional entropy H_2^(avg)(X | Y) = −ln Φ(W) (distinct from Arimoto's conditional Rényi entropy), together with the global unimodality square-root threshold R ≥ sqrt((k − 1)(k − 2)/2).

## Reproducible Verification

### 1. Run the standalone exact rational calculator & full k × 2k channel audit
```bash
python3 verification/reproducible_law_calculator.py --k 10 --R 4 --delta 0.1
```

### 2. Verify all 1,512 exact rational certificates with the blind GNU C99 `__int128` checker (< 0.1 s)
```bash
gcc -O2 -std=c99 -Wall -Wextra -Werror -o /tmp/tier_x_verifier2_aldp verification/tier_x_verifier2_aldp.c
/tmp/tier_x_verifier2_aldp verification/aldp_exact_certificates.dat
```

### 3. Replay all 6 `QF_NRA` SMT-LIB2 proofs in Z3 and cvc5
```bash
z3 verification/smt_formulas/s1_coeff_dominance_universal.smt2
cvc5 verification/smt_formulas/s1_coeff_dominance_universal.smt2
# Repeat for s2..s6 in verification/smt_formulas/ (all 6 return unsat)
```

### 4. Verify the standalone pure-kernel Lean 4.33.1 formalization (Mathlib v4.33.1)
```bash
lean --threads=1 -DwarningAsError=true -o build/RevealMixtureALDP.olean lean/RevealMixtureALDP.lean
leanchecker -v RevealMixtureALDP
lean --threads=1 -DwarningAsError=true -o build/LockRevealMixtureALDP.olean lean/LockRevealMixtureALDP.lean
leanchecker -v LockRevealMixtureALDP
```

### 5. Recompile the 5-page Typst manuscript and verify repository integrity
```bash
typst compile --root . paper/main.typ paper/Hamilton_2026_ALDP_Reveal_Mixture_Law.pdf
sha256sum -c --strict MANIFEST.sha256
```

## Repository Contents

- `paper/Hamilton_2026_ALDP_Reveal_Mixture_Law.pdf` — Compiled 5-page vector preprint PDF.
- `paper/main.typ` — Typst manuscript source (compiles against `figures/fig1_reveal_mixture_frontier.pdf`).
- `paper/zenodo.json` — Zenodo archive metadata.
- `figures/fig1_reveal_mixture_frontier.pdf` — Vector figure of the sharp affine frontier and exact subset-size phase boundaries.
- `visual_proof_card.png` — 1-image summary card of the law and five Lean 4 theorems.
- `lean/RevealMixtureALDP.lean` — Standalone pure-kernel Lean 4.33.1 proof (608 lines, 13 public theorems).
- `lean/LockRevealMixtureALDP.lean` — Definitional (`rfl`) body lock and public theorem type lock module (119 lines).
- `verification/tier_x_verifier2_aldp.c` — Zero-dependency blind GNU C99 `__int128` verifier.
- `verification/aldp_exact_certificates.dat` — 1,512 exact rational certificates across all theorem classes.
- `verification/reproducible_law_calculator.py` — Exact `Fraction` frontier calculator and explicit k × 2k cyclic channel matrix auditor.
- `verification/smt_formulas/` — Six `QF_NRA` SMT-LIB2 proofs verified `unsat` by Z3 5.4.1 and cvc5 1.4.2.
- `verification/receipts/verification_summary.json` — Sanitized verification summary with SHA-256 bindings.
- `MANIFEST.sha256` — Strict SHA-256 manifest covering every file in this repository.
- `LICENSE` (MIT for code) and `LICENSE-CC-BY-4.0.txt` (CC BY 4.0 for preprint and figures).

## Citation

```bibtex
@misc{hamilton2026aldprevealmixture,
  author       = {Hamilton, Christopher J.},
  title        = {The Reveal-Mixture Law for Posterior Collision Information under Approximate Local Differential Privacy},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25645466},
  url          = {https://doi.org/10.5281/zenodo.25645466}
}
```
