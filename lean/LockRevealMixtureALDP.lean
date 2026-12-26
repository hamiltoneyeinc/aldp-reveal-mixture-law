import RevealMixtureALDP

open Finset RevealMixtureALDP

namespace LockRevealMixtureALDP

theorem subsetCollision_def : @subsetCollision = fun (k s : ℕ) (R : ℝ) =>
    ((s : ℝ) * R ^ 2 + ((k : ℝ) - (s : ℝ))) /
      ((s : ℝ) * R + ((k : ℝ) - (s : ℝ))) ^ 2 := rfl

theorem Ck_def : @Ck = fun (k : ℕ) (R : ℝ) =>
    if h : (Ico 1 k).Nonempty then (Ico 1 k).sup' h (fun s => subsetCollision k s R)
    else 0 := rfl

theorem defect_def : @defect = fun (k : ℕ) (R : ℝ) (p : Fin k → ℝ) =>
    ∑ i : Fin k, ∑ j : Fin k, max ((p i) - R * p j) 0 := rfl

theorem IsProbVec_def : @IsProbVec = fun {k : ℕ} (p : Fin k → ℝ) =>
    (∀ i, 0 ≤ p i) ∧ (∑ i : Fin k, p i) = 1 := rfl

theorem IsRowStochastic_def : @IsRowStochastic =
    fun {k : ℕ} {Y : Type*} [Fintype Y] (W : Fin k → Y → ℝ) =>
      (∀ i y, 0 ≤ W i y) ∧ (∀ i, (∑ y : Y, W i y) = 1) := rfl

theorem IsEventALDP_def : @IsEventALDP =
    fun {k : ℕ} {Y : Type*} [Fintype Y] (R δ : ℝ) (W : Fin k → Y → ℝ) =>
      ∀ (S : Finset Y) (i j : Fin k), (∑ y ∈ S, W i y) ≤ R * (∑ y ∈ S, W j y) + δ := rfl

theorem posteriorCollision_def : @posteriorCollision =
    fun {k : ℕ} {Y : Type*} [Fintype Y] (W : Fin k → Y → ℝ) =>
      ((1 : ℝ) / ↑k) * ∑ y : Y, (∑ i : Fin k, W i y ^ 2) / ∑ i : Fin k, W i y := rfl

theorem zeroDiagChannel_def : @zeroDiagChannel = fun (k : ℕ) (i y : Fin k) =>
    if i = y then 0 else 1 / ((k : ℝ) - 1) := rfl

theorem cyclicSubsetRevealChannel_def : @cyclicSubsetRevealChannel =
    fun (k s : ℕ) (R δ : ℝ) (i : Fin k) (y : Fin (2 * k)) =>
      if y.val < k then (if i.val = y.val then δ else 0)
      else (1 - δ) * (if (i.val + k - ((y.val) - k)) % k < s then R else 1) /
        ((s : ℝ) * R + ((k : ℝ) - (s : ℝ))) := rfl

theorem posteriorCollision_guarded_type :
    ∀ {k : ℕ} {Y : Type*} [Fintype Y] (W : Fin k → Y → ℝ),
      posteriorCollision W = ((1 : ℝ) / ↑k) * ∑ y : Y,
        if (∑ i, W i y) = 0 then 0 else (∑ i, W i y ^ 2) / ∑ i, W i y :=
  @posteriorCollision_guarded

theorem subsetCollision_le_Ck_type :
    ∀ {k s : ℕ}, 1 ≤ s → s < k → ∀ R : ℝ, subsetCollision k s R ≤ Ck k R :=
  @subsetCollision_le_Ck

theorem Ck_attained_type :
    ∀ {k : ℕ}, 2 ≤ k → ∀ R : ℝ, ∃ s, 1 ≤ s ∧ s < k ∧ Ck k R = subsetCollision k s R :=
  @Ck_attained

theorem pointwise_posterior_defect_bound_type :
    ∀ {k : ℕ} {R : ℝ}, 2 ≤ k → 1 ≤ R → ∀ p : Fin k → ℝ, IsProbVec p →
      (∑ i, p i ^ 2) ≤ Ck k R + (1 - Ck k R) / ((k : ℝ) - 1) * defect k R p :=
  @pointwise_posterior_defect_bound

theorem reveal_mixture_channel_law_type :
    ∀ {k : ℕ} {R δ : ℝ} {Y : Type*} [Fintype Y] [DecidableEq Y],
      2 ≤ k → 1 ≤ R → 0 ≤ δ → δ ≤ 1 → ∀ W : Fin k → Y → ℝ,
      IsRowStochastic W → IsEventALDP R δ W →
      posteriorCollision W ≤ (1 - δ) * Ck k R + δ :=
  @reveal_mixture_channel_law

theorem pearson_chi2_mutual_info_bound_type :
    ∀ {k : ℕ} {R δ : ℝ} {Y : Type*} [Fintype Y] [DecidableEq Y],
      2 ≤ k → 1 ≤ R → 0 ≤ δ → δ ≤ 1 → ∀ W : Fin k → Y → ℝ,
      IsRowStochastic W → IsEventALDP R δ W →
      (k : ℝ) * posteriorCollision W - 1 ≤ (k : ℝ) * ((1 - δ) * Ck k R + δ) - 1 :=
  @pearson_chi2_mutual_info_bound

theorem bayes_l2_mmse_floor_type :
    ∀ {k : ℕ} {R δ : ℝ} {Y : Type*} [Fintype Y] [DecidableEq Y],
      2 ≤ k → 1 ≤ R → 0 ≤ δ → δ ≤ 1 → ∀ W : Fin k → Y → ℝ,
      IsRowStochastic W → IsEventALDP R δ W →
      (1 - δ) * (1 - Ck k R) ≤ 1 - posteriorCollision W :=
  @bayes_l2_mmse_floor

theorem posterior_collision_pos_type :
    ∀ {k : ℕ} {Y : Type*} [Fintype Y], 2 ≤ k → ∀ W : Fin k → Y → ℝ,
      IsRowStochastic W → (1 : ℝ) / ↑k ≤ posteriorCollision W ∧ 0 < posteriorCollision W :=
  @posterior_collision_pos

theorem renyi2_collision_entropy_floor_type :
    ∀ {k : ℕ} {R δ : ℝ} {Y : Type*} [Fintype Y] [DecidableEq Y],
      2 ≤ k → 1 ≤ R → 0 ≤ δ → δ ≤ 1 → ∀ W : Fin k → Y → ℝ,
      IsRowStochastic W → IsEventALDP R δ W →
      -Real.log ((1 - δ) * Ck k R + δ) ≤ -Real.log (posteriorCollision W) :=
  @renyi2_collision_entropy_floor

theorem cyclic_reveal_subset_attains_frontier_type :
    ∀ {k : ℕ} {R δ : ℝ}, 2 ≤ k → 1 ≤ R → 0 ≤ δ → δ ≤ 1 →
      ∃ W : Fin k → Fin (2 * k) → ℝ, IsRowStochastic W ∧ IsEventALDP R δ W ∧
        posteriorCollision W = (1 - δ) * Ck k R + δ :=
  @cyclic_reveal_subset_attains_frontier

theorem zero_diagonal_non_decomposable_type :
    ∀ {k : ℕ} {R : ℝ}, 3 ≤ k → 1 ≤ R →
      IsRowStochastic (zeroDiagChannel k) ∧
      IsEventALDP R (1 / ((k : ℝ) - 1)) (zeroDiagChannel k) ∧
      ∀ (α : ℝ) (P L : Fin k → Fin k → ℝ), 0 ≤ α → IsRowStochastic P →
        IsEventALDP R 0 P → (∀ i y, 0 ≤ L i y) →
        (∀ i y, zeroDiagChannel k i y = (1 - α) * P i y + α * L i y) → 1 ≤ α :=
  @zero_diagonal_non_decomposable

theorem optimal_subset_phase_transition_type :
    ∀ {k s : ℕ} {R : ℝ}, 2 ≤ k → 1 ≤ s → s + 1 < k → 1 < R →
      (subsetCollision k s R ≤ subsetCollision k (s + 1) R ↔
        R ^ 2 * (s : ℝ) * ((s : ℝ) + 1) ≤ ((k : ℝ) - s) * ((k : ℝ) - s - 1)) :=
  @optimal_subset_phase_transition

theorem continuous_envelope_bound_type :
    ∀ {k : ℕ} {R : ℝ}, 2 ≤ k → 1 ≤ R → Ck k R ≤ (R + 1) ^ 2 / (4 * (k : ℝ) * R) :=
  @continuous_envelope_bound

end LockRevealMixtureALDP
