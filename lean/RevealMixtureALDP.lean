import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset

namespace RevealMixtureALDP

def subsetCollision (k s : ℕ) (R : ℝ) : ℝ :=
  ((s : ℝ) * R ^ 2 + ((k : ℝ) - (s : ℝ))) /
    ((s : ℝ) * R + ((k : ℝ) - (s : ℝ))) ^ 2

def Ck (k : ℕ) (R : ℝ) : ℝ :=
  if h : (Ico 1 k).Nonempty then (Ico 1 k).sup' h (fun s => subsetCollision k s R) else 0

def defect (k : ℕ) (R : ℝ) (p : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, max ((p i) - R * p j) 0

def IsProbVec {k : ℕ} (p : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin k, p i) = 1

def IsRowStochastic {k : ℕ} {Y : Type*} [Fintype Y] (W : Fin k → Y → ℝ) : Prop :=
  (∀ i y, 0 ≤ W i y) ∧ (∀ i, (∑ y : Y, W i y) = 1)

def IsEventALDP {k : ℕ} {Y : Type*} [Fintype Y] (R δ : ℝ) (W : Fin k → Y → ℝ) : Prop :=
  ∀ (S : Finset Y) (i j : Fin k), (∑ y ∈ S, W i y) ≤ R * (∑ y ∈ S, W j y) + δ

def posteriorCollision {k : ℕ} {Y : Type*} [Fintype Y] (W : Fin k → Y → ℝ) : ℝ :=
  ((1 : ℝ) / ↑k) * ∑ y : Y, (∑ i : Fin k, (W i y) ^ 2) / ∑ i : Fin k, W i y

def zeroDiagChannel (k : ℕ) (i y : Fin k) : ℝ :=
  if i = y then 0 else 1 / ((k : ℝ) - 1)

def cyclicSubsetRevealChannel (k s : ℕ) (R δ : ℝ) (i : Fin k) (y : Fin (2 * k)) : ℝ :=
  if y.val < k then (if i.val = y.val then δ else 0)
  else (1 - δ) * (if (i.val + k - ((y.val) - k)) % k < s then R else 1) /
    ((s : ℝ) * R + ((k : ℝ) - (s : ℝ)))

variable {k s : ℕ} {R δ : ℝ} {Y : Type*} [Fintype Y] {W : Fin k → Y → ℝ}

theorem posteriorCollision_guarded (W : Fin k → Y → ℝ) :
    posteriorCollision W = ((1 : ℝ) / ↑k) * ∑ y : Y,
      if (∑ i, W i y) = 0 then 0 else (∑ i, W i y ^ 2) / ∑ i, W i y := by
  unfold posteriorCollision
  congr 1
  apply sum_congr rfl
  intro y _
  split
  · next h => rw [h, div_zero]
  · rfl

theorem subsetCollision_le_Ck (hs : 1 ≤ s) (hsk : s < k) (R : ℝ) :
    subsetCollision k s R ≤ Ck k R := by
  have hm : s ∈ Ico 1 k := mem_Ico.mpr ⟨hs, hsk⟩
  rw [Ck, dif_pos (show (Ico 1 k).Nonempty from ⟨s, hm⟩)]
  exact le_sup' (fun n => subsetCollision k n R) hm

theorem Ck_attained (hk : 2 ≤ k) (R : ℝ) :
    ∃ s, 1 ≤ s ∧ s < k ∧ Ck k R = subsetCollision k s R := by
  have h : (Ico 1 k).Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, hk⟩⟩
  rw [Ck, dif_pos h]
  obtain ⟨s, hs, he⟩ := exists_mem_eq_sup' h (fun n => subsetCollision k n R)
  exact ⟨s, (mem_Ico.mp hs).1, (mem_Ico.mp hs).2, he⟩

private lemma size_gt_one (hk : 2 ≤ k) : 1 < (k : ℝ) := by
  exact_mod_cast (show 1 < k from hk)

private lemma denom_pos (hs : 1 ≤ s) (hsk : s < k) (hR : 1 ≤ R) :
    0 < (s : ℝ) * R + ((k : ℝ) - s) := by
  have : (s : ℝ) < k := by exact_mod_cast hsk
  have : 0 < R := by linarith
  positivity

private lemma Ck_bounds (hk : 2 ≤ k) (hR : 1 ≤ R) :
    ((1 : ℝ) / ↑k) ≤ Ck k R ∧ Ck k R ≤ 1 := by
  have hk' := size_gt_one hk
  constructor
  · refine le_trans ?_ (subsetCollision_le_Ck le_rfl hk R)
    rw [subsetCollision, div_le_div_iff₀ (by linarith : 0 < (k : ℝ))
      (pow_pos (denom_pos le_rfl hk hR) 2)]
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr hk'.le) (sq_nonneg (R - 1))]
  · obtain ⟨s, hs, hsk, he⟩ := Ck_attained hk R
    rw [he, subsetCollision, div_le_iff₀ (pow_pos (denom_pos hs hsk hR) 2)]
    have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
    have hl : (s : ℝ) + 1 ≤ k := by exact_mod_cast hsk
    have hl' : 1 ≤ (k : ℝ) - s := by linarith
    have hr : 0 < R := by linarith
    linarith only [show 0 ≤ (s : ℝ) * (s - 1 : ℝ) * R ^ 2 +
      2 * s * R * ((k : ℝ) - s) + ((k : ℝ) - s) * ((k : ℝ) - s - 1) by
        have : 0 < (k : ℝ) - s := by linarith
        positivity]

private lemma offDiag_sum_le (i : Fin k) (f : Fin k → ℝ) (b : ℝ)
    (hi : f i = 0) (hf : ∀ j, f j ≤ b) :
    ∑ j, f j ≤ ((k : ℝ) - 1) * b := by
  rw [← sum_erase_add _ _ (mem_univ i), hi, add_zero]
  refine (sum_le_card_nsmul _ _ b (fun j _ => hf j)).trans_eq ?_
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ k from Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt), Nat.cast_one]

private lemma defect_bounds (hR : 1 ≤ R) {p : Fin k → ℝ} (hp : IsProbVec p) :
    0 ≤ defect k R p ∧ defect k R p ≤ (k : ℝ) - 1 := by
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => le_max_right _ _, ?_⟩
  calc
    defect k R p ≤ ∑ i, ((k : ℝ) - 1) * p i := by
      apply sum_le_sum
      intro i _
      apply offDiag_sum_le i
      · exact max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_left (hp.1 i) hR))
      · intro j
        exact max_le (sub_le_self _ (mul_nonneg (by linarith) (hp.1 j))) (hp.1 i)
    _ = _ := by rw [← mul_sum, hp.2, mul_one]

/-- Balance the two tails by continuity. -/
private lemma balance {p : Fin k → ℝ} (hp : IsProbVec p) (hR : 1 ≤ R) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ H : Finset (Fin k),
      (∀ i, i ∈ H ↔ t < p i) ∧
      (∑ j ∈ Hᶜ, (t - p j)) = R * ∑ i ∈ H, (p i - t) := by
  let f (t : ℝ) := (∑ i, max (t - p i) 0) - R * ∑ i, max (p i - t) 0
  have hc : Continuous f := by unfold f; fun_prop
  have hl : f 0 ≤ 0 := by
    have he : ∑ i, max (0 - p i) 0 = 0 :=
      sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (hp.1 i))
    unfold f
    rw [he]
    exact sub_nonpos.mpr (mul_nonneg (by linarith) (sum_nonneg fun _ _ => le_max_right _ _))
  have hu : 0 ≤ f 1 := by
    have he : ∑ i, max (p i - 1) 0 = 0 := by
      apply sum_eq_zero
      intro i hi
      exact max_eq_right (sub_nonpos.mpr ((single_le_sum (fun j _ => hp.1 j) hi).trans_eq hp.2))
    unfold f
    rw [he, mul_zero, sub_zero]
    exact sum_nonneg fun _ _ => le_max_right _ _
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hl, hu⟩)
  let H := univ.filter (fun i => t < p i)
  have hh : ∀ i, i ∈ H ↔ t < p i := by simp [H]
  have ll : ∀ i ∈ Hᶜ, p i ≤ t := fun i hi =>
    le_of_not_gt fun h => mem_compl.mp hi ((hh i).mpr h)
  refine ⟨t, ht.1, H, hh, ?_⟩
  unfold f at he
  rw [sub_eq_zero, ← sum_add_sum_compl H, ← sum_add_sum_compl H (fun i => max (p i - t) 0),
    sum_eq_zero (s := H) (f := fun i => max (t - p i) 0)
      (fun i hi => max_eq_right (sub_nonpos.mpr ((hh i).mp hi).le)),
    sum_eq_zero (s := Hᶜ) (f := fun i => max (p i - t) 0)
      (fun i hi => max_eq_right (sub_nonpos.mpr (ll i hi))),
    zero_add, add_zero] at he
  simpa only [sum_congr rfl (fun i hi => max_eq_left (sub_nonneg.mpr (ll i hi))),
    sum_congr rfl (fun i hi => max_eq_left (sub_nonneg.mpr ((hh i).mp hi).le))] using he

private lemma cross_le (H : Finset (Fin k)) (p : Fin k → ℝ) (R : ℝ) :
    ∑ i ∈ H, ∑ j ∈ Hᶜ, max (p i - R * p j) 0 ≤ defect k R p := by
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := H)
    (fun i => sum_nonneg fun j _ => le_max_right (p i - R * p j) 0))
  exact sum_le_sum fun i _ => sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _

/-- Pair the upper and lower deviations. After clearing the common mass,
each pair has weight at most that mass. -/
private lemma weighted_gap {p : Fin k → ℝ} (hp : IsProbVec p) (hR : 1 ≤ R)
    {t Z : ℝ} (hZ : 0 < Z) (hZt : Z * t ≤ R) {H : Finset (Fin k)}
    (hi : ∀ i ∈ H, t < p i) (lo : ∀ j ∈ Hᶜ, p j ≤ t) (hn : H.Nonempty)
    (hb : (∑ j ∈ Hᶜ, (t - p j)) = R * ∑ i ∈ H, (p i - t)) :
    Z * ((∑ i, p i ^ 2) - t) ≤ defect k R p := by
  let A := ∑ i ∈ H, (p i - t)
  have hA : 0 < A := sum_pos (fun i hm => sub_pos.mpr (hi i hm)) hn
  have hr : 0 < R := by linarith
  have hq : (∑ i ∈ H, (p i - t) * p i) - (∑ j ∈ Hᶜ, (t - p j) * p j) =
      (∑ i, p i ^ 2) - t := by
    calc
      _ = ∑ i, (p i ^ 2 - t * p i) := by
        rw [← sum_add_sum_compl H, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1 <;> apply sum_congr rfl <;> intros <;> ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hp.2, mul_one]
  have he : (∑ i ∈ H, ∑ j ∈ Hᶜ, (p i - t) * (t - p j) * (p i - R * p j)) =
      R * A * ((∑ i, p i ^ 2) - t) := by
    calc
      _ = (∑ i ∈ H, (p i - t) * p i) * (∑ j ∈ Hᶜ, (t - p j)) -
          (∑ i ∈ H, R * (p i - t)) * (∑ j ∈ Hᶜ, (t - p j) * p j) := by
        rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [hb, ← mul_sum, ← hq]; unfold A; ring
  apply le_of_mul_le_mul_left _ (mul_pos hr hA)
  rw [mul_left_comm, ← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cross_le H p R) (mul_pos hr hA).le)
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i him
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro j hjm
  have hx := (sub_pos.mpr (hi i him)).le
  have hy := sub_nonneg.mpr (lo j hjm)
  have hw : Z * ((p i - t) * (t - p j)) ≤ R * A := by
    rw [mul_left_comm, mul_comm R]
    exact mul_le_mul (single_le_sum (fun a ha => (sub_pos.mpr (hi a ha)).le) him)
      ((mul_le_mul_of_nonneg_left (sub_le_self t (hp.1 j)) hZ.le).trans hZt)
      (mul_nonneg hZ.le hy) hA.le
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (mul_nonneg hZ.le (mul_nonneg hx hy))).trans
      (mul_le_mul_of_nonneg_right hw (le_max_right _ _))

/-- Clearing denominators leaves the slack (R - 1)(s - 1)(Z - 1). -/
private lemma lift_gap {s k R Z Q t D C : ℝ} (hk : 1 < k) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hz : Z = s * R + (k - s)) (hd : 0 ≤ D) (hd' : D ≤ k - 1)
    (hc : (s * R ^ 2 + (k - s)) / Z ^ 2 ≤ C)
    (hq : Z * (Q - t) ≤ D)
    (ht : Z ^ 2 * t ≤ s * R ^ 2 + (k - s) + (R - 1) * D) :
    Q ≤ C + (1 - C) / (k - 1) * D := by
  have hz1 : 1 ≤ Z := by nlinarith
  have hz0 : 0 < Z := by linarith
  have hk0 : 0 < k - 1 := sub_pos.mpr hk
  rw [div_le_iff₀ (pow_pos hz0 2)] at hc
  rw [div_mul_eq_mul_div, add_div' _ _ _ hk0.ne', le_div_iff₀ hk0]
  apply le_of_mul_le_mul_left _ (pow_pos hz0 2)
  have hb : Z ^ 2 * Q ≤ s * R ^ 2 + (k - s) + (Z + R - 1) * D := by
    linarith only [mul_le_mul_of_nonneg_left hq hz0.le, ht]
  have slack := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hR)
    (sub_nonneg.mpr hs)) (sub_nonneg.mpr hz1)) hd
  rw [hz] at hb hc slack ⊢
  linarith only [mul_le_mul_of_nonneg_right hb hk0.le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hd'), slack]

theorem pointwise_posterior_defect_bound (hk : 2 ≤ k) (hR : 1 ≤ R)
    (p : Fin k → ℝ) (hp : IsProbVec p) :
    (∑ i, p i ^ 2) ≤ Ck k R + (1 - Ck k R) / ((k : ℝ) - 1) * defect k R p := by
  obtain ⟨t, ht, H, hh, hb⟩ := balance hp hR
  have hi : ∀ i ∈ H, t < p i := fun i => (hh i).mp
  have lo : ∀ j ∈ Hᶜ, p j ≤ t := fun j hj =>
    le_of_not_gt fun h => mem_compl.mp hj ((hh j).mpr h)
  obtain ⟨hd, hd'⟩ := defect_bounds hR hp
  have hk' := size_gt_one hk
  by_cases hn : H.Nonempty
  · have hr : 0 < R := by linarith
    have hl : Hᶜ.Nonempty := nonempty_of_sum_ne_zero (hb.symm ▸
      (mul_pos hr (sum_pos (fun i hm => sub_pos.mpr (hi i hm)) hn)).ne')
    have hs : 1 ≤ H.card := card_pos.mpr hn
    have hcard := card_add_card_compl H
    rw [Fintype.card_fin] at hcard
    have hsk : H.card < k := by have := card_pos.mpr hl; omega
    have hcast : (Hᶜ.card : ℝ) = (k : ℝ) - H.card := by
      rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add, hcard]
    let Z := (H.card : ℝ) * R + ((k : ℝ) - H.card)
    have hZ : 0 < Z := denom_pos hs hsk hR
    have hm := (sum_add_sum_compl H p).trans hp.2
    have he : Z * t = 1 + (R - 1) * ∑ i ∈ H, p i := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hcast] at hb
      unfold Z
      linarith only [hb, hm]
    have hZt : Z * t ≤ R := by
      rw [he]
      have h := sum_le_univ_sum_of_nonneg (s := H) hp.1
      rw [hp.2] at h
      nlinarith
    have hc : Z * (∑ i ∈ H, p i) - R * H.card ≤ defect k R p := by
      refine le_trans ?_ (cross_le H p R)
      calc
        _ = ∑ i ∈ H, ∑ j ∈ Hᶜ, (p i - R * p j) := by
          simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hcast]
          unfold Z
          linear_combination R * (H.card : ℝ) * hm
        _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_max_left _ _
    refine lift_gap hk' (by exact_mod_cast hs) hR (Z := Z) rfl hd hd'
      (subsetCollision_le_Ck hs hsk R) (weighted_gap hp hR hZ hZt hi lo hn hb) ?_
    have h := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hR)
    have hz := congrArg (Z * ·) he
    unfold Z at h hz ⊢
    linarith only [h, hz]
  · have hu : ∀ i, p i ≤ t := fun i => le_of_not_gt fun h => hn ⟨i, (hh i).mpr h⟩
    rw [not_nonempty_iff_eq_empty.mp hn] at hb
    simp [sum_sub_distrib, hp.2] at hb
    obtain ⟨hc, hc'⟩ := Ck_bounds hk hR
    have hk0 : 0 < (k : ℝ) := by linarith
    have he : t ≤ (1 : ℝ) / ↑k := (le_div_iff₀ hk0).mpr (by linarith)
    calc
      (∑ i, p i ^ 2) ≤ ∑ i, t * p i :=
        sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hu i) (hp.1 i)
      _ = t := by rw [← mul_sum, hp.2, mul_one]
      _ ≤ Ck k R := he.trans hc
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg
        (div_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hk'.le)) hd)

/-- The event of all positive differences maximizes the privacy loss. -/
private lemma event_iff :
    IsEventALDP R δ W ↔ ∀ i j, (∑ y, max (W i y - R * W j y) 0) ≤ δ := by
  constructor
  · intro h i j
    let S := univ.filter (fun y => R * W j y < W i y)
    calc
      _ = ∑ y ∈ S, (W i y - R * W j y) := by
        unfold S
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        split
        · next h => exact max_eq_left (sub_nonneg.mpr h.le)
        · next h => exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
      _ ≤ δ := by rw [sum_sub_distrib, ← mul_sum]; linarith [h S i j]
  · intro h S i j
    rw [add_comm, ← sub_le_iff_le_add, mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum (fun y _ => le_max_left (W i y - R * W j y) 0)).trans
      ((sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _).trans (h i j))

private lemma column_bound (hk : 2 ≤ k) (hR : 1 ≤ R) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i ^ 2) / ∑ i, x i ≤
      Ck k R * (∑ i, x i) + (1 - Ck k R) / ((k : ℝ) - 1) * defect k R x := by
  let m := ∑ i, x i
  have hm : 0 ≤ m := sum_nonneg fun i _ => hx i
  rcases hm.eq_or_lt with he | (hm : 0 < m)
  · change 0 = ∑ i, x i at he
    rw [← he, div_zero, mul_zero, zero_add]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Ck_bounds hk hR).2)
      (sub_nonneg.mpr (size_gt_one hk).le))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _)
  let p := fun i => x i / m
  have hp : IsProbVec p := by
    refine ⟨fun i => div_nonneg (hx i) hm.le, ?_⟩
    unfold p
    rw [← sum_div]
    exact div_self hm.ne'
  have he (i) : m * p i = x i := mul_div_cancel₀ _ hm.ne'
  have hd : m * defect k R p = defect k R x := by
    unfold defect
    simp only [mul_sum, mul_max_of_nonneg _ _ hm.le, mul_sub, mul_zero, he, mul_left_comm m R]
  have hq : m * (∑ i, p i ^ 2) = (∑ i, x i ^ 2) / m := by
    rw [mul_sum, sum_div]
    apply sum_congr rfl
    intro i _
    unfold p
    field_simp
  have h := mul_le_mul_of_nonneg_left (pointwise_posterior_defect_bound hk hR p hp) hm.le
  rw [hq, mul_add, mul_comm m (Ck k R), mul_left_comm m _ (defect k R p), hd] at h
  exact h

private lemma total_mass (hw : IsRowStochastic W) : (∑ y, ∑ i, W i y) = (k : ℝ) := by
  rw [sum_comm]
  simp [hw.2]

private lemma total_defect (hw : IsRowStochastic W) (hR : 1 ≤ R) (ha : IsEventALDP R δ W) :
    (∑ y, defect k R (fun i => W i y)) ≤ (k : ℝ) * (((k : ℝ) - 1) * δ) := by
  unfold defect
  rw [sum_comm]
  suffices (∑ i, ∑ y, ∑ j, max (W i y - R * W j y) 0) ≤
      ∑ _ : Fin k, ((k : ℝ) - 1) * δ by simpa using this
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply offDiag_sum_le i _ _ _ (event_iff.mp ha i)
  exact sum_eq_zero fun y _ =>
    max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_left (hw.1 i y) hR))

theorem reveal_mixture_channel_law [DecidableEq Y] (hk : 2 ≤ k) (hR : 1 ≤ R)
    (_hδ : 0 ≤ δ) (_hδ' : δ ≤ 1) (W : Fin k → Y → ℝ)
    (hw : IsRowStochastic W) (ha : IsEventALDP R δ W) :
    posteriorCollision W ≤ (1 - δ) * Ck k R + δ := by
  have hk' := size_gt_one hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk1 := sub_pos.mpr hk'
  let c := (1 - Ck k R) / ((k : ℝ) - 1)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Ck_bounds hk hR).2) hk1.le
  unfold posteriorCollision
  rw [one_div, inv_mul_le_iff₀ hk0]
  calc
    _ ≤ ∑ y, (Ck k R * (∑ i, W i y) + c * defect k R (fun i => W i y)) :=
      sum_le_sum fun y _ => column_bound hk hR _ (fun i => hw.1 i y)
    _ = Ck k R * k + c * (∑ y, defect k R (fun i => W i y)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, total_mass hw]
    _ ≤ Ck k R * k + c * ((k : ℝ) * (((k : ℝ) - 1) * δ)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (total_defect hw hR ha) hc) _
    _ = _ := by unfold c; field_simp; ring

theorem pearson_chi2_mutual_info_bound [DecidableEq Y] (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (W : Fin k → Y → ℝ)
    (hw : IsRowStochastic W) (ha : IsEventALDP R δ W) :
    (k : ℝ) * posteriorCollision W - 1 ≤ (k : ℝ) * ((1 - δ) * Ck k R + δ) - 1 :=
  sub_le_sub_right (mul_le_mul_of_nonneg_left
    (reveal_mixture_channel_law hk hR hδ hδ' W hw ha) (Nat.cast_nonneg k)) _

theorem bayes_l2_mmse_floor [DecidableEq Y] (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (W : Fin k → Y → ℝ)
    (hw : IsRowStochastic W) (ha : IsEventALDP R δ W) :
    (1 - δ) * (1 - Ck k R) ≤ 1 - posteriorCollision W := by
  linarith only [reveal_mixture_channel_law hk hR hδ hδ' W hw ha]

theorem posterior_collision_pos (hk : 2 ≤ k) (W : Fin k → Y → ℝ) (hw : IsRowStochastic W) :
    (1 : ℝ) / ↑k ≤ posteriorCollision W ∧ 0 < posteriorCollision W := by
  have hk0 : 0 < (k : ℝ) := by linarith [size_gt_one hk]
  have hp : 0 < (1 : ℝ) / ↑k := one_div_pos.mpr hk0
  suffices h : (1 : ℝ) / ↑k ≤ posteriorCollision W from ⟨h, hp.trans_le h⟩
  unfold posteriorCollision
  refine le_mul_of_one_le_right hp.le ?_
  calc
    1 = ∑ y, (∑ i, W i y) / ↑k := by rw [← sum_div, total_mass hw, div_self hk0.ne']
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      rcases (sum_nonneg (s := univ) (fun i _ => hw.1 i y)).eq_or_lt with h | h
      · rw [← h, zero_div, div_zero]
      rw [div_le_div_iff₀ hk0 h, ← sq, mul_comm _ (k : ℝ)]
      simpa only [card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => W i y))

theorem renyi2_collision_entropy_floor [DecidableEq Y] (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (W : Fin k → Y → ℝ)
    (hw : IsRowStochastic W) (ha : IsEventALDP R δ W) :
    -Real.log ((1 - δ) * Ck k R + δ) ≤ -Real.log (posteriorCollision W) :=
  neg_le_neg (Real.log_le_log (posterior_collision_pos hk W hw).2
    (reveal_mixture_channel_law hk hR hδ hδ' W hw ha))

private def weight (s : ℕ) (R : ℝ) (i : Fin k) : ℝ := if i.val < s then R else 1

private lemma weight_sum (hsk : s < k) (R : ℝ) :
    (∑ i : Fin k, weight s R i) = (s : ℝ) * R + ((k : ℝ) - s) := by
  have he : univ.filter (fun i : Fin k => i.val < s) = Iio (⟨s, hsk⟩ : Fin k) := by
    ext i
    simp [Fin.lt_def]
  calc
    _ = ∑ i : Fin k, (1 + if i.val < s then R - 1 else 0) := by
      apply sum_congr rfl
      intro i _
      unfold weight
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, he, sum_const, sum_const, Fin.card_Iio,
        card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      dsimp
      ring

private lemma two_blocks {n : ℕ} (h : n = k + k) (f : Fin n → ℝ) :
    ∑ y, f y = (∑ y : Fin k, f ⟨y.val, by omega⟩) +
      ∑ y : Fin k, f ⟨k + y.val, by omega⟩ := by
  subst n
  exact Fin.sum_univ_add f

/-- Split any sum of column statistics into the reveal and cyclic blocks. -/
private lemma split_outputs (k s : ℕ) (R δ : ℝ) (g : (Fin k → ℝ) → ℝ) :
    (∑ y, g (fun i => cyclicSubsetRevealChannel k s R δ i y)) =
      (∑ j : Fin k, g (fun i => if i = j then δ else 0)) +
      ∑ j : Fin k, g (fun i =>
        (1 - δ) / ((s : ℝ) * R + ((k : ℝ) - s)) * weight s R ((i : Fin k) - j)) := by
  rw [two_blocks (two_mul k)]
  congr 1
  · apply sum_congr rfl
    intro j _
    congr 1
    funext i
    simp [cyclicSubsetRevealChannel, j.isLt, Fin.ext_iff]
  · apply sum_congr rfl
    intro j _
    congr 1
    funext i
    have he : i.val + k - (j.val) = k - (j.val) + i.val := by omega
    simp only [cyclicSubsetRevealChannel, if_neg (Nat.not_lt.mpr (Nat.le_add_right k j.val)),
      Nat.add_sub_cancel_left, he, weight, Fin.val_sub]
    ring

private lemma cyclic_column (hs : 1 ≤ s) (hsk : s < k) (hR : 1 ≤ R) (δ : ℝ) (j : Fin k) :
    let c := (1 - δ) / ((s : ℝ) * R + ((k : ℝ) - s))
    (∑ i, (c * weight s R (i - j)) ^ 2) / (∑ i, c * weight s R (i - j)) =
      (1 - δ) * subsetCollision k s R := by
  let _ : NeZero k := ⟨by omega⟩
  intro c
  have hw (r : ℝ) : ∑ i, weight s r (i - j) = (s : ℝ) * r + ((k : ℝ) - s) :=
    ((Equiv.subRight j).sum_comp (weight s r)).trans (weight_sum hsk r)
  have he (i : Fin k) : weight s R i ^ 2 = weight s (R ^ 2) i := by
    unfold weight
    split <;> simp
  simp only [mul_pow, he, ← mul_sum, hw]
  rw [div_mul_eq_div_div, mul_comm (c ^ 2), mul_div_assoc, sq c, mul_self_div_self]
  have hz := denom_pos hs hsk hR
  unfold c subsetCollision
  field_simp

theorem cyclic_reveal_subset_attains_frontier (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∃ W : Fin k → Fin (2 * k) → ℝ, IsRowStochastic W ∧ IsEventALDP R δ W ∧
      posteriorCollision W = (1 - δ) * Ck k R + δ := by
  obtain ⟨s, hs, hsk, he⟩ := Ck_attained hk R
  let _ : NeZero k := ⟨by omega⟩
  have hz := denom_pos hs hsk hR
  have hr : 0 ≤ R := by linarith
  let c := (1 - δ) / ((s : ℝ) * R + ((k : ℝ) - s))
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hδ') hz.le
  refine ⟨cyclicSubsetRevealChannel k s R δ, ⟨?_, ?_⟩, event_iff.mpr ?_, ?_⟩
  · intro i y
    unfold cyclicSubsetRevealChannel
    split
    · split <;> simp [hδ]
    · refine div_nonneg (mul_nonneg (sub_nonneg.mpr hδ') ?_) hz.le
      split <;> simp [hr]
  · intro i
    have hw : (∑ j, weight s R (i - j)) = (s : ℝ) * R + ((k : ℝ) - s) :=
      ((Equiv.subLeft i).sum_comp (weight s R)).trans (weight_sum hsk R)
    rw [split_outputs k s R δ (fun v => v i), ← mul_sum, hw, div_mul_cancel₀ _ hz.ne']
    simp
  · intro i j
    rw [split_outputs k s R δ (fun v => max (v i - R * v j) 0)]
    have hl (a : Fin k) : 1 ≤ weight s R a ∧ weight s R a ≤ R := by
      unfold weight
      split <;> simp [hR]
    have hn (a : Fin k) : c * weight s R (i - a) ≤ R * (c * weight s R (j - a)) := by
      rw [mul_left_comm R]
      exact mul_le_mul_of_nonneg_left ((hl _).2.trans
        (le_mul_of_one_le_right hr (hl _).1)) hc
    have hz' : (∑ a, max (c * weight s R (i - a) - R * (c * weight s R (j - a))) 0) = 0 :=
      sum_eq_zero fun a _ => max_eq_right (sub_nonpos.mpr (hn a))
    rw [hz', add_zero]
    refine le_trans (b := ∑ a : Fin k, if i = a then δ else 0) ?_ (by simp)
    apply sum_le_sum
    intro a _
    have h (b : Fin k) : 0 ≤ if b = a then δ else 0 := by split <;> simp [hδ]
    exact max_le (sub_le_self _ (mul_nonneg hr (h j))) (h i)
  · unfold posteriorCollision
    rw [split_outputs k s R δ (fun v => (∑ i, v i ^ 2) / ∑ i, v i), he]
    have hd (j : Fin k) :
        (∑ i : Fin k, (if i = j then δ else 0) ^ 2) / ∑ i, (if i = j then δ else 0) = δ := by
      simp [ite_pow, sq, mul_self_div_self]
    simp only [hd, cyclic_column hs hsk hR δ, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hk0 : 0 < (k : ℝ) := by linarith [size_gt_one hk]
    field_simp
    ring

theorem zero_diagonal_non_decomposable (hk : 3 ≤ k) (hR : 1 ≤ R) :
    IsRowStochastic (zeroDiagChannel k) ∧
    IsEventALDP R (1 / ((k : ℝ) - 1)) (zeroDiagChannel k) ∧
    ∀ (α : ℝ) (P L : Fin k → Fin k → ℝ), 0 ≤ α → IsRowStochastic P →
      IsEventALDP R 0 P → (∀ i y, 0 ≤ L i y) →
      (∀ i y, zeroDiagChannel k i y = (1 - α) * P i y + α * L i y) → 1 ≤ α := by
  let b := 1 / ((k : ℝ) - 1)
  have hk1 := sub_pos.mpr (size_gt_one (k := k) (by omega))
  have hb : 0 ≤ b := (one_div_pos.mpr hk1).le
  have hn (i y : Fin k) : 0 ≤ zeroDiagChannel k i y ∧ zeroDiagChannel k i y ≤ b := by
    unfold zeroDiagChannel
    split
    · exact ⟨le_rfl, hb⟩
    · exact ⟨hb, le_rfl⟩
  refine ⟨⟨fun i y => (hn i y).1, ?_⟩, event_iff.mpr ?_, ?_⟩
  · intro i
    rw [← sum_erase_add _ _ (mem_univ i)]
    have he : ∑ y ∈ univ.erase i, zeroDiagChannel k i y = ∑ _y ∈ univ.erase i, b :=
      sum_congr rfl fun y hy => if_neg (mem_erase.mp hy).1.symm
    rw [he, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1.ne']
    simp [zeroDiagChannel]
  · intro i j
    refine le_trans (b := ∑ y, if j = y then b else 0) ?_ (by simp [b])
    apply sum_le_sum
    intro y _
    by_cases hj : j = y
    · rw [if_pos hj]
      exact max_le ((sub_le_self _ (mul_nonneg (by linarith) (hn j y).1)).trans
        (hn i y).2) hb
    · rw [if_neg hj, show zeroDiagChannel k j y = b from if_neg hj]
      exact max_le (sub_nonpos.mpr ((hn i y).2.trans (le_mul_of_one_le_left hb hR))) le_rfl
  · intro α P L hα hp ha hl hm
    by_contra! h
    have diag (y) : P y y = 0 := by
      have he := hm y y
      simp [zeroDiagChannel] at he
      refine le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.mpr h)) (hp.1 y y)
      linarith only [he, mul_nonneg hα (hl y y)]
    have hz (i y) : P i y = 0 := by
      have he := ha {y} i y
      simp only [sum_singleton, diag, mul_zero, add_zero] at he
      exact le_antisymm he (hp.1 i y)
    have he := hp.2 ⟨0, by omega⟩
    simp [hz] at he

theorem optimal_subset_phase_transition (_hk : 2 ≤ k) (hs : 1 ≤ s) (hsk : s + 1 < k)
    (hR : 1 < R) :
    subsetCollision k s R ≤ subsetCollision k (s + 1) R ↔
      R ^ 2 * (s : ℝ) * ((s : ℝ) + 1) ≤ ((k : ℝ) - s) * ((k : ℝ) - s - 1) := by
  have hz := denom_pos hs (show s < k by omega) hR.le
  have hz' := denom_pos (show 1 ≤ s + 1 by omega) hsk hR.le
  rw [subsetCollision, subsetCollision, div_le_div_iff₀ (pow_pos hz 2) (pow_pos hz' 2)]
  push_cast
  have h := sq_pos_of_pos (sub_pos.mpr hR)
  rw [← mul_le_mul_iff_right₀ h (b := R ^ 2 * (s : ℝ) * ((s : ℝ) + 1))]
  constructor <;> intro he <;> linarith only [he]

theorem continuous_envelope_bound (hk : 2 ≤ k) (hR : 1 ≤ R) :
    Ck k R ≤ (R + 1) ^ 2 / (4 * (k : ℝ) * R) := by
  obtain ⟨s, hs, hsk, he⟩ := Ck_attained hk R
  have hk0 : 0 < (k : ℝ) := by linarith [size_gt_one hk]
  have hr : 0 < R := by linarith
  rw [he, subsetCollision, div_le_div_iff₀ (pow_pos (denom_pos hs hsk hR) 2)
    (by positivity)]
  linarith only [sq_nonneg ((R + 1) * ((s : ℝ) * R + ((k : ℝ) - s)) - 2 * k * R)]

end RevealMixtureALDP
