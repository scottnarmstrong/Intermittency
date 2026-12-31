module

public import ScalarMultifractal.One.Pair.Partition
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Inviscid.Balance.Rigid.Avg
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import ScalarMultifractal.One.Blocks.Sums

/-! # Few light blocks along a point (Section 14.1, Step 2f)

Source: `sections/14b-one.tex:130`. A cell `Q` of a cell `U` is light if
`τ(Q) / |Q| < τ(U) / (A₀ |U|)`; the light cells of one scale carry at most `1 / A₀` of the mass of `U`.
With `A₀ = 2^32` the product over `j < k` of `A₀` at the light scales has mean at most `2^k`, so
almost every point has at most `k / 16` light scales `j < k` for all large `k`. This counting replaces
the martingale and Kronecker's lemma of the source, where `A₀ = 32`. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- The cell of scale `m` of `x` is light in the cell of scale `n`: `τ(Q)/|Q| < τ(U)/(A |U|)`. -/
@[expose] def IsLight (A : ℝ≥0∞) (τ : Measure (Vec d)) (n m : ℤ) (x : Vec d) : Prop :=
  A * volume (halfCell n (cellOf n x)) * τ (halfCell m (cellOf m x)) <
    τ (halfCell n (cellOf n x)) * volume (halfCell m (cellOf m x))

private theorem isLight_congr {A : ℝ≥0∞} {τ : Measure (Vec d)} {n m l : ℤ} (hlm : l ≤ m) (hmn : m ≤ n)
    {x y : Vec d} (h : cellOf l x = cellOf l y) : IsLight A τ n m x ↔ IsLight A τ n m y := by
  rw [IsLight, IsLight, ivbal_cellOf_mono hlm h, ivbal_cellOf_mono (hlm.trans hmn) h]

theorem measurableSet_isLight (A : ℝ≥0∞) (τ : Measure (Vec d)) (n m : ℤ) :
    MeasurableSet {x | IsLight A τ n m x} :=
  ((gndesc_measurable_cellOf n).prodMk (gndesc_measurable_cellOf m))
    (MeasurableSet.of_discrete (s := {p : (Fin d → ℤ) × (Fin d → ℤ) |
      A * volume (halfCell n p.1) * τ (halfCell m p.2) < τ (halfCell n p.1) * volume (halfCell m p.2)}))

/-- The light cells of one scale carry at most `1 / A` of the mass. -/
theorem mul_measure_light_le (A : ℝ≥0∞) (τ : Measure (Vec d)) {n m : ℤ} (hmn : m ≤ n)
    (z : Fin d → ℤ) : A * τ (halfCell n z ∩ {x | IsLight A τ n m x}) ≤ τ (halfCell n z) := by
  have hv0 : volume (halfCell n z : Set (Vec d)) ≠ 0 := by rw [volume_halfCell]; positivity
  have hvt : volume (halfCell n z : Set (Vec d)) ≠ ∞ := by rw [volume_halfCell]; finiteness
  refine (ENNReal.mul_le_mul_iff_right hv0 hvt).1 ?_
  rw [mul_left_comm, ← mul_assoc,
    measure_eq_tsum_halfCell m ((measurableSet_halfCell n z).inter (measurableSet_isLight A τ n m)),
    ← ENNReal.tsum_mul_left]
  calc ∑' w, A * volume (halfCell n z : Set (Vec d)) *
        τ (halfCell n z ∩ {x | IsLight A τ n m x} ∩ halfCell m w)
    _ ≤ ∑' w, τ (halfCell n z) * volume (halfCell n z ∩ halfCell m w) := by
      refine ENNReal.tsum_le_tsum fun w ↦ ?_
      rcases (halfCell n z ∩ {x | IsLight A τ n m x} ∩ halfCell m w).eq_empty_or_nonempty with he | hx
      · rw [he, measure_empty, mul_zero]
        exact zero_le
      · obtain ⟨x, ⟨hxz, hxl⟩, hxw⟩ := hx
        have hz : cellOf n x = z := hxz
        have hw : cellOf m x = w := hxw
        have hsub : halfCell m w ⊆ halfCell n z := fun y hy ↦
          (ivbal_cellOf_mono hmn (show cellOf m y = cellOf m x from (show _ = _ from hy).trans hw.symm)).trans hz
        have hl : IsLight A τ n m x := hxl
        rw [IsLight, hz, hw] at hl
        rw [inter_eq_self_of_subset_right hsub]
        exact (mul_le_mul_right (measure_mono inter_subset_right) _).trans hl.le
    _ = volume (halfCell n z : Set (Vec d)) * τ (halfCell n z) := by
      rw [ENNReal.tsum_mul_left, ← measure_eq_tsum_halfCell m (measurableSet_halfCell n z), mul_comm]

open Classical in
/-- The product over `j < k` of `A` at the light scales. -/
private noncomputable def weight (A : ℝ≥0∞) (τ : Measure (Vec d)) (a b : ℕ → ℤ) (k : ℕ) (x : Vec d) :
    ℝ≥0∞ := A ^ {j ∈ Finset.range k | IsLight A τ (a j) (b j) x}.card

private theorem measurable_weight (A : ℝ≥0∞) (τ : Measure (Vec d)) (a b : ℕ → ℤ) (k : ℕ) :
    Measurable (weight A τ a b k) := by
  classical
  exact (measurable_of_countable fun n : ℕ ↦ A ^ n).comp
    (measurable_card_filter _ (E := fun j ↦ {x | IsLight A τ (a j) (b j) x}) fun j _ ↦ measurableSet_isLight A τ _ _)

private theorem lintegral_weight_le {A : ℝ≥0∞} {τ : Measure (Vec d)} {a b : ℕ → ℤ}
    (hba : ∀ j, b j ≤ a j) (hab : ∀ j, a (j + 1) ≤ b j) (k : ℕ) :
    ∫⁻ x, weight A τ a b k x ∂τ ≤ 2 ^ k * τ univ := by
  classical
  have hanti : Antitone a := antitone_nat_of_succ_le fun j ↦ (hab j).trans (hba j)
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have hstep : ∫⁻ x, weight A τ a b (k + 1) x ∂τ ≤ 2 * ∫⁻ x, weight A τ a b k x ∂τ := by
      rw [lintegral_eq_tsum_halfCell (a k), lintegral_eq_tsum_halfCell (a k), ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun z ↦ ?_
      rcases (halfCell (a k) z : Set (Vec d)).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
      · simp [he]
      have hx₀' : cellOf (a k) x₀ = z := hx₀
      have hc (x : Vec d) (hx : x ∈ halfCell (a k) z) : weight A τ a b k x = weight A τ a b k x₀ := by
        have hx' : cellOf (a k) x = cellOf (a k) x₀ := (show _ = _ from hx).trans hx₀'.symm
        unfold weight
        congr 2
        refine Finset.filter_congr fun j hj ↦ ?_
        have hj' : j + 1 ≤ k := Finset.mem_range.1 hj
        exact isLight_congr ((hanti hj').trans (hab j)) (hba j) hx'
      let L : Set (Vec d) := {x | IsLight A τ (a k) (b k) x}
      have hs (x : Vec d) (hx : x ∈ halfCell (a k) z) : weight A τ a b (k + 1) x ≤
          weight A τ a b k x₀ * (1 + {x | IsLight A τ (a k) (b k) x}.indicator (fun _ ↦ A) x) := by
        rw [← hc x hx, weight, weight, Finset.range_add_one, Finset.filter_insert]
        by_cases hl : IsLight A τ (a k) (b k) x
        · rw [ite_eq_left hl, Finset.card_insert_of_notMem (by simp), pow_succ,
            indicator_of_mem (show x ∈ L from hl)]
          exact mul_le_mul_right le_add_self _
        · rw [ite_eq_right hl, indicator_of_notMem (show x ∉ L from hl), add_zero, mul_one]
      calc ∫⁻ x in halfCell (a k) z, weight A τ a b (k + 1) x ∂τ
        _ ≤ ∫⁻ x in halfCell (a k) z, weight A τ a b k x₀ *
            (1 + L.indicator (fun _ ↦ A) x) ∂τ :=
          setLIntegral_mono' (measurableSet_halfCell _ _) hs
        _ = weight A τ a b k x₀ * (τ (halfCell (a k) z) +
            A * τ (halfCell (a k) z ∩ L)) := by
          have hm : MeasurableSet L := measurableSet_isLight A τ (a k) (b k)
          rw [lintegral_const_mul _ (f := fun x ↦ 1 + L.indicator (fun _ ↦ A) x)
            (measurable_const.add (measurable_const.indicator hm)),
            lintegral_add_left (f := fun _ ↦ 1) measurable_const, setLIntegral_one, lintegral_indicator_const hm,
            Measure.restrict_apply hm, inter_comm]
        _ ≤ weight A τ a b k x₀ * (2 * τ (halfCell (a k) z)) := by
          rw [two_mul]
          exact mul_le_mul_right (add_le_add_right (mul_measure_light_le A τ (hba k) z) _) _
        _ = 2 * ∫⁻ x in halfCell (a k) z, weight A τ a b k x ∂τ := by
          rw [setLIntegral_congr_fun (measurableSet_halfCell _ _) hc, setLIntegral_const]
          ring
    calc _ ≤ 2 * (2 ^ k * τ univ) := hstep.trans (mul_le_mul_right ih _)
      _ = _ := by rw [pow_succ]; ring

open Classical in
/-- **Few light scales.** At almost every point at most `k / 16` of the first `k` scales are light, for
all large `k`. -/
theorem ae_card_isLight_le (τ : Measure (Vec d)) [IsFiniteMeasure τ] {a b : ℕ → ℤ}
    (hba : ∀ j, b j ≤ a j) (hab : ∀ j, a (j + 1) ≤ b j) :
    ∀ᵐ x ∂τ, ∀ᶠ k : ℕ in atTop,
      16 * {j ∈ Finset.range k | IsLight (2 ^ 32) τ (a j) (b j) x}.card ≤ k := by
  let S (k : ℕ) : Set (Vec d) := {x | (4 : ℝ≥0∞) ^ k ≤ weight (2 ^ 32) τ a b k x}
  have hS (k : ℕ) : τ (S k) ≤ τ univ * 2⁻¹ ^ k := by
    have h : (4 : ℝ≥0∞) ^ k * τ (S k) ≤ 2 ^ k * τ univ :=
      (mul_meas_ge_le_lintegral₀ (measurable_weight (2 ^ 32) τ a b k).aemeasurable
      ((4 : ℝ≥0∞) ^ k)).trans (lintegral_weight_le hba hab k)
    rw [show (4 : ℝ≥0∞) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, mul_assoc] at h
    have h2 := (ENNReal.mul_le_mul_iff_right (pow_ne_zero k two_ne_zero)
      (ENNReal.pow_ne_top (by simp))).1 h
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero k two_ne_zero))
      (.inl (ENNReal.pow_ne_top (by simp))), mul_comm]
    exact h2
  have hs : ∑' k, τ (S k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.2 ?_)
    simp
  filter_upwards [ae_eventually_notMem hs] with x hx
  refine hx.mono fun k hk ↦ ?_
  by_contra! hc
  refine hk ?_
  change (4 : ℝ≥0∞) ^ k ≤ (2 ^ 32) ^ _
  rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by lia)

end ScalarMultifractal.One.Pair
