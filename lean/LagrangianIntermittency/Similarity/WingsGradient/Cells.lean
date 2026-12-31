module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import LagrangianIntermittency.Similarity.Tilt.Lemma
import IntermittentField.Genealogy.Descent.Average
import Mathlib.Probability.Distributions.Uniform

/-! # The uniform random cell (`sections/04:98-113`)

The observables of Theorem 3.11 for a cell are `Z = |𝔹_Q ξ|` with `Q` uniform in a finite set `T` of
cells and independent of the shells. This file realizes the pair `(Q, ω)` as the probability space
`T × Ω` with the law `Unif(T) ⊗ P`, and gives Lemma 4.4 (`litilt_upper`, `litilt_lower`) in terms of
cell averages: the moment of `Z` is `∫⁻ ofReal (⨍_T Z_y ^ t)` and the probability that `Z ≥ e` is
`∫⁻ ofReal (⨍_T 1_{e ≤ Z_y})`. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.WingsGradient

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform law on the finite set `T` of cells, times `P`. -/
noncomputable def cellLaw (P : Measure Ω) (T : Set (Fin d → ℤ)) [Fintype T] [Nonempty T] :
    Measure (T × Ω) :=
  (PMF.uniformOfFintype T).toMeasure.prod P

instance cellLaw_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Set (Fin d → ℤ)) [Fintype T] [Nonempty T] : IsProbabilityMeasure (cellLaw P T) := by
  unfold cellLaw; infer_instance

/-- Fubini for `cellLaw`: the integral of `F` is the cell average of the integrals. -/
theorem lintegral_cellLaw (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {F : T → Ω → ℝ≥0∞} (hF : ∀ y, Measurable (F y)) :
    ∫⁻ z, F z.1 z.2 ∂cellLaw P T = (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ y, ∫⁻ ω, F y ω ∂P := by
  have hm : Measurable fun z : T × Ω ↦ F z.1 z.2 := measurable_from_prod_countable_right hF
  rw [cellLaw, lintegral_prod _ hm.aemeasurable, lintegral_countable', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformOfFintype_apply,
    mul_comm]

/-- The expected cell average of nonnegative measurable functions is the integral over `cellLaw`. -/
theorem lintegral_cellLaw_eq (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {F : T → Ω → ℝ} (hF : ∀ y, Measurable (F y)) (hn : ∀ y ω, 0 ≤ F y ω) :
    ∫⁻ z, ENNReal.ofReal (F z.1 z.2) ∂cellLaw P T =
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ F y ω) ∂P := by
  rw [lintegral_cellLaw P T fun y ↦ (hF y).ennreal_ofReal,
    IntermittentField.gndesc_lintegral_cellAvg (Set.toFinite T) F (fun y ↦ (hF y).aemeasurable) hn,
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

/-- The probability `ℙ[Z ≥ e]` under `cellLaw` is the expected fraction of cells with `Z_y ≥ e`. -/
theorem cellLaw_apply_le (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {Z : T → Ω → ℝ} (hZ : ∀ y, Measurable (Z y)) (e : ℝ) :
    cellLaw P T {z | e ≤ Z z.1 z.2} =
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ if e ≤ Z y ω then 1 else 0) ∂P := by
  have hS : MeasurableSet {z : T × Ω | e ≤ Z z.1 z.2} :=
    measurableSet_le measurable_const (measurable_from_prod_countable_right hZ)
  rw [← lintegral_cellLaw_eq P T (F := fun y ω ↦ if e ≤ Z y ω then 1 else 0)
    (fun y ↦ Measurable.ite (measurableSet_le measurable_const (hZ y)) measurable_const
      measurable_const) fun y ω ↦ by split_ifs <;> norm_num, ← lintegral_indicator_one hS]
  refine lintegral_congr fun z ↦ ?_
  by_cases h : e ≤ Z z.1 z.2 <;> simp [h]

/-- The moments of `Z` under `cellLaw` are the expected cell averages of `Z_y ^ t`. -/
theorem lintegral_cellLaw_rpow (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {Z : T → Ω → ℝ} (hZ : ∀ y, Measurable (Z y))
    (hZ0 : ∀ y ω, 0 ≤ Z y ω) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Z z.1 z.2 ^ t) ∂cellLaw P T =
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P :=
  lintegral_cellLaw_eq P T (F := fun y ω ↦ Z y ω ^ t) (fun y ↦ (hZ y).pow_const t)
    fun y ω ↦ Real.rpow_nonneg (hZ0 y ω) t

/-- Lemma 4.4(i) for the random cell: `Z = (Z_y)_{y ∈ T}` with `y` uniform. -/
theorem liwa_upper (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {Z : T → Ω → ℝ} (hZ : ∀ y, Measurable (Z y))
    (hZ0 : ∀ y ω, 0 ≤ Z y ω) {β v t₀ t₁ δ K₀ H p : ℝ}
    (hv : 0 < v) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hδ : 0 ≤ δ) (hK : 0 ≤ K₀) (hH : 0 < H)
    (hmom : ∀ t, t₀ ≤ t → t ≤ t₁ →
      0 < ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P).toReal -
        (β * t + v / 2 * t ^ 2) * H| ≤ δ * t ^ 2 * H + K₀)
    (hp : t₀ ≤ p ∧ p ≤ t₁) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦
      if Real.exp ((β + v * p) * H) ≤ Z y ω then 1 else 0) ∂P ≤
      ENNReal.ofReal (Real.exp (-(v / 2 - δ) * p ^ 2 * H + K₀)) := by
  rw [← cellLaw_apply_le P T hZ]
  refine Tilt.litilt_upper (cellLaw P T) (Z := fun z ↦ Z z.1 z.2)
    (measurable_from_prod_countable_right hZ).aemeasurable (fun z ↦ hZ0 _ _) hv ht₀ ht hδ hK hH
    (fun t h1 h2 ↦ ?_) hp
  simpa only [lintegral_cellLaw_rpow P T hZ hZ0] using hmom t h1 h2

/-- Lemma 4.4(ii) for the random cell. -/
theorem liwa_lower (P : Measure Ω) [IsProbabilityMeasure P] (T : Set (Fin d → ℤ))
    [Fintype T] [Nonempty T] {Z : T → Ω → ℝ} (hZ : ∀ y, Measurable (Z y))
    (hZ0 : ∀ y ω, 0 ≤ Z y ω) {β v t₀ t₁ δ K₀ H p s : ℝ}
    (hv : 0 < v) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hδ : 0 ≤ δ) (hK : 0 ≤ K₀) (hH : 0 < H)
    (hmom : ∀ t, t₀ ≤ t → t ≤ t₁ →
      0 < ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂P).toReal -
        (β * t + v / 2 * t ^ 2) * H| ≤ δ * t ^ 2 * H + K₀)
    (hp : t₀ ≤ p) (hs : 0 < s) (hps : p + 3 * s ≤ t₁)
    (hcond : 2 * δ * (p + 3 * s) ^ 2 * H + 2 * K₀ + Real.log 4 ≤ v / 2 * s ^ 2 * H) :
    ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
        δ * (p + 2 * s) ^ 2) * H - K₀ - Real.log 2)) ≤
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦
        if Real.exp ((β + v * p) * H) ≤ Z y ω then 1 else 0) ∂P := by
  rw [← cellLaw_apply_le P T hZ]
  refine Tilt.litilt_lower (cellLaw P T) (Z := fun z ↦ Z z.1 z.2)
    (measurable_from_prod_countable_right hZ).aemeasurable (fun z ↦ hZ0 _ _) hv ht₀ ht hδ hK hH
    (fun t h1 h2 ↦ ?_) hp hs hps hcond
  simpa only [lintegral_cellLaw_rpow P T hZ hZ0] using hmom t h1 h2

end LagrangianIntermittency.WingsGradient
