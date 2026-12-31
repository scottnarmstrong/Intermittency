module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The exponential moment of a scale separation (`sections/06-floor.tex:75-79`)

For `ℕ`-valued `Z` with `P[Z ≥ N] ≤ c e^{-aN}` and `λ < a`, `E[e^{λZ}] ≤ ∑_k e^{λk} P[Z ≥ k]
≤ c / (1 - e^{-(a-λ)})`, since `e^{λZ} ≤ ∑_{k ≤ Z} e^{λk}`. -/

public section

open MeasureTheory

namespace LagrangianIntermittency

/-- `E[e^{λZ}] ≤ c / (1 - e^{-(a-λ)})` for `λ < a`. -/
theorem lifloor_expMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Z : Ω → ℕ}
    (hZ : Measurable Z) {c a lam : ℝ} (hc : 0 ≤ c) (hla : lam < a)
    (htail : ∀ N : ℕ, μ {ω | N ≤ Z ω} ≤ ENNReal.ofReal (c * Real.exp (-(a * N)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂μ ≤
      ENNReal.ofReal (c / (1 - Real.exp (-(a - lam)))) := by
  classical
  have hmeas : ∀ N : ℕ, MeasurableSet {ω | N ≤ Z ω} := fun N ↦
    hZ (measurableSet_Ici : MeasurableSet (Set.Ici (N : ℕ)))
  set r : ℝ := Real.exp (-(a - lam)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; simpa using Real.exp_lt_exp.2 (neg_neg_of_pos (sub_pos.2 hla))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ≤
      ∑' N : ℕ, {ω | N ≤ Z ω}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (lam * N))) ω := by
    intro ω
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (Z ω))
    rw [Set.indicator_of_mem (by simp : ω ∈ {ω' | Z ω ≤ Z ω'})]
  calc _ ≤ ∫⁻ ω, ∑' N : ℕ, {ω | N ≤ Z ω}.indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (lam * N))) ω ∂μ := lintegral_mono hpt
    _ = ∑' N : ℕ, ENNReal.ofReal (Real.exp (lam * N)) * μ {ω | N ≤ Z ω} := by
        rw [lintegral_tsum fun N ↦ (measurable_const.indicator (hmeas N)).aemeasurable]
        refine tsum_congr fun N ↦ ?_
        rw [lintegral_indicator_const (hmeas N)]
    _ ≤ ∑' N : ℕ, ENNReal.ofReal (c * r ^ N) := by
        refine ENNReal.tsum_le_tsum fun N ↦ ?_
        refine (mul_le_mul' le_rfl (htail N)).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [hr, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2; ring
    _ = ENNReal.ofReal (∑' N : ℕ, c * r ^ N) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left c)).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

end LagrangianIntermittency
