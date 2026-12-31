module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import IntermittentField.Dissipation.Moments.Osc.Averages
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# From `σ̄_n` to `σ̄_m` (Theorem 3.9, `04-similarity.tex:22`)

`E[(D_Q/σ̄_m)^q] = (σ̄_n/σ̄_m)^q E[(D_Q/σ̄_n)^q]`, so that `log E[(D_Q/σ̄_m)^q] = log E[(D_Q/σ̄_n)^q] - q log(σ̄_m/σ̄_n)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The normalisation of the dissipation of a cell by `s₂` instead of `s₁` multiplies its `q`-th moment
by `(s₁/s₂)^q`. -/
theorem limomA_renorm (M : ABKModel d) [NeZero d] {n m : ℤ} (ξ : Vec d)
    {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s₂) ^ q) ∂M.P.toMeasure) =
      ENNReal.ofReal ((s₁ / s₂) ^ q) * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s₁) ^ q) ∂M.P.toMeasure := by
  have hD0 (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
      0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω :=
    compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hc : 0 ≤ (s₁ / s₂) ^ q := by positivity
  have e (ω : ℤ → ShellField d) : (cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s₂) ^ q) =
      (s₁ / s₂) ^ q * cellAvg (cellIndex d n (m - 2)) fun y ↦
        (dissipation M m (cube (latticePt n y) n) ξ ω / s₁) ^ q := by
    unfold cellAvg
    rw [← mul_div_assoc, mul_finsum]
    congr 1
    refine finsum_congr fun y ↦ ?_
    have : dissipation M m (cube (latticePt n y) n) ξ ω / s₂ =
        s₁ / s₂ * (dissipation M m (cube (latticePt n y) n) ξ ω / s₁) := by field_simp
    simp only []
    rw [this, Real.mul_rpow (by positivity) (div_nonneg (hD0 y ω) h₁.le)]
  simp only [e, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end LagrangianIntermittency
