module

public import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Fresh.Shell.Displays
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second moments of the one-shell matrices

Pointwise square integrability and the bounds used to pass from the Dirichlet matrices
to the stationary covariance in AZ, Lemma 6.2.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

theorem memLp_two_of_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).2
        (hB.trans_lt ENNReal.ofReal_lt_top)⟩

omit [NeZero d] in
theorem lintegral_oneShellEntry_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Mat d) (i j : Fin d) :
    ∫⁻ ω, ENNReal.ofReal (A ω i j ^ 2) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ 2) ∂μ := by
  refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (A ω i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_matrixOperatorNorm _ i j) 2

theorem memLp_oneShellStationary_apply (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (x : Vec d) (k : ℤ) (i j : Fin d) :
    MemLp (fun ω : ℤ → ShellField d ↦ oneShellStationary x (ω k) i j) 2 M.P.toMeasure := by
  obtain ⟨C, _, hC⟩ := exists_oneShellStationary_bounds d
  exact memLp_two_of_lintegral_sq_le
    ((measurable_oneShellStationary_apply x i j).comp (ShellField.measurable_shellCoordinate k))
    ((lintegral_oneShellEntry_sq_le M.P.toMeasure _ i j).trans (hC M γ cstar hM k x).2.1)

end AnomalousScaling.Fresh
