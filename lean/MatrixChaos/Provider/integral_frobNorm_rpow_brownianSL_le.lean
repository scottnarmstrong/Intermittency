module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Proof of `MatrixChaos.integral_frobNorm_rpow_brownianSL_le`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem integral_frobNorm_rpow_brownianSL_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {q : ℝ} (hq : 2 ≤ q) (t : ℝ≥0) :
    Integrable (fun ω => frobNorm (brownianSL hG t ω) ^ q) P ∧
      ∫ ω, frobNorm (brownianSL hG t ω) ^ q ∂P ≤
        (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) * t / 2) := by
  have h := (hG.transpose hd).integral_frobNorm_rpow_dyadicLimit_le hd 1 t hq
    (tendstoInL2_eulerProduct_transpose_brownianSL hG t)
  have e : ∀ M : Matrix (Fin d) (Fin d) ℝ, frobNorm Mᵀ = frobNorm M := fun M => by
    refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).1 ?_
    simp only [frobNorm_sq_eq_sum_entries, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hc : q * (q - 1) / 2 * (1 ^ 2 * tensorC (1 / 2) (1 / 2)) * (t : ℝ) =
      q * (q - 1) * t / 2 := by
    rw [tensorC]
    ring
  simpa only [e, hc] using h

end MatrixChaos.Provider
