module

public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import SpontaneousStochasticity.Frozen.Defs.ShellSequence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The scaled shells of the model

Under `M.P` the shell `ω (-n)` has the law of `triadicScale γ (-n) (ω 0)` (`ShellLawPrefix.marginal_scaling`),
and the point values of `triadicScale γ k j` are the values of `j` at the points `3^{-k} x`, multiplied by
`3^{γk}`: a scaled centred Gaussian process is again one (`qianG_gaussian_triadicScale`).
Source: *Quenched intermittency*, `sections/07-flat.tex:98` (the shells `𝐣_n` are scaled copies of `𝐣_0`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The point values of `triadicScale γ k Y` form a centred Gaussian process if those of `Y` do. -/
theorem qianG_gaussian_triadicScale {P : Measure Ω} {Y : Ω → ShellField d}
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : Ω) ↦ (Y ω).val.1 t.1 t.2.1 t.2.2) P) (γ : ℝ) (k : ℤ) :
    IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : Ω) ↦
        (ShellField.triadicScale γ k (Y ω)).val.1 t.1 t.2.1 t.2.2) P := by
  set c : ℝ := Real.rpow 3 (γ * (k : ℝ))
  set r : ℝ := (((3 : ℝ) ^ k)⁻¹)
  have e : (fun (t : Vec d × Fin d × Fin d) (ω : Ω) ↦
        (ShellField.triadicScale γ k (Y ω)).val.1 t.1 t.2.1 t.2.2) =
      fun t ω ↦ c • ((fun (t : Vec d × Fin d × Fin d) (ω : Ω) ↦ (Y ω).val.1 t.1 t.2.1 t.2.2)
        (r • t.1, t.2.1, t.2.2) ω) := by
    funext t ω
    simp [ShellField.triadicScale_apply, c, r]
  rw [e]
  refine ⟨(hG.1.comp_right (fun t : Vec d × Fin d × Fin d ↦ (r • t.1, t.2.1, t.2.2))).smul
    (fun _ ↦ c), fun t ↦ ?_⟩
  simp only [smul_eq_mul, integral_const_mul]
  rw [show ∫ ω, (Y ω).val.1 (r • t.1) t.2.1 t.2.2 ∂P = 0 from hG.2 (r • t.1, t.2.1, t.2.2), mul_zero]

end QuenchedIntermittency
