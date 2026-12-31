module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorAExp
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Lengths.Law.Brownian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Proof of `MatrixChaos.hasLaw_log_norm_leftBrownian`: Proposition 2.6(i) at a fixed time: `log |𝐇_t e|` has law
`𝒩(β² a(𝖢) t, β² b(𝖢) t)` and `E[|𝐇_t e|^p] = exp(β² A_𝖢(p) t)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.6(i) at a fixed time (`01-statements.tex:111`): for `e ∈ S^{d-1}` and `t ≥ 0`, `log |𝐇_t e|` has the
law `𝒩(β² a(𝖢) t, β² b(𝖢) t)`, and `E[|𝐇_t e|^p] = exp(β² A_𝖢(p) t)` for every real `p`. -/
theorem hasLaw_log_norm_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {e : Fin d → ℝ}
    (he : e ⬝ᵥ e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ e)))
        (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * t)
          (Real.toNNReal (β ^ 2 * tensorB d σS2 * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ p ∂P =
          Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 p * t) :=
  by
  have hL := (leftBrownian_spec hG β t).1
  have hLaw := Lengths.hasLaw_log_norm_leftBrownian_of_tendsto hd hS hΩ hne hG β he t hL
  refine ⟨hLaw, ?_⟩
  have he₀ : e ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at he
    exact zero_ne_one he
  have hpos : ∀ᵐ ω ∂P, 0 < euclidNorm (leftBrownian hG β t ω *ᵥ e) :=
    (Brownian.ae_det_dyadicLimit hd hG β t hL).mono fun ω hdet => by
      have hvec : leftBrownian hG β t ω *ᵥ e ≠ 0 := fun hzero =>
        Real.exp_ne_zero _ (hdet.symm.trans (Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he₀, hzero⟩))
      apply Real.sqrt_pos.2
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) ?_
      exact fun h => hvec (dotProduct_self_eq_zero.mp h.symm)
  have hb : 0 ≤ β ^ 2 * tensorB d σS2 * (t : ℝ) := by
    unfold tensorB
    positivity
  intro p
  have hpow : (fun ω => euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ p) =ᵐ[P]
      fun ω => Real.exp (p * Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ e))) :=
    hpos.mono fun _ h => by
      dsimp only
      rw [Real.rpow_def_of_pos h, mul_comm]
  refine ⟨(integrable_congr hpow).mpr (hLaw.integrable_comp (integrable_exp_mul_gaussianReal p)), ?_⟩
  rw [integral_congr_ae hpow]
  change mgf _ P p = _
  rw [mgf_gaussianReal hLaw, Real.coe_toNNReal _ hb, tensorAExp]
  congr 1
  ring

end MatrixChaos.Provider
