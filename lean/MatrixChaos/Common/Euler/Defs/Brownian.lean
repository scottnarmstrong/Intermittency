module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The Brownian motion on `sl(d)` as a driver

`β G` is a driver of Euler products with constant covariance density `β² 𝖢`
(`sections/06-pf-brownian.tex:12`: "for example `β G`, with `Σ = β² 𝖢`").
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- For a Brownian motion `G` on `sl(d)`, `β G` is an Euler driver on every `[0, Λ]`, with the
constant density `β² 𝖢(σ_S², σ_Ω²)`. -/
theorem IsSlBrownian.isEulerDriver (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (Λ : ℝ≥0) :
    IsEulerDriver P Λ (β ^ 2 * ⨆ (i) (j) (k) (l), |isoTensor d σS2 σΩ2 i j k l|)
      (fun t ω => β • G t ω) (fun _ i j k l => β ^ 2 * isoTensor d σS2 σΩ2 i j k l) where
  measurable t := (hG.measurable t).const_smul β
  continuousOn ω := ((hG.continuous ω).const_smul β).continuousOn
  zero := hG.zero.mono fun ω h => by simp [h]
  gaussian := by
    have h : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
    exact (h.smul fun _ => β).restrict (Set.Iic Λ)
  indepIncrements n t ht := hG.indepIncrements.smul β n (fun i => (t i : ℝ≥0)) ht
  centred τ _ k l := by
    simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, ((hG.cov τ).1 k l).2, mul_zero]
  sig_measurable _ _ _ _ := measurable_const
  sig_bound _ _ i j k l := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    gcongr
    exact le_ciSup_of_le (Finite.bddAbove_range _) i <|
      le_ciSup_of_le (Finite.bddAbove_range _) j <|
      le_ciSup_of_le (Finite.bddAbove_range _) k <|
      le_ciSup (f := fun l => |isoTensor d σS2 σΩ2 i j k l|) (Finite.bddAbove_range _) l
  cov τ _ i j k l := by
    have h : ∫ ω, G τ ω i j * G τ ω k l ∂P = τ * isoTensor d σS2 σΩ2 i j k l :=
      congrFun (congrFun (congrFun (congrFun (hG.cov τ).2 i) j) k) l
    simp only [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β, integral_const_mul, h,
      intervalIntegral.integral_const, sub_zero]
    ring

end MatrixChaos
