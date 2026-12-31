module

import MatrixChaos.Provider.matrixIntegral_sepChaos_mul_transpose
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.muI
public import MatrixChaos.Frozen.Defs.muOmega
public import MatrixChaos.Frozen.Defs.muS
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.symTracelessPart

/-! # `matrixIntegral_sepChaos_mul_transpose`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:353-362`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(iii), (e.sep.twopoint): for all `t ≥ 0`, `x, y` and `B`,
`E[E_t(x) B E_t(y)ᵗ] = (tr B / d) e^{β² μ_I K_t(x,y)} Id + e^{β² μ_S K_t(x,y)} S_B
+ e^{β² μ_Ω K_t(x,y)} Ω_B`. -/
theorem matrixIntegral_sepChaos_mul_transpose (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) :
    (∀ i j, Integrable (fun ω => (sepChaos hX β t x ω * B * (sepChaos hX β t y ω)ᵀ) i j) P) ∧
    matrixIntegral P (fun ω => sepChaos hX β t x ω * B * (sepChaos hX β t y ω)ᵀ) =
      (B.trace / d * Real.exp (β ^ 2 * muI σS2 σΩ2 * kernelK k₀ t x y)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) +
        Real.exp (β ^ 2 * muS d σS2 σΩ2 * kernelK k₀ t x y) • symTracelessPart B +
        Real.exp (β ^ 2 * muOmega d σS2 σΩ2 * kernelK k₀ t x y) • skewPart B :=
  by exact MatrixChaos.Provider.matrixIntegral_sepChaos_mul_transpose hd hS hΩ hne hk₀ hk₀1 hX β t x y B

end MatrixChaos
