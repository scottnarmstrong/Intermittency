module

import MatrixChaos.Provider.tendstoInMeasure_sepM
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.sepM

/-! # `tendstoInMeasure_sepM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:427`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 4.6(ii): if `γ ≥ d(d + 2)/2`, then `ρ_t⁻¹ M_t(f) → 0` in probability (entrywise) for
every `f ∈ L²(ℝ^d)` with compact support, `M_t(f) = ∫ f E_t dx`. -/
theorem tendstoInMeasure_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : d * (d + 2) / 2 ≤ β ^ 2)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : MemLp f 2)
    (hfs : HasCompactSupport f) (i j : Fin d) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω => (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t f ω i j) atTop
      0 :=
  by exact MatrixChaos.Provider.tendstoInMeasure_sepM hd hk₀ hrad hγ hX hE' hf2 hfs i j

end MatrixChaos
