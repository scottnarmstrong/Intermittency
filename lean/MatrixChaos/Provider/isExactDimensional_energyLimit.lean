module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
import MatrixChaos.Frozen.localDim_energyDir
import MatrixChaos.Spectra.BadCells.Main
import MatrixChaos.Spectra.ExactDimension.Energy
import MatrixChaos.Spectra.Tilt.Main

/-! Proof of `MatrixChaos.isExactDimensional_energyLimit` (Theorem 4.11), from Lemmas 12.1, 12.2,
12.5 and 12.8. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

universe u

variable {d : ℕ}

/-- Theorem 4.11 (`01-statements.tex:474-476`): for `0 < v < 2d` and `D_E := d - v/2`, almost surely
`tr 𝓜_∞` is exact dimensional of dimension `D_E`, so is `ξ · 𝓜_∞ ξ` for every `ξ ∈ 𝕊^{d-1}` at once,
and for every bounded Borel set `A` with `tr 𝓜_∞(A) > 0` the four Hausdorff and packing dimensions
of `tr 𝓜_∞|_A` are `D_E`. For `Ĉ` and `β² = γ` in the indicated subcritical interval, the value is
`D_E = d - 2γ/(d + 2)`. -/
theorem isExactDimensional_energyLimit (hd : 2 ≤ d) :
    (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
       {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
       {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}, SatisfiesK2 k₀ 1 φ →
       ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}, β ≠ 0 →
       energyExponent d σS2 β < 2 * d →
       ∀ {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
         {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
         ∀ (hν : IsEnergyLimit hX β ν dens),
        ∀ᵐ ω ∂P,
          IsExactDimensional (ν ω) (d - energyExponent d σS2 β / 2) ∧
          (∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
            IsExactDimensional (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ) (d - energyExponent d σS2 β / 2)) ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
            ∀ (hAb : Bornology.IsBounded A) (hApos : 0 < ν ω A),
            let μA := (ν ω).restrict A
            haveI : IsLocallyFiniteMeasure (ν ω) := (hν.1 ω).locallyFinite
            haveI : IsFiniteMeasure μA := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
            have hμA : μA ≠ 0 := by
              intro hzero
              have hmass : μA univ = ν ω A := by simp [μA]
              exact hApos.ne (by simpa [hzero] using hmass)
            lowerDimH μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            upperDimH μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            lowerDimP μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            upperDimP μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal)) ∧
    ∀ {γ : ℝ}, 0 < γ → γ < d * (d + 2) / 2 → ∀ {β : ℝ}, β ^ 2 = γ →
      0 < energyExponent d (1 / 2) β ∧ energyExponent d (1 / 2) β < 2 * d ∧
        (d : ℝ) - energyExponent d (1 / 2) β / 2 = d - 2 * γ / (d + 2) :=
  isExactDimensional_energyLimit_of_approvedInputs tilt_measures badCells localDim_energyDir hd

end MatrixChaos.Provider
