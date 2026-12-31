module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Spectra.BadCells.Main
import MatrixChaos.Spectra.Tilt.Main
import MatrixChaos.Spectra.TiltAssembly.Conditional

/-! # Lemma 12.9 (`12-spectra.tex:150-163`): all tilts at once

The conditional form applied to Lemma 12.5 (`tilt_measures`) and Lemma 12.8 (`badCells`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 12.9 (`12-spectra.tex:150-152`), all tilts at once: for an admissible pair `(μ, 𝒟)`,
almost surely, for every `θ ∈ 𝒟` and every open cube `V`, `dim_H E_μ(α_θ; V) ≥ d - I_θ`. -/
theorem hausdorffDim_exactLevelSet_tilt (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    (∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ traceTiltDomain d hd v hv0), ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
      (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.choose) : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (ν ω) (qrLevel d v (tiltPoint d hd v θ hθmem.choose)) (openCube a r hr) (openCube_isOpen a r hr))) ∧
    ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
      ∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ dirTiltDomain d hd v hv0), ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
        (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.1) : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ)
            (qrLevel d v (tiltPoint d hd v θ hθmem.1)) (openCube a r hr) (openCube_isOpen a r hr)) :=
  hausdorffDim_exactLevelSet_tilt_of_approvedInputs tilt_measures badCells hd hS hΩ hk₀ hX hβ hv hν

end MatrixChaos
