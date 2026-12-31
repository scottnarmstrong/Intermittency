module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.energyDir
import MatrixChaos.Common.Direction.BallRatio
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Common.Radon.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Proof of `MatrixChaos.localDim_energyDir`. -/

/-! Lemma 12.2. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Directional local dimensions agree with those of the trace almost everywhere for each
direction. Exact dimensionality along an orthonormal basis transfers to the trace and all
directions. -/
theorem localDim_energyDir {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h𝓜 : IsSymPosRadon ν dens) :
    (∃ G : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧ ν Gᶜ = 0 ∧
      ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), ∀ᵐ x ∂(energyDir ν dens h𝓜 e he), x ∈ G →
        lowerLocalDim (energyDir ν dens h𝓜 e he) x = lowerLocalDim ν x ∧
        upperLocalDim (energyDir ν dens h𝓜 e he) x = upperLocalDim ν x) ∧
    ∀ (b : Fin d → Fin d → ℝ), ∀ (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0),
      ∀ s : ℝ, (∀ i, IsExactDimensional (energyDir ν dens h𝓜 (b i) (by simpa using hb i i)) s) →
        IsExactDimensional ν s ∧
        ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), IsExactDimensional (energyDir ν dens h𝓜 e he) s := by
  have : IsLocallyFiniteMeasure ν := h𝓜.locallyFinite
  have hdir (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) :
      ∀ᵐ x ∂(energyDir ν dens h𝓜 e he),
        lowerLocalDim (energyDir ν dens h𝓜 e he) x = lowerLocalDim ν x ∧
        upperLocalDim (energyDir ν dens h𝓜 e he) x = upperLocalDim ν x :=
    Direction.ae_localDim_withDensity (Direction.measurable_direction_density h𝓜 e)
      ENNReal.ofReal_ne_top (fun x => ENNReal.ofReal_le_ofReal (Direction.direction_density_le h𝓜 e x))
  constructor
  · exact ⟨ν.support, ν.isClosed_support.measurableSet, ν.measure_compl_support,
      fun e he => (hdir e he).mono fun _ hx _ => hx⟩
  · intro b hb s hbDim
    have hν : IsExactDimensional ν s := by
      change ∀ᵐ x ∂ν, lowerLocalDim ν x = s ∧ upperLocalDim ν x = s
      simp only [show ae ν = _ from congrArg ae (Direction.trace_eq_sum_energyDir h𝓜 b hb), Measure.ae_sum_iff]
      intro i
      have hi := hdir (b i) (by simpa using hb i i)
      filter_upwards [hi, hbDim i] with x hx hd
      exact ⟨hx.1.symm.trans hd.1, hx.2.symm.trans hd.2⟩
    refine ⟨hν, fun e he => ?_⟩
    change ∀ᵐ x ∂(energyDir ν dens h𝓜 e he), _
    have hac : energyDir ν dens h𝓜 e he ≪ ν := withDensity_absolutelyContinuous _ _
    filter_upwards [hdir e he, hac.ae_le hν] with x hx hd
    exact ⟨hx.1.trans hd.1, hx.2.trans hd.2⟩

end MatrixChaos.Provider
