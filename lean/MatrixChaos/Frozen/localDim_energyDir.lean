module

import MatrixChaos.Provider.localDim_energyDir
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.IsSymPosRadon

/-! # `localDim_energyDir`

Source: *Matrix multiplicative chaos*, Lemma 12.2, `sections/12-spectra.tex:17-22`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 12.2 (`12-spectra.tex:17-19`): for a `Sym₊(d)`-valued Radon measure `𝓜 = Π ν` (`ν = 𝓜^tr = tr 𝓜`,
`𝓜^e = e · 𝓜 e = energyDir ν Π e`) there is a Borel set `G` of full `ν`-measure such that for all `e ∈ 𝕊^{d-1}` the
local dimensions of `𝓜^e` and `ν` coincide `𝓜^e`-almost everywhere on `G`; and if every `𝓜^{e_i}`, for an orthonormal
basis `(e_i)`, is exact dimensional of dimension `s`, so are `ν` and every `𝓜^e`. -/
theorem localDim_energyDir {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h𝓜 : IsSymPosRadon ν dens) :
    (∃ G : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧ ν Gᶜ = 0 ∧
      ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), ∀ᵐ x ∂(energyDir ν dens h𝓜 e he), x ∈ G →
        lowerLocalDim (energyDir ν dens h𝓜 e he) x = lowerLocalDim ν x ∧
        upperLocalDim (energyDir ν dens h𝓜 e he) x = upperLocalDim ν x) ∧
    ∀ (b : Fin d → Fin d → ℝ), ∀ (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0),
      ∀ s : ℝ, (∀ i, IsExactDimensional (energyDir ν dens h𝓜 (b i) (by simpa using hb i i)) s) →
        IsExactDimensional ν s ∧
        ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), IsExactDimensional (energyDir ν dens h𝓜 e he) s :=
  by exact MatrixChaos.Provider.localDim_energyDir h𝓜

end MatrixChaos
