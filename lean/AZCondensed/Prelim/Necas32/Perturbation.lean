module

public import AZCondensed.Prelim.Necas3.SkewRescale
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
import AZCondensed.Prelim.Necas3.Perturbation
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Prelim.Necas32.ErrorIdentity

/-! Skew perturbation bounds on a subcube and for the multiscale error. -/

public section

open MeasureTheory Homogenization

namespace AZCondensed.Necas

variable {d : ℕ}

/-- Equation (3.15) (rescaled atom). The perturbed response atom of a subcube is controlled by its
inherited budget and by the corresponding discounted budget on the parent. -/
theorem exists_rescaled_skew_atom_le (hDim : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z m) a → ∀ (ν : ℝ), 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (J σ : ℝ), 64 ≤ J → 0 < σ →
      ∀ (H : CoeffField d) (D : Vec d → Vec d →L[ℝ] Mat d)
        (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)),
        IsSkewW2InfinityOn (cube z m) H D T →
        let t := homogenizationError z m (1 / J) a σ + σ⁻¹ * skewW2ScaleNorm (cube z m) m H D T
        ∀ (l : ℤ), l ≤ m → ∀ i ∈ cellIndex d l m,
          let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
          let b := (3 : ℝ) ^ (((m - l : ℤ) : ℝ) / J) * t
          homogenizationAtom (cube y l) (fun x ↦ a x + H x) σ ≤ C * b ^ 2 * (1 + b) ^ 4 ∧
          C * b ^ 2 * (1 + b) ^ 4 ≤
            C * (3 : ℝ) ^ (6 * ((m - l : ℤ) : ℝ) / J) * t ^ 2 * (1 + t) ^ 4 := by
  let : NeZero d := ⟨by omega⟩
  exact exists_rescaled_skew_atom_le_of_inputs hDim homogenizationError_subcube_bounds

/-- Equation (3.15). Summation of the subcube bounds gives the faster discounted error estimate for
the perturbed coefficient. -/
theorem exists_homogenizationError_add_skew_le (hDim : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z m) a → ∀ (ν : ℝ), 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (J σ : ℝ), 64 ≤ J → 0 < σ →
      ∀ (H : CoeffField d) (D : Vec d → Vec d →L[ℝ] Mat d)
        (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)),
        IsSkewW2InfinityOn (cube z m) H D T →
        let t := homogenizationError z m (1 / J) a σ + σ⁻¹ * skewW2ScaleNorm (cube z m) m H D T
        homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ ≤ C * t * (1 + t) ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  exact exists_homogenizationError_add_skew_le_of_inputs hDim homogenizationError_subcube_bounds
    (fun z m a _ _ σ s _ _ hs _ ↦ homogenizationError_sq_eq_tsum z m a σ s hs)

end AZCondensed.Necas
