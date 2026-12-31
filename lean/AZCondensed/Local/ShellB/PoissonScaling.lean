module

public import AZCondensed.Frozen.Defs.homogenizationError
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-! Scalar normalization of the coefficient response in the Poisson estimate. -/

public section

open Homogenization MeasureTheory

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_atom_normalized (U : Set (Vec d)) (a : CoeffField d)
    {σ : ℝ} (hσ : 0 < σ) :
    homogenizationAtom U (σ⁻¹ • a) 1 = homogenizationAtom U a σ := by
  have hres (a' : CoeffField d) (e : Vec d) :
      ResponseJ U e e (σ⁻¹ • a') =
        ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) a' := by
    rw [responseJ_homogeneous_coeffField U e e a' (inv_pos.mpr hσ), Real.sqrt_inv, inv_inv]
  have htrans :
      (fun x ↦ matTranspose ((σ⁻¹ • a) x)) = σ⁻¹ • (fun x ↦ matTranspose (a x)) := by
    funext x
    ext i j
    rfl
  unfold homogenizationAtom
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Real.sqrt_one, inv_one, one_smul, htrans]
  constructor
  · rintro ⟨b, hb | hb, e, he, rfl⟩
    · exact ⟨a, Or.inl rfl, e, he, hb ▸ hres a e⟩
    · exact ⟨_, Or.inr rfl, e, he, hb ▸ hres _ e⟩
  · rintro ⟨b, hb | hb, e, he, rfl⟩
    · exact ⟨σ⁻¹ • a, Or.inl rfl, e, he, hb ▸ (hres a e).symm⟩
    · exact ⟨_, Or.inr rfl, e, he, hb ▸ (hres _ e).symm⟩

/-- Dividing the coefficient by its comparator converts the error into
the error with unit comparator. -/
theorem homogenizationError_normalized (z : Vec d) (m : ℤ) (s : ℝ) (a : CoeffField d)
    {σ : ℝ} (hσ : 0 < σ) :
    homogenizationError z m s (σ⁻¹ • a) 1 = homogenizationError z m s a σ := by
  simp only [homogenizationError, shellB_atom_normalized _ _ hσ]

end AZCondensed.Local
