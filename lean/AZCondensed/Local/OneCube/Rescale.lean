module

public import AZCondensed.Frozen.Defs.homogenizationError
public import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-! # Scalar normalization for the one-cube comparison -/

public section

open Homogenization MeasureTheory Algsuperdiff.Section4.Support

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem atom_rescale (U : Set (Vec d)) (a : CoeffField d)
    {σ : ℝ} (hσ : 0 < σ) :
    homogenizationAtom U (σ⁻¹ • a) 1 = homogenizationAtom U a σ := by
  have ht : (fun x ↦ matTranspose ((σ⁻¹ • a) x)) =
      σ⁻¹ • (fun x ↦ matTranspose (a x)) := by
    funext x i j
    rfl
  have hr (b : CoeffField d) (e : Vec d) :
      ResponseJ U e e (σ⁻¹ • b) =
        ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b := by
    rw [responseJ_homogeneous_coeffField U e e b (inv_pos.mpr hσ),
      Real.sqrt_inv, inv_inv]
  unfold homogenizationAtom
  simp only [Real.sqrt_one, inv_one, one_smul, ht]
  congr 1
  ext r
  constructor
  · rintro ⟨b, hb | hb, e, he, rfl⟩
    · subst b
      exact ⟨a, Or.inl rfl, e, he, hr a e⟩
    · subst b
      exact ⟨_, Or.inr rfl, e, he, hr _ e⟩
  · rintro ⟨b, hb | hb, e, he, rfl⟩
    · subst b
      exact ⟨_, Or.inl rfl, e, he, (hr a e).symm⟩
    · subst b
      exact ⟨_, Or.inr rfl, e, he, (hr _ e).symm⟩

/-- Lemma 3.6 (coefficient rescale). Dividing a coefficient and its comparator by the same positive
scalar preserves the atom and every multiscale error. The equation rescales with the forcing. -/
theorem homogenizationAtom_error_normalize (a : CoeffField d) {σ : ℝ} (hσ : 0 < σ) :
    (∀ U : Set (Vec d), homogenizationAtom U (σ⁻¹ • a) 1 =
      homogenizationAtom U a σ) ∧
    (∀ (z : Vec d) (n : ℤ) (s : ℝ), homogenizationError z n s (σ⁻¹ • a) 1 =
      homogenizationError z n s a σ) ∧
    (∀ (U : Set (Vec d)) (u : H1Function U) (g : Vec d → Vec d),
      IsDivFormWeakSolutionOn a U u g ↔ IsDivFormWeakSolutionOn (σ⁻¹ • a) U u (σ⁻¹ • g)) := by
  refine ⟨fun U ↦ atom_rescale U a hσ, ?_, ?_⟩
  · intro z n s
    unfold homogenizationError
    simp_rw [atom_rescale _ a hσ]
  · intro U u g
    unfold IsDivFormWeakSolutionOn
    simp only [Pi.smul_apply, smul_matVecMul, vecDot_smul_left, integral_const_mul]
    constructor
    · intro h v
      rw [h v, mul_neg]
    · intro h v
      apply mul_left_cancel₀ (inv_ne_zero hσ.ne')
      rw [h v, mul_neg]

end AZCondensed.Local.OneCube
