module

public import QuenchedIntermittency.Gaussian.Density.ShellActions
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Fourier symbols of the shell orbit

Translation gives a Fourier phase and orthogonal conjugation rotates the frequency
and the value. A translation can make the real part of a nonzero symbol nonzero.
-/

public section

open MeasureTheory Homogenization IntermittentField FourierTransform
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped FourierTransform SchwartzMap Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => EuclideanSpace ℂ (Fin d)

/-- Complex-linear extension of a real Euclidean rotation. -/
noncomputable def densityComplexRotation (R : E ≃ₗᵢ[ℝ] E) : H →L[ℂ] H := by
  let L : H →L[ℝ] H := (euclideanOfReal.comp (R.toContinuousLinearEquiv.toContinuousLinearMap.comp
    euclideanRe)) + Complex.I • (euclideanOfReal.comp
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp euclideanIm))
  have hL (z : H) (i : Fin d) : L z i =
      (R (euclideanRe z) i : ℂ) + Complex.I * (R (euclideanIm z) i : ℂ) := by
    simp [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let T : H →ₗ[ℂ] H :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c z ↦ by
        have hRe : euclideanRe (c • z) = c.re • euclideanRe z - c.im • euclideanIm z := by
          ext i
          simp [PiLp.smul_apply, PiLp.sub_apply, Complex.mul_re, smul_eq_mul]
        have hIm : euclideanIm (c • z) = c.re • euclideanIm z + c.im • euclideanRe z := by
          ext i
          simp [PiLp.smul_apply, PiLp.add_apply, Complex.mul_im, smul_eq_mul]
        ext i
        simp only [RingHom.id_apply, hL, hRe, hIm, map_sub, map_add, map_smul,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
          Complex.ofReal_sub, Complex.ofReal_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf
        rw [Complex.I_sq]
        ring }
  exact ⟨T, L.continuous⟩

/-- The extension rotates the real and imaginary parts separately. -/
theorem densityComplexRotation_apply (R : E ≃ₗᵢ[ℝ] E) (z : H) :
    densityComplexRotation R z =
      euclideanOfReal (R (euclideanRe z)) + Complex.I • euclideanOfReal (R (euclideanIm z)) := by
  unfold densityComplexRotation
  rfl

/-- A translated divergence has Fourier symbol given by the corresponding phase. -/
theorem densityTranslateShell_fourier (y : E) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) (ξ : E) :
    let b := sopathDiv_smooth_compact hf hfc
    let hg := densityTranslateShell_smooth_compact (densityCoordinates y) f hf hfc
    let g := sopathDiv_smooth_compact hg.1 hg.2
    𝓕 (⇑(densitySchwartz g.1 g.2)) ξ =
      Real.fourierChar (inner ℝ ξ y) • 𝓕 (⇑(densitySchwartz b.1 b.2)) ξ := by
  let b := sopathDiv_smooth_compact hf hfc
  let hg := densityTranslateShell_smooth_compact (densityCoordinates y) f hf hfc
  let g := sopathDiv_smooth_compact hg.1 hg.2
  let F := densitySchwartz b.1 b.2
  let G := densitySchwartz g.1 g.2
  change 𝓕 (⇑G) ξ = Real.fourierChar (inner ℝ ξ y) • 𝓕 (⇑F) ξ
  have he : (⇑G : E → H) = ⇑F ∘ (fun x ↦ x + y) := by
    funext x
    ext i
    simp only [F, G, densitySchwartz_apply, Function.comp_apply,
      densityTranslateShell_div, map_add]
  rw [he, ← real_inner_comm ξ y]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ E) (⇑F) y) ξ

/-- A rotated divergence has the rotated Fourier symbol of the original divergence. -/
theorem densityRotateShell_fourier (R : E ≃ₗᵢ[ℝ] E) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) (ξ : E) :
    let b := sopathDiv_smooth_compact hf hfc
    let hg := densityRotateShell_smooth_compact R f hf hfc
    let g := sopathDiv_smooth_compact hg.1 hg.2
    𝓕 (⇑(densitySchwartz g.1 g.2)) ξ =
      densityComplexRotation R (𝓕 (⇑(densitySchwartz b.1 b.2)) (R.symm ξ)) := by
  let b := sopathDiv_smooth_compact hf hfc
  let hg := densityRotateShell_smooth_compact R f hf hfc
  let g := sopathDiv_smooth_compact hg.1 hg.2
  let F := densitySchwartz b.1 b.2
  let G := densitySchwartz g.1 g.2
  let T := densityComplexRotation R
  change 𝓕 (⇑G) ξ = T (𝓕 (⇑F) (R.symm ξ))
  have he : (⇑G : E → H) = T ∘ (⇑F ∘ R.symm) := by
    funext x
    have hRe : euclideanRe (F (R.symm x)) =
        densityCoordinates.symm (sopathDiv f.val.1 (densityCoordinates (R.symm x))) := by
      ext i
      simp [F, densityCoordinates]
    have hIm : euclideanIm (F (R.symm x)) = 0 := by
      ext i
      simp [F]
    have h := densityRotateShell_div R f x
    ext i
    simp only [G, densitySchwartz_apply, Function.comp_apply, T, densityComplexRotation_apply,
      hRe, hIm, map_zero, smul_zero, add_zero, euclideanOfReal_apply]
    exact congrArg (fun v : E ↦ (v i : ℂ)) h
  have hi : Integrable (⇑F ∘ R.symm) := (R.symm.measurePreserving.integrable_comp_emb
    R.symm.toHomeomorph.measurableEmbedding).2 F.integrable
  rw [he, ← Real.fourier_comp_linearIsometry R.symm]
  rw [Real.fourier_eq, Real.fourier_eq, ← T.integral_comp_comm
    ((Real.fourierIntegral_convergent_iff ξ).2 hi)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (T.map_smul ((Real.fourierChar (-(inner ℝ x ξ))) : ℂ) (F (R.symm x))).symm)

private theorem density_fourier_ne_zero_off_origin [Nonempty (Fin d)]
    (F : 𝓢(E, H)) (hF : F ≠ 0) : ∃ ξ : E, ξ ≠ 0 ∧ (𝓕 F : 𝓢(E, H)) ξ ≠ 0 := by
  by_contra! h
  apply hF
  have hz : (𝓕 F : 𝓢(E, H)) = 0 := by
    apply SchwartzMap.ext
    intro x
    rw [zero_apply]
    have hc := closure_minimal (s := ({(0 : E)} : Set E)ᶜ)
      (t := {x | (𝓕 F : 𝓢(E, H)) x = 0}) (fun y hy ↦ h y hy)
      (isClosed_eq (𝓕 F : 𝓢(E, H)).continuous continuous_const)
    exact hc ((dense_compl_singleton (0 : E)).closure_eq.symm ▸ Set.mem_univ x)
  rw [← fourierInv_fourier_eq (F := 𝓢(E, H)) F, hz, fourierInv_zero]

/-- A translate of a shell with nonzero divergence has a Fourier symbol with nonzero
real part at a nonzero frequency. -/
theorem densityTranslateShell_exists_re_ne_zero [Nonempty (Fin d)] (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1)
    (hnz : ∃ x : Vec d, sopathDiv f.val.1 x ≠ 0) :
    ∃ y ξ : E, ξ ≠ 0 ∧
      let hg := densityTranslateShell_smooth_compact (densityCoordinates y) f hf hfc
      let g := sopathDiv_smooth_compact hg.1 hg.2
      euclideanRe (𝓕 (⇑(densitySchwartz g.1 g.2)) ξ) ≠ 0 := by
  let b := sopathDiv_smooth_compact hf hfc
  let F := densitySchwartz b.1 b.2
  obtain ⟨x, hx⟩ := hnz
  have hF : F ≠ 0 := by
    intro he
    apply hx
    funext i
    have hv := congrArg (fun u : 𝓢(E, H) ↦ u (densityCoordinates.symm x) i) he
    exact Complex.ofReal_eq_zero.mp (by
      simpa only [F, densitySchwartz_apply, densityCoordinates.apply_symm_apply, zero_apply,
        PiLp.zero_apply] using hv)
  obtain ⟨ξ, hξ, hξF⟩ := density_fourier_ne_zero_off_origin F hF
  by_cases hre : euclideanRe (𝓕 (⇑F) ξ) = 0
  · let y : E := ((4 * ‖ξ‖ ^ 2)⁻¹ : ℝ) • ξ
    refine ⟨y, ξ, hξ, ?_⟩
    dsimp only
    rw [densityTranslateShell_fourier y f hf hfc ξ]
    have hinner : inner ℝ ξ y = 1 / 4 := by
      change inner ℝ ξ (((4 * ‖ξ‖ ^ 2)⁻¹ : ℝ) • ξ) = _
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      change (4 * ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 = 1 / 4
      field_simp [norm_ne_zero_iff.mpr hξ]
    have hphase : (Real.fourierChar (1 / 4) : ℂ) = Complex.I := by
      rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    rw [hinner, Circle.smul_def, hphase]
    intro him
    apply hξF
    ext i
    change (𝓕 (⇑F) ξ) i = 0
    apply Complex.ext
    · simpa only [euclideanRe_apply, PiLp.zero_apply, Complex.zero_re] using congrArg (fun z : E ↦ z i) hre
    · have h := congrArg (fun z : E ↦ z i) him
      simpa only [euclideanRe_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_sub, neg_eq_zero, PiLp.zero_apply, Complex.zero_im] using h
  · refine ⟨0, ξ, hξ, ?_⟩
    dsimp only
    rw [densityTranslateShell_fourier 0 f hf hfc ξ, inner_zero_right, AddChar.map_zero_eq_one, one_smul]
    exact hre

end QuenchedIntermittency.Gaussian
