module

public import IntermittentField.Frozen.Defs.shellResponseGrad
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Second.Dirichlet.Proj
import MatrixChaos.Common.Sobolev.Basic.Test
import AnomalousScaling.Exports.HarmonicP3
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The test field `φ = ∇𝔥`

`sections/10-second.tex:142`: the quantity `⟨B e₁, φ⟩` is tested with `φ = ∇𝔥`, `𝔥 ∈ C_c^∞(D)`. Two
facts: `∫_D ∇𝓡F · φ = -∫_D F · φ` (`scgrad_integral_response`), and
`|∫_D f · φ| ≤ C ‖𝟙_D f e‖_{H^{-1/4}}` through the matrix test function `φ eᵀ`
(`scgrad_enorm_pairing_le`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling Matrix MatrixChaos
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The gradient of a smooth function is continuous. -/
theorem scgrad_continuous_grad {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    Continuous fun x l ↦ fderiv ℝ h x (Pi.single l 1) :=
  continuous_pi fun _ ↦ (hh.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The gradient of a compactly supported smooth function is bounded. -/
theorem scgrad_bounded_grad {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) : ∃ B : ℝ, ∀ y j, |fderiv ℝ h y (Pi.single j 1)| ≤ B := by
  obtain ⟨B, hB⟩ := (scgrad_continuous_grad hh).bounded_above_of_compact_support
    (((hc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun (L : Vec d →L[ℝ] ℝ) (l : Fin d) ↦ L (Pi.single l 1))) (by rfl))
  exact ⟨B, fun y j ↦ (norm_le_pi_norm _ j).trans (hB y)⟩

/-- `∫_D ∇𝓡F · ∇h = -∫_D F · ∇h` for `h ∈ C_c^∞(D)`. -/
theorem scgrad_integral_response [NeZero d] {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ cube (0 : Vec d) 0) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    ∫ x in cube (0 : Vec d) 0, shellResponseGrad F x ⬝ᵥ (fun l ↦ fderiv ℝ h x (Pi.single l 1)) =
      -∫ x in cube (0 : Vec d) 0, F x ⬝ᵥ (fun l ↦ fderiv ℝ h x (Pi.single l 1)) :=
  sodir_proj hF (H10Function.ofContDiff (compare_cube_domain (0 : Vec d) 0).1.isOpen hh hc hs)

/-- The matrix test function `φ eᵀ`, `φ = ∇h`, `e = e_i`. -/
private theorem scgrad_exists_test {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) (i : Fin d) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∀ x, testMatrix Φ x *ᵥ Pi.single i 1 =
        fun l ↦ fderiv ℝ h (WithLp.ofLp x) (Pi.single l 1) := by
  have h1 : ∀ l : Fin d, ∃ ψ : TestFunction
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∀ x, ψ x = fderiv ℝ h (WithLp.ofLp x) (Pi.single l 1) := fun l ↦ by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d ↦ fderiv ℝ h y (Pi.single l 1) :=
      (hh.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    have hsc : HasCompactSupport fun y : Vec d ↦ fderiv ℝ h y (Pi.single l 1) :=
      hc.fderiv_apply (𝕜 := ℝ) _
    refine ⟨⟨fun x ↦ fderiv ℝ h (WithLp.ofLp x) (Pi.single l 1),
      hsm.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff,
      hsc.comp_homeomorph
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph,
      fun _ _ ↦ trivial⟩, fun x ↦ rfl⟩
  choose ψ hψ using h1
  refine ⟨fun l j ↦ if j = i then ψ l else 0, fun x ↦ funext fun l ↦ ?_⟩
  rw [mulVec_single_one, col_apply, testMatrix, of_apply, ite_eq_left rfl, hψ]

/-- Testing `𝟙_D f` against `φ eᵀ`: `|∫_D f · φ| ≤ C ‖𝟙_D f e‖_{H^{-1/4}}`, with `C` finite and
independent of `f`. -/
theorem scgrad_enorm_pairing_le {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) (i : Fin d) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Vec d → Vec d,
      ‖∫ y in cube (0 : Vec d) 0, f y ⬝ᵥ (fun l ↦ fderiv ℝ h y (Pi.single l 1))‖ₑ ≤
        C * sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ
            (testMatrix Φ x *ᵥ Pi.single i 1)) := by
  obtain ⟨Φ, hΦ⟩ := scgrad_exists_test hh hc i
  refine ⟨sobolevNormSq (1 / 4) Φ ^ (1 / 2 : ℝ),
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (sobolevNormSq_lt_top _ Φ).ne).ne, fun f ↦ ?_⟩
  set L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ :=
    fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ Pi.single i 1) with hL
  have hhom : ∀ (c : ℝ) Ψ, L (c • Ψ) = c * L Ψ := fun c Ψ ↦ by
    have hm : ∀ x : EuclideanSpace ℝ (Fin d), testMatrix (c • Ψ) x = c • testMatrix Ψ x :=
      fun x ↦ rfl
    simp only [hL, hm, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact integral_const_mul _ _
  have hval : L Φ = ∫ y in cube (0 : Vec d) 0,
      f y ⬝ᵥ (fun l ↦ fderiv ℝ h y (Pi.single l 1)) := by
    have h1 : ∀ x : EuclideanSpace ℝ (Fin d),
        (cube (0 : Vec d) 0).indicator f (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ Pi.single i 1) =
          (cube (0 : Vec d) 0).indicator
            (fun y ↦ f y ⬝ᵥ (fun l ↦ fderiv ℝ h y (Pi.single l 1))) (WithLp.ofLp x) := fun x ↦ by
      rw [hΦ]
      by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [hx]
    simp only [hL, h1]
    rw [(PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding,
      integral_indicator (compare_cube_domain (0 : Vec d) 0).1.isOpen.measurableSet]
  rw [← hval]
  exact enorm_le_sobolevNegNorm hhom Φ

end IntermittentField
