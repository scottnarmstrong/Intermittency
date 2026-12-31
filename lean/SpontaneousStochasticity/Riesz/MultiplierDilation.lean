module

public import SpontaneousStochasticity.TranslationSpectral.Rescaling
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
import SpontaneousStochasticity.Riesz.SpectralCommutation

/-! # Dilation of the shell translation calculus

Rescaling the action pushes its scalar spectral measures forward. A
degree-zero symbol therefore acts by the same operator after rescaling.
The shell dilation intertwines the rescaled and original actions.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory TranslationSpectral
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

section Rescaling

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symbol fixed by multiplication of the frequency by `R` gives the same
operator for the original action and for the action at displacement `R • x`. -/
theorem unitaryBoundedMultiplier_rescaled_eq (U : E → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f) (R : ℝ)
    (a : E → ℂ) (ha : Measurable a) {M : ℝ} (hb : ∀ ξ, ‖a ξ‖ ≤ M)
    (hscale : ∀ ξ, a (R • ξ) = a ξ) :
    unitaryBoundedMultiplier (rescaledUnitaryAction U R) (rescaledUnitaryAction_zero U hzero R)
      (rescaledUnitaryAction_add U hadd R) (continuous_rescaledUnitaryAction U hcont R) a ha hb =
      unitaryBoundedMultiplier U hzero hadd hcont a ha hb := by
  apply ContinuousLinearMap.coe_inj.mp
  apply (ext_inner_map _ _).mp
  intro f
  have hm (μ : Measure E) [IsFiniteMeasure μ] : MemLp a 2 μ :=
    MemLp.of_bound ha.aestronglyMeasurable M (ae_of_all _ hb)
  let A := unitaryBoundedMultiplier (rescaledUnitaryAction U R)
    (rescaledUnitaryAction_zero U hzero R) (rescaledUnitaryAction_add U hadd R)
    (continuous_rescaledUnitaryAction U hcont R) a ha hb
  let B := unitaryBoundedMultiplier U hzero hadd hcont a ha hb
  change ⟪A f, f⟫ = ⟪B f, f⟫
  suffices he : ⟪f, A f⟫ = ⟪f, B f⟫ by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
  dsimp only [A, B]
  rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f (hm _),
    unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f (hm _),
    inner_unitarySpectralApply, inner_unitarySpectralApply,
    unitaryCoefficientMeasure_rescaled U hzero hadd hcont R f]
  have hmap : Measurable (fun ξ : E => R • ξ) := (continuous_id.const_smul R).measurable
  rw [integral_map hmap.aemeasurable ha.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ hscale)

end Rescaling

section Shell

open Algsuperdiff.Frozen.Assumptions Homogenization

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Pullback by the measure-preserving dilation of the shell sample. -/
noncomputable def shellDilationPullback (hP : ShellLaw d gamma cstar P) (k : ℤ) :
    Lp ℂ 2 P.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 P.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (Shell.dilate gamma k) (Shell.measurePreserving_dilate hP k)

/-- The shell dilation pullback is composition with the dilation on representatives. -/
theorem ae_shellDilationPullback (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (f : Lp ℂ 2 P.toMeasure) :
    (shellDilationPullback hP k f : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      f ∘ Shell.dilate gamma k := by
  unfold shellDilationPullback
  exact Lp.coeFn_compMeasurePreserving f (Shell.measurePreserving_dilate hP k)

/-- Translation at displacement `3 ^ k • x` after pullback corresponds to
translation at displacement `x` before pullback. -/
theorem shellDilationPullback_translation (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (x : Homogenization.Vec d) (f : Lp ℂ 2 P.toMeasure) :
    shellDilationPullback hP k (shellTranslation hP x f) =
      shellTranslation hP ((3 : ℝ) ^ k • x) (shellDilationPullback hP k f) := by
  apply Lp.ext
  filter_upwards [ae_shellDilationPullback hP k (shellTranslation hP x f),
    ae_shellTranslation hP ((3 : ℝ) ^ k • x) (shellDilationPullback hP k f),
    (Shell.measurePreserving_dilate hP k).quasiMeasurePreserving.ae_eq_comp
      (ae_shellTranslation hP x f),
    (Shell.measurePreserving_translate hP ((3 : ℝ) ^ k • x)).quasiMeasurePreserving.ae_eq_comp
      (ae_shellDilationPullback hP k f)] with j h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  simp only [Function.comp_apply] at h₃ h₄ ⊢
  rw [h₃, h₄, Shell.dilate_translate]

/-- The shell dilation pullback commutes with every bounded multiplier fixed
by the corresponding dilation of the frequency. -/
theorem shellDilationPullback_boundedMultiplier (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (ha : Measurable a) {M : ℝ}
    (hb : ∀ ξ, ‖a ξ‖ ≤ M) (hscale : ∀ ξ, a ((3 : ℝ) ^ k • ξ) = a ξ)
    (f : Lp ℂ 2 P.toMeasure) :
    shellDilationPullback hP k (unitaryBoundedMultiplier (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) a ha hb f) =
    unitaryBoundedMultiplier (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) a ha hb (shellDilationPullback hP k f) := by
  let U := shellEuclideanTranslation hP
  let R : ℝ := (3 : ℝ) ^ k
  have hT (x : EuclideanSpace ℝ (Fin d)) (g : Lp ℂ 2 P.toMeasure) :
      shellDilationPullback hP k (U x g) =
        rescaledUnitaryAction U R x (shellDilationPullback hP k g) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
    change shellDilationPullback hP k (shellTranslation hP (e x) g) =
      shellTranslation hP (e (R • x)) (shellDilationPullback hP k g)
    rw [map_smul]
    exact shellDilationPullback_translation hP k (e x) g
  have h := intertwines_unitaryBoundedMultiplier (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (rescaledUnitaryAction_zero U (shellEuclideanTranslation_zero hP) R)
    (rescaledUnitaryAction_add U (shellEuclideanTranslation_add hP) R)
    (continuous_rescaledUnitaryAction U (continuous_shellEuclideanTranslation hP) R)
    (shellDilationPullback hP k).toContinuousLinearMap hT a ha hb f
  rw [unitaryBoundedMultiplier_rescaled_eq U (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) R a ha hb hscale] at h
  exact h

end Shell

end SpontaneousStochasticity.Riesz
