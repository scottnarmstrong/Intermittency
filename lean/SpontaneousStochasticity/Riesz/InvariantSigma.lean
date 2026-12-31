module

public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import SpontaneousStochasticity.Riesz.SpectralCommutation

/-! # Invariant sub-σ-algebras of the shell translations

Conditional expectation onto a translation-invariant sub-σ-algebra commutes
with translations and hence with their joint spectral projections.
-/

public section

namespace SpontaneousStochasticity.Riesz

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory TranslationSpectral
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}

private theorem shellTranslation_mem_lpMeas (hP : ShellLaw d gamma cstar P)
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    (y : Vec d) {f : Lp ℂ 2 P.toMeasure} (hf : f ∈ lpMeas ℂ ℂ m.1 2 P.toMeasure) :
    shellTranslation hP y f ∈ lpMeas ℂ ℂ m.1 2 P.toMeasure := by
  obtain ⟨g, hg, hfg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g ∘ ShellField.translateSequence y,
    hg.comp_measurable (hshift y), ?_⟩
  exact (ae_shellTranslation hP y f).trans
    ((Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp hfg)

/-- The L² conditional expectation reduces the unitary translation action. -/
theorem shell_condExpL2_translation (hP : ShellLaw d gamma cstar P)
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    (y : Vec d) (f : Lp ℂ 2 P.toMeasure) :
    (condExpL2 ℂ ℂ m.2 (shellTranslation hP y f) : Lp ℂ 2 P.toMeasure) =
      shellTranslation hP y (condExpL2 ℂ ℂ m.2 f : Lp ℂ 2 P.toMeasure) := by
  let V := lpMeas ℂ ℂ m.1 2 P.toMeasure
  let : Fact (m.1 ≤ MeasurableSpace.pi) := ⟨m.2⟩
  let U := shellTranslation hP y
  have hmap : V.map U.toLinearEquiv.toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact shellTranslation_mem_lpMeas hP hshift y hg
    · intro g hg
      exact ⟨shellTranslation hP (-y) g, shellTranslation_mem_lpMeas hP hshift (-y) hg, by
        change shellTranslation hP y (shellTranslation hP (-y) g) = g
        rw [← shellTranslation_add, add_neg_cancel, shellTranslation_zero]⟩
  change V.starProjection (U f) = U (V.starProjection f)
  simpa only [hmap, LinearIsometryEquiv.symm_apply_apply] using
    Submodule.starProjection_map_apply U V (U f)

/-- Every spectral projection commutes with conditional expectation onto an
invariant sub-σ-algebra. -/
theorem shell_condExpL2_spectralProjection (hP : ShellLaw d gamma cstar P)
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s) (f : Lp ℂ 2 P.toMeasure) :
    (condExpL2 ℂ ℂ m.2 (shellSpectralProjection hP s hs f) : Lp ℂ 2 P.toMeasure) =
      shellSpectralProjection hP s hs (condExpL2 ℂ ℂ m.2 f : Lp ℂ 2 P.toMeasure) := by
  let T := (lpMeas ℂ ℂ m.1 2 P.toMeasure).subtypeL.comp (condExpL2 ℂ ℂ m.2)
  exact intertwines_unitarySpectralProjection (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) T (fun x g =>
      shell_condExpL2_translation hP hshift
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) x) g) s hs f

/-- Bounded spectral multipliers preserve the L² space of an invariant
sub-σ-algebra. -/
theorem shell_boundedMultiplier_mem_lpMeas (hP : ShellLaw d gamma cstar P)
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (ha : Measurable a) {M : ℝ}
    (hb : ∀ ξ, ‖a ξ‖ ≤ M) {f : Lp ℂ 2 P.toMeasure} (hf : f ∈ lpMeas ℂ ℂ m.1 2 P.toMeasure) :
    unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) a ha hb f ∈
        lpMeas ℂ ℂ m.1 2 P.toMeasure := by
  let V := lpMeas ℂ ℂ m.1 2 P.toMeasure
  let : Fact (m.1 ≤ MeasurableSpace.pi) := ⟨m.2⟩
  have h := intertwines_unitaryBoundedMultiplier (shellEuclideanTranslation_zero hP)
    (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) V.starProjection
    (fun x g => shell_condExpL2_translation hP hshift
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) x) g) a ha hb f
  rw [Submodule.starProjection_eq_self_iff.mpr hf] at h
  exact Submodule.starProjection_eq_self_iff.mp h

end SpontaneousStochasticity.Riesz
