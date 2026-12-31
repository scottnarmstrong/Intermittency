module

public import SpontaneousStochasticity.CoarseObservables.EllipticityContinuity
public import SpontaneousStochasticity.CoarseObservables.DefectContinuity
public import Homogenization.Geometry.Translation

/-! # Multiscale observables in the coordinates of a translated lattice -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat Vec TriadicCube matTranspose openCubeSet translateSet
  volumeMeasureOn measurePreserving_addRight_restrict_translateSet)
open Homogenization.Book.Ch02
open MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- An L-infinity ball of skew fields on an arbitrary translation of the
parent triadic cube. -/
abbrev TranslatedCutoffSkewBall (Q : TriadicCube d) (v : Vec d) (K : ℝ) :=
  {k : Lp (Mat d) ∞ (volumeMeasureOn (translateSet v (openCubeSet Q))) //
    ‖k‖ ≤ K ∧ ∀ᵐ x ∂volumeMeasureOn (translateSet v (openCubeSet Q)), matTranspose (k x) = -k x}

/-- Pull the field back by x ↦ x + v, keeping the same L-infinity bound. -/
noncomputable def cutoffTranslatePullback (Q : TriadicCube d) (v : Vec d) (K : ℝ)
    (k : TranslatedCutoffSkewBall Q v K) : CutoffSkewBall Q K := by
  let h := measurePreserving_addRight_restrict_translateSet v (openCubeSet Q)
  refine ⟨Lp.compMeasurePreserving _ h k.1, ?_, ?_⟩
  · rw [Lp.norm_compMeasurePreserving]
    exact k.2.1
  · filter_upwards [Lp.coeFn_compMeasurePreserving k.1 h,
      h.quasiMeasurePreserving.ae k.2.2] with x hx hskew
    rw [hx]
    exact hskew

theorem continuous_cutoffTranslatePullback (Q : TriadicCube d) (v : Vec d) (K : ℝ) :
    Continuous (cutoffTranslatePullback Q v K) := by
  let h := measurePreserving_addRight_restrict_translateSet v (openCubeSet Q)
  exact ((Lp.isometry_compMeasurePreserving (E := Mat d) (p := ∞) h).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- On a translated cube the lattice is translated with the cube.
The pulled-back coefficients therefore give both ellipticity quantities and
the defect in the same coordinates. -/
theorem continuous_translatedCutoff_multiscale [NeZero d] (Q : TriadicCube d) (v : Vec d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) {s : ℝ} (hs : 0 < s) (a₀ : Mat d)
    (p q : MultiscaleExponent) (hp : p.IsAdmissible) (hq : q.IsAdmissible) :
    let a := fun k => cutoffLinfTriadicFamily Q nu K (cutoffTranslatePullback Q v K k)
    Continuous (fun k => LambdaSq Q s q (a k)) ∧
      Continuous (fun k => lambdaSq Q s q (a k)) ∧
      Continuous (fun k => HomogenizationErrorOnCube Q s p q (a k) a₀) := by
  have h := continuous_cutoffTranslatePullback Q v K
  have he := continuous_cutoffLinf_ellipticity Q nu K hs q hq
  exact ⟨he.1.comp h, he.2.comp h, (continuous_cutoffLinf_defect Q nu K hs a₀ p q hp hq).comp h⟩

end SpontaneousStochasticity.CoarseObservables
