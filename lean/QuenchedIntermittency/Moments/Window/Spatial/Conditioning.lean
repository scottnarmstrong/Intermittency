module

public import QuenchedIntermittency.Moments.Window.Spatial.Geometry
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Maximal.Sigma
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Conditioning outside the replacement cubes

The exterior σ-algebra lies inside the root's exterior σ-algebra and is
independent of its local σ-algebra. The annular cube closures lie in the
exterior even when two windows are replaced.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField

namespace QuenchedIntermittency.Moments

/-- Root σ-algebra relations for any measurable region outside the replacement cube.
Taking the region to be the complement of the first replacement cube gives the
larger conditioning σ-algebra in the two-window tower step. -/
theorem qiwinB6_conditioning {d : ℕ} [NeZero d] (M : ABKModel d) (hM : PointRangeDependence M)
    {jd : ℕ} (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2)
    (w : Window d) (hw : w.rot = 1) (z : Vec d) (hz : ‖w.centre - z‖ ≤ (3 : ℝ) ^ w.scale / 2)
    {E : Set (Vec d)} (hE : MeasurableSet E) (hfar : E ⊆ (cube z (w.scale + jd))ᶜ) :
    let g := sigmaGT M w.scale ⊔ sigmaLE M w.scale E
    g ≤ outsideSigma M w ∧
      @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) := by
  obtain ⟨-, hnear, hdist⟩ := qiwinB6_window_geometry hjd w hw z hz
  have hρ : rho2 d < rhoC d + 3 := by unfold rhoC; linarith
  have hE' := hfar.trans (Set.compl_subset_compl.2 ((w.closure_nbhd_subset hρ).trans hnear))
  have hind := exmax_indep_sigma M hM w.scale (wtIsOpen_nbhd _ _).measurableSet hE
    (fun y hy x hx ↦ hdist y hy x (hfar hx))
  exact ⟨sup_le_sup le_rfl (wtSigmaLE_mono M le_rfl hE'),
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind)⟩

/-- Every closed covering cube is seen by the exterior restriction in Step 4. -/
theorem qiwinB6_annulus_exterior {d : ℕ} {ι : Type*} (i : ℤ) (x : ι → Vec d)
    (hdisj : Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (i + 2)))
    (a : ι) {k : Fin d → ℤ} (hk : k ∈ exreplIdx d) :
    closure (cube (exreplCentre (x a) i k) (i - 2)) ⊆ (⋃ b, cube (x b) i)ᶜ := by
  intro y hy
  have ha := qiwinB6_closure_annulus _ _ hk hy
  refine (Set.mem_compl_iff _ _).2 fun hy' ↦ ?_
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hy'
  rcases eq_or_ne a b with rfl | hab
  · have hh := mem_cube_iff_norm_sub_lt.1 hb
    have hs := zpow_pos (by norm_num : (0 : ℝ) < 3) i
    linarith only [ha.1, hh, hs]
  · exact Set.disjoint_left.1 (hdisj hab) (exreplAnnulus_subset _ _ ha)
      (compare_cube_mono _ (show i ≤ i + 2 by omega) hb)

end QuenchedIntermittency.Moments
