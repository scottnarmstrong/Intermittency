module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Exponents.Dimension.Sphere
public import IntermittentField.Exponents.Projections.Face
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.Floor.Range.Cell
import LagrangianIntermittency.Peclet.Lower.Sphere

/-!
# Directional averaging for Theorem 3.13(b)

The projected moments in *The intermittent field*'s lower increment inequality control the full
face-gradient moment after either spherical or coordinate averaging (`sections/06-zero.tex:40`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open IntermittentField IntermittentField.Dimension

namespace QuenchedIntermittency.Inc

variable {d : ℕ}

private theorem continuous_projectedMoment (w : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun v : USphere d ↦ |vecDot (WithLp.ofLp v.1) w| ^ p := by
  have hv : Continuous (fun v : USphere d ↦ WithLp.ofLp v.1) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  apply Continuous.rpow_const (h := fun _ ↦ Or.inr hp)
  unfold vecDot
  fun_prop

/-- Spherical averaging of the signed projections, raised to the order (p) after taking
absolute values, recovers a fixed positive multiple of the full cell moment. -/
theorem qiinc_sphere_projectedCellAvg (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Set (Fin d → ℤ)} (_ : S.Finite) (w : S → Vec d),
        Integrable (fun v : USphere d ↦ cellAvg S fun y ↦ |vecDot (WithLp.ofLp v.1) (w y)| ^ p)
          (sphereProb d) ∧
        (∫ v : USphere d, cellAvg S (fun y ↦ |vecDot (WithLp.ofLp v.1) (w y)| ^ p) ∂sphereProb d) =
          c * cellAvg S (fun y ↦ vecNorm (w y) ^ p) := by
  obtain ⟨c, hc, h⟩ := LagrangianIntermittency.Peclet.lipec_sphere_moment d hd p hp
  refine ⟨c, hc, fun {S} hS w ↦ ?_⟩
  let _ := hS.fintype
  let t : ℝ := (Nat.card S : ℝ)⁻¹
  have hi (y : S) :
      Integrable (fun v : USphere d ↦ |vecDot (WithLp.ofLp v.1) (w y)| ^ p) (sphereProb d) :=
    let _ := isProbabilityMeasure_sphereProb hd
    (continuous_projectedMoment (w y) (zero_le_two.trans hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (f : S → ℝ) : cellAvg S f = t * ∑ y, f y := by
    rw [cellAvg, finsum_eq_sum_of_fintype, div_eq_inv_mul]
  simp_rw [he]
  refine ⟨(integrable_finsetSum _ fun y _ ↦ hi y).const_mul t, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun y _ ↦ hi y]
  simp_rw [vecDot_comm (WithLp.ofLp _) (w _), h, ← Finset.mul_sum]
  ring

/-- Averaging over the coordinate directions controls the full cell moment. The absolute value
of each scalar projection makes the choice of sign of the coordinate axis immaterial here. -/
theorem qiinc_axes_projectedCellAvg {p : ℝ} (hp : 2 ≤ p) {S : Set (Fin d → ℤ)}
    (hS : S.Finite) (w : S → Vec d) :
    cellAvg S (fun y ↦ vecNorm (w y) ^ p) ≤ (d : ℝ) ^ (p / 2 - 1) *
      ∑ a : Fin d, cellAvg S (fun y ↦ |vecDot (Pi.single a 1) (w y)| ^ p) := by
  calc
    _ ≤ cellAvg S (fun y ↦ (d : ℝ) ^ (p / 2 - 1) *
        ∑ a : Fin d, |vecDot (Pi.single a 1) (w y)| ^ p) :=
      gndesc_cellAvg_mono hS fun y ↦ LagrangianIntermittency.lirange_vecNorm_rpow_le (w y) hp
    _ = _ := by
      rw [gndesc_cellAvg_const_mul hS, gndesc_cellAvg_sum hS]

/-- The spatial increment moment of a continuous function is integrable over unit directions
for positive orders. -/
theorem qiinc_integrable_directionalIncrement (hd : 0 < d) {p : ℝ} (hp : 0 ≤ p)
    {u : Vec d → ℝ} (hu : Continuous u) (r : ℝ) :
    Integrable (fun v : USphere d ↦ volumeAverage (cube 0 (-2)) fun x ↦
      |u (x + r • WithLp.ofLp v.1) - u x| ^ p) (sphereProb d) := by
  let A := cube (0 : Vec d) (-2)
  let f (v : USphere d) (x : Vec d) := |u (x + r • WithLp.ofLp v.1) - u x| ^ p
  have hA := cube_isDomain (0 : Vec d) (-2)
  have hv : Continuous (fun v : USphere d ↦ WithLp.ofLp v.1) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hf : Continuous (Function.uncurry f) := by
    change Continuous fun z : USphere d × Vec d ↦ |u (z.2 + r • WithLp.ofLp z.1.1) - u z.2| ^ p
    exact (((hu.comp (continuous_snd.add ((continuous_const (y := r)).smul (hv.comp continuous_fst)))).sub
      (hu.comp continuous_snd)).abs).rpow_const fun _ ↦ Or.inr hp
  have hi := continuous_parametric_integral_of_continuous (μ := volume.restrict A) hf
    hA.2.1.isCompact_closure
  rw [Measure.restrict_restrict isClosed_closure.measurableSet, Set.inter_eq_right.mpr
    (show A ⊆ closure A from subset_closure)] at hi
  let _ := isProbabilityMeasure_sphereProb hd
  exact (continuous_const.mul hi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end QuenchedIntermittency.Inc
