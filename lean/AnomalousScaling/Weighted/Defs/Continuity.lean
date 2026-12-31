module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Tools for the measurability of the observables

The convention of AZ §5.1 (`sections/05-preliminaries.tex:29`) in lower semicontinuous form: a
function of the field which depends only on its values on `U` and is lower semicontinuous, in the
uniform topology, on fields with symmetric part `ν Id` is measurable. The cell moment `𝒞_V` is
continuous in the `L²` topology of the gradient.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal RealInnerProductSpace

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `W_V` is open, bounded and nonempty. -/
theorem isDomain_window (V : Window d) :
    IsOpen V.carrier ∧ Bornology.IsBounded V.carrier ∧ V.carrier.Nonempty :=
  rotCube_isDomain V.rot.2 V.centre V.scale

/-- A function of the field which depends only on its values on `U`, and is lower semicontinuous on
fields with symmetric part `ν Id`, is measurable along measurable families of such fields. -/
theorem measurable_of_lowerSemicontinuous_skew {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ}
    {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {A : Ω → CoeffField d}
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j)
    (Φ : CoeffField d → ℝ≥0∞) (hlocal : ∀ a b, Set.EqOn a b U → Φ a = Φ b)
    (hΦ : [CompactSpace (closure U)] →
      LowerSemicontinuous fun b : SkewField ν (closure U) ↦ Φ (skewExt b)) :
    Measurable fun ω ↦ Φ (A ω) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hU.isCompact_closure
  borelize C(closure U, Fin d → Fin d → ℝ)
  let r : Ω → SkewField ν (closure U) := fun ω ↦
    ⟨⟨fun x i j ↦ A ω x.1 i j, continuous_pi fun i ↦ continuous_pi fun j ↦
      (hAc ω i j).comp continuous_subtype_val⟩, fun x i j ↦ hAs ω x.1 i j⟩
  have hr : Measurable r := Measurable.subtype_mk
    (ContinuousMap.measurable_iff_eval.2 fun x ↦ Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ hAm x.1 x.2 i j)
  have h : (fun ω ↦ Φ (A ω)) = (fun b ↦ Φ (skewExt b)) ∘ r := by
    funext ω
    refine hlocal _ _ fun x hx ↦ ?_
    ext i j
    simp only [skewExt, dite_eq_left (subset_closure hx : x ∈ closure U), Matrix.of_apply]
    rfl
  rw [h]
  exact hΦ.measurable.comp hr

/-- `𝒞_V(G)` depends continuously on `G ∈ L²(W_V)`. -/
theorem continuous_windowCellMoment {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale)
    (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun F : HilbertVectorL2 V.carrier ↦
      windowCellMoment n e' p V fun y ↦ (F y).toVec := by
  have hU := isDomain_window V
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hfin := finite_cellIndex_window (d := d) (show n ≤ V.scale - 2 by lia)
  simp only [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (continuous_finsetSum _ fun z hz ↦ ?_).div_const _
  have hsub := cell_subset_carrier hn (hfin.mem_toFinset.1 hz)
  set S := rotCube (V.rot : Mat d) (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n
  have hS : MeasurableSet S := (rotCube_isDomain V.rot.2 _ n).1.measurableSet
  have havg : ∀ i, Continuous fun F : HilbertVectorL2 V.carrier ↦
      volumeAverageVec S (fun y ↦ (F y).toVec) i := fun i ↦ by
    have hSfin : (volume.restrict V.carrier) S ≠ ⊤ := measure_ne_top _ _
    have h : (fun F : HilbertVectorL2 V.carrier ↦ volumeAverageVec S (fun y ↦ (F y).toVec) i) =
        fun F ↦ (volume S).toReal⁻¹ *
          ⟪(indicatorConstLp 2 hS hSfin (HilbertVec.ofVec (basisVec i)) :
            HilbertVectorL2 V.carrier), F⟫ := by
      funext F
      refine congrArg ((volume S).toReal⁻¹ * ·) ?_
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ, Measure.restrict_restrict hS,
        Set.inter_eq_left.2 hsub]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (F x).toVec i = ⟪HilbertVec.ofVec (basisVec i), F x⟫
      rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
      simp [vecDot, basisVec_apply]
    rw [h]
    exact continuous_const.mul (continuous_const.inner continuous_id)
  refine (Continuous.abs ?_).rpow_const fun _ ↦ Or.inr hp
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (havg i)

/-- The square of the `L²` norm. -/
theorem integral_sq_scalarL2 {U : Set (Vec d)} (F : ScalarL2 U) :
    ∫ x in U, F x ^ 2 = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change F x ^ 2 = ⟪F x, F x⟫
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

end AnomalousScaling.Weighted
