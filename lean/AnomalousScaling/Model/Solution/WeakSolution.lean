module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Homogenization.Ambient.CoefficientField
import AnomalousScaling.Model.Solution.Poincare
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Well-definedness of the Dirichlet problem

AZ Definition 3.2(a), `sections/03-renormalization.tex:45`. Lax–Milgram on the zero-trace space
gives the correction to the affine datum.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace

namespace AnomalousScaling.Model

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private theorem exists_coefficientAction {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) :
    ∃ T : HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U, ∀ F : HilbertVectorL2 U,
      T F =ᵐ[volumeMeasureOn U] fun x ↦ HilbertVec.applyMat (a x) (F x) := by
  classical
  let Cij (i j : Fin d) : ℝ := lpNorm (fun x ↦ a x i j) ⊤ (volume.restrict U)
  let C : ℝ := ∑ i, ∑ j, Cij i j
  have hc : ∀ i j, 0 ≤ Cij i j := fun _ _ ↦ lpNorm_nonneg
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hc i j
  have hentry : ∀ᵐ x ∂volumeMeasureOn U, ∀ i j, ‖a x i j‖ ≤ Cij i j :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_le_lpNorm_exponent_top (ha i j)
  let aEntries : Vec d → Fin d → Fin d → ℝ := fun x i j ↦ a x i j
  have hbound : ∀ᵐ x ∂volumeMeasureOn U, ‖aEntries x‖ ≤ C := by
    filter_upwards [hentry] with x hx
    refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦
      (pi_norm_le_iff_of_nonneg hC).2 fun j ↦ (hx i j).trans ?_
    exact (Finset.single_le_sum (fun k _ ↦ hc i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hc k l)
        (Finset.mem_univ i))
  have hm : AEMeasurable aEntries (volumeMeasureOn U) :=
    aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ (ha i j).aemeasurable
  let b : Vec d → Fin d → Fin d → ℝ := hm.mk aEntries
  let A : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    ⟨matToHilbertOperatorLinear d, (matToHilbertOperatorLinear d).continuous_of_finiteDimensional⟩
  -- The measurable representative can exceed the essential bound on a null set.
  let S : Set (Vec d) := {x | ‖b x‖ ≤ C}
  let trunc : Vec d → Fin d → Fin d → ℝ := S.piecewise b 0
  let M : PointwiseHilbertVecOperatorField U :=
    { field := fun x ↦ matToHilbertOperator d (trunc x)
      measurable_field := measurable_matToHilbertOperator (A := trunc)
        (hm.measurable_mk.piecewise (measurableSet_le hm.measurable_mk.norm measurable_const)
          measurable_const)
      opNormBound := ‖A‖ * C
      opNormBound_nonneg := mul_nonneg (norm_nonneg A) hC
      le_opNormBound := by
        intro x
        change ‖A (trunc x)‖ ≤ ‖A‖ * C
        refine (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        dsimp only [trunc]
        by_cases hx : x ∈ S
        · rw [Set.piecewise_eq_of_mem S b 0 hx]
          exact hx
        · rw [Set.piecewise_eq_of_notMem S b 0 hx, Pi.zero_apply, norm_zero]
          exact hC }
  refine ⟨M.toContinuousLinearMap, fun F ↦ ?_⟩
  filter_upwards [M.coeFn_toContinuousLinearMap F, hbound, hm.ae_eq_mk] with x hx hb he
  change aEntries x = b x at he
  have hs : x ∈ S := show ‖b x‖ ≤ C from he ▸ hb
  change (M.toContinuousLinearMap F) x = matToHilbertOperator d (trunc x) (F x) at hx
  rw [hx, show trunc x = b x from Set.piecewise_eq_of_mem S b 0 hs, ← he]
  change matToHilbertOperator d (a x) (F x) = HilbertVec.applyMat (a x) (F x)
  rw [matToHilbertOperator_apply]

private theorem coefficientAction_lower_bound {a : CoeffField d} {lam : ℝ}
    (hell : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    {T : HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U}
    (hT : ∀ F : HilbertVectorL2 U,
      T F =ᵐ[volumeMeasureOn U] fun x ↦ HilbertVec.applyMat (a x) (F x))
    (F : HilbertVectorL2 U) :
    lam * ‖F‖ ^ 2 ≤ ⟪T F, F⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner F F).const_mul lam) (L2.integrable_inner _ _)
  filter_upwards [hT F, hell] with x hx hEll
  rw [hx, HilbertVec.applyMat_apply, HilbertVec.inner_def, HilbertVec.inner_def,
    HilbertVec.toVec_ofVec, vecDot_comm (matVecMul (a x) _)]
  exact hEll (F x).toVec

/-- The zero-trace correction for the affine Dirichlet problem in AZ Definition 3.2(a). -/
theorem existsUnique_weakSolution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) ∧
      ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    (ξ : Vec d) (g : VectorL2 U) :
    ∃! w : ZeroTraceSobolev U, ∀ v : ZeroTraceSobolev U,
      ∫ x in U, vecDot
          (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) =
        -∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) := by
  obtain ⟨T, hT⟩ := exists_coefficientAction ha.1
  obtain ⟨lam, hlam, hell⟩ := ha.2
  obtain ⟨C, hC, hp⟩ := exists_poincare_zeroTraceSobolev hU.1 hU.2.1
  let D := ZeroTraceSobolev.gradient (U := U)
  let B : ZeroTraceSobolev U →L[ℝ] ZeroTraceSobolev U →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (isBoundedBilinearMap_inner (𝕜 := ℝ)).toContinuousLinearMap
      (T.comp D) D
  have hB (w v : ZeroTraceSobolev U) : B w v = ⟪T (D w), D v⟫ := by
    simp only [B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      IsBoundedBilinearMap.toContinuousLinearMap_apply]
  have hcoercive : IsCoercive B := by
    refine ⟨lam / (C ^ 2 + 1), by positivity, fun w ↦ ?_⟩
    have hsq : ‖w‖ ^ 2 ≤ (C ^ 2 + 1) * ‖D w‖ ^ 2 := by
      have hv := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hp w)
      rw [ZeroTraceSobolev.norm_sq_eq]
      change ‖ZeroTraceSobolev.toL2 w‖ ^ 2 + ‖D w‖ ^ 2 ≤ _
      rw [mul_pow] at hv
      linarith only [hv]
    calc
      lam / (C ^ 2 + 1) * ‖w‖ * ‖w‖ =
          lam * (‖w‖ ^ 2 / (C ^ 2 + 1)) := by ring
      _ ≤ lam * ‖D w‖ ^ 2 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hsq)) hlam.le
      _ ≤ B w w := by rw [hB]; exact coefficientAction_lower_bound hell hT _
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ]; exact hU.2.1.measure_lt_top⟩
  let X : HilbertVectorL2 U := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ)
  let G := vectorL2ToHilbertVectorL2 g
  let f : ZeroTraceSobolev U →L[ℝ] ℝ := -((innerSL ℝ (G + T X)).comp D)
  have hweak (w v : ZeroTraceSobolev U) :
      (∫ x in U, vecDot (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (D w) x))
          (hilbertVectorL2ToVectorL2 (D v) x)) =
        -∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (D v) x) ↔ B w v = f v := by
    have hleft : (∫ x in U, vecDot (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (D w) x))
          (hilbertVectorL2ToVectorL2 (D v) x)) = ⟪T (X + D w), D v⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT (X + D w), Lp.coeFn_add X (D w),
        Lp.coeFn_const (p := 2) (μ := volumeMeasureOn U) (HilbertVec.ofVec ξ),
        coeFn_hilbertVectorL2ToVectorL2 (D w), coeFn_hilbertVectorL2ToVectorL2 (D v)]
        with x htx hadd hξ hw hv
      change (X + D w) x = X x + (D w) x at hadd
      rw [htx, hadd, show X x = HilbertVec.ofVec ξ from hξ, hw, hv, HilbertVec.applyMat_apply, HilbertVec.inner_def,
        HilbertVec.toVec_ofVec]
      rfl
    have hright : (∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (D v) x)) =
        ⟪G, D v⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_vectorL2ToHilbertVectorL2 g, coeFn_hilbertVectorL2ToVectorL2 (D v)]
        with x hg hv
      rw [show G x = HilbertVec.ofVec (g x) from hg, hv, HilbertVec.inner_def,
        HilbertVec.toVec_ofVec]
    rw [hleft, hright, map_add, inner_add_left, hB]
    simp only [f, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, inner_add_left]
    constructor <;> intro h <;> linarith only [h]
  let e := hcoercive.continuousLinearEquivOfBilin
  let r := (InnerProductSpace.toDual ℝ (ZeroTraceSobolev U)).symm f
  have hr (v : ZeroTraceSobolev U) : ⟪r, v⟫ = f v :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨e.symm r, fun v ↦ (hweak _ v).2 ?_, fun w hw ↦ e.injective ?_⟩
  · rw [← hcoercive.continuousLinearEquivOfBilin_apply, show e (e.symm r) = r from
      e.apply_symm_apply r, hr]
  · rw [e.apply_symm_apply]
    exact (hcoercive.unique_continuousLinearEquivOfBilin fun v ↦
      (hr v).trans ((hweak w v).1 (hw v)).symm).symm

end
end AnomalousScaling.Model
