module

public import Homogenization.Sobolev.W1p.Definitions
public import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The size of a bounded Sobolev vector datum

Its size in (e.pre.decay) is the essential supremum of the sum of the
Euclidean value norm and the operator norm of the weak derivative.
-/

public section

open Homogenization MeasureTheory Filter
open scoped ENNReal

namespace AnomalousScaling.Prelim.ShellDecay

private theorem abs_entry_le_operatorNorm {d : ℕ} (A : Mat d) (i j : Fin d) :
    |A i j| ≤ ‖matToHilbertOperator d A‖ := by
  let e := HilbertVec.ofVec (basisVec j)
  have he : ‖e‖ = 1 := by
    have hh := HilbertVec.norm_sq_ofVec (basisVec j)
    change ‖e‖ ^ 2 = _ at hh
    rw [← vecNormSq, vecNormSq_basisVec] at hh
    nlinarith only [hh, norm_nonneg e]
  have hentry : (matToHilbertOperator d A e) i = A i j := by
    rw [matToHilbertOperator_apply, HilbertVec.applyMat_apply]
    change (matVecMul A (basisVec j)) i = A i j
    simp [matVecMul, basisVec_apply, mul_ite, Finset.sum_ite_eq']
  calc
    |A i j| ≤ ‖matToHilbertOperator d A e‖ := by
      rw [← hentry]
      exact HilbertVec.abs_apply_le_norm _ _
    _ ≤ _ := by
      simpa only [he, mul_one] using (matToHilbertOperator d A).le_opNorm e

private theorem operatorNorm_le_of_entry {d : ℕ} (A : Mat d) {Q : ℝ} (hQ : 0 ≤ Q)
    (hA : ∀ i j, ‖A i j‖ ≤ Q) :
    ‖matToHilbertOperator d A‖ ≤ (d : ℝ) * (d : ℝ) * Q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [matToHilbertOperator_apply, HilbertVec.applyMat_apply]
  refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
  have hw : ‖matVecMul A w.toVec‖ ≤ (d : ℝ) * Q * ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    change ‖∑ j : Fin d, A i j * w.toVec j‖ ≤ _
    calc
      _ ≤ ∑ j : Fin d, ‖A i j * w.toVec j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, Q * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Real.norm_eq_abs (w.toVec j)]
        exact mul_le_mul (hA i j) (HilbertVec.abs_apply_le_norm w j) (abs_nonneg _) hQ
      _ = _ := by simp; ring
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg d)).trans_eq (by ring)

/-- The Sobolev size is finite and dominates the value norm and each component
of the weak derivative almost everywhere. -/
theorem shellForcing_ae_le_size {d : ℕ} {W : Set (Vec d)}
    (G : Fin d → W1pFunction W ∞) :
    let F : Vec d → Vec d := fun x i => (G i).toFun x
    let A : Vec d → Mat d := fun x i j => (G i).grad x j
    let χ := (eLpNormEssSup (fun x =>
      ‖HilbertVec.ofVec (F x)‖ + ‖matToHilbertOperator d (A x)‖) (volume.restrict W)).toReal
    AEStronglyMeasurable F (volume.restrict W) ∧
      ∀ᵐ x ∂volume.restrict W, ‖HilbertVec.ofVec (F x)‖ ≤ χ ∧
        ∀ i j, |(G i).grad x j| ≤ χ := by
  dsimp only
  let μ := volume.restrict W
  let F : Vec d → Vec d := fun x i => (G i).toFun x
  let A : Vec d → Mat d := fun x i j => (G i).grad x j
  let B : Vec d → ℝ := fun x => ‖HilbertVec.ofVec (F x)‖ + ‖matToHilbertOperator d (A x)‖
  let χ := (eLpNormEssSup B μ).toReal
  have hF : AEStronglyMeasurable F μ :=
    (aemeasurable_pi_iff.2 fun i => (G i).memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine ⟨hF, ?_⟩
  have hGbd (i : Fin d) : ∀ᵐ x ∂μ,
      ‖(G i).toFun x‖ ≤ (eLpNormEssSup (G i).toFun μ).toReal := by
    have hf := (G i).memLp.eLpNorm_ne_top
    rw [eLpNorm_exponent_top (G i).memLp.aestronglyMeasurable] at hf
    exact (ae_le_eLpNormEssSup (f := (G i).toFun)).mono fun x hx => by
      simpa only [toReal_enorm] using ENNReal.toReal_mono hf hx
  have hAbd (i j : Fin d) : ∀ᵐ x ∂μ,
      ‖(G i).grad x j‖ ≤ (eLpNormEssSup (fun y => (G i).grad y j) μ).toReal := by
    have hf := ((G i).gradMemLp j).eLpNorm_ne_top
    rw [eLpNorm_exponent_top ((G i).gradMemLp j).aestronglyMeasurable] at hf
    exact (ae_le_eLpNormEssSup (f := fun y => (G i).grad y j)).mono fun x hx => by
      simpa only [toReal_enorm] using ENNReal.toReal_mono hf hx
  let P := ∑ i : Fin d, (eLpNormEssSup (G i).toFun μ).toReal
  let Q := ∑ i : Fin d, ∑ j : Fin d, (eLpNormEssSup (fun y => (G i).grad y j) μ).toReal
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ (d : ℝ) * P + (d : ℝ) * (d : ℝ) * Q := by
    filter_upwards [ae_all_iff.2 hGbd, ae_all_iff.2 (fun i => ae_all_iff.2 (hAbd i))]
      with x hx hxx
    have hFx : ‖F x‖ ≤ P := (pi_norm_le_iff_of_nonneg hP).2 fun i =>
      (hx i).trans (Finset.single_le_sum (f := fun k =>
        (eLpNormEssSup (G k).toFun μ).toReal) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _))
    have hAx (i j : Fin d) : ‖A x i j‖ ≤ Q := (hxx i j).trans
        ((Finset.single_le_sum (f := fun k => (eLpNormEssSup (fun y => (G i).grad y k) μ).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _)).trans
          (Finset.single_le_sum (f := fun l => ∑ k : Fin d,
            (eLpNormEssSup (fun y => (G l).grad y k) μ).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _)))
    have hOp := operatorNorm_le_of_entry (A x) hQ hAx
    rw [Real.norm_of_nonneg (by dsimp only [B]; positivity)]
    exact add_le_add ((HilbertVec.norm_ofVec_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hFx (by positivity))) hOp
  have hfinite := (eLpNormEssSup_lt_top_of_ae_bound hB).ne
  filter_upwards [ae_le_eLpNormEssSup (f := B) (μ := μ)] with x hx
  have hb : B x ≤ χ := by
    simpa only [χ, toReal_enorm, Real.norm_of_nonneg (show 0 ≤ B x by dsimp only [B]; positivity)]
      using ENNReal.toReal_mono hfinite hx
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb, fun i j =>
    (abs_entry_le_operatorNorm (A x) i j).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hb)⟩

end AnomalousScaling.Prelim.ShellDecay
