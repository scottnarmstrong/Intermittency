module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Model.Core.Rotation
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.Weighted
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Weighted.TransferB.Fields

/-! # The error after adding a smooth skew field and changing the comparator

[AZ, Lemma 5.3(b.1) and (a)] on one cube, as used in Steps D5.3 and D5.4 of `sections/13-bshells.tex`,
for every index `s ≤ 1/32`. -/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling

namespace QuenchedIntermittency.ShellGoodErrors

variable {d : ℕ}

private theorem isFiniteMeasure_cube (y : Vec d) (i : ℤ) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cube y i)) := by
  rw [← compare_rotCube_one]
  exact MeasureTheory.isFiniteMeasure_restrict.2
    (rotCube_isDomain (one_mem _) y i).2.1.measure_lt_top.ne

/-- **[AZ, Lemma 5.3(b.1)] in the linear range**, for the field centred on the cube. -/
theorem exists_error_add_centred_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : Vec d) (i : ℤ) (σ : ℝ), 0 < σ → ∀ (a : CoeffField d) (K : Vec d → Mat d),
      IsUniformlyElliptic (cube y i) a → IsUniformlyElliptic (cube y i) (fun x ↦ a x + K x) →
      IsSkewW2Infty (cube y i) K → homogErrorS s 1 y i a σ ≤ 1 →
      (skewSize σ i (cube y i) K).toReal ≤ 1 →
      IsUniformlyElliptic (cube y i) (fun x ↦ a x + (K x - volumeAverageMat (cube y i) K)) ∧
      homogErrorS s 1 y i (fun x ↦ a x + (K x - volumeAverageMat (cube y i) K)) σ ≤
        C * (homogErrorS s 1 y i a σ + (skewSize σ i (cube y i) K).toReal) := by
  obtain ⟨A, hA, h⟩ := LocalStability.exists_homogErrorS_add_smooth_skew_le d hd
  refine ⟨1 + 9 * (A * s⁻¹), by linarith [show 0 ≤ A * s⁻¹ by positivity], ?_⟩
  intro y i σ hσ a K ha haK hK hE hB
  have hE0 := homogErrorS_nonneg hs (1 : Mat d) y i a σ
  have hB0 : 0 ≤ (skewSize σ i (cube y i) K).toReal := ENNReal.toReal_nonneg
  have hm : MeasurableSet (cube y i) := by
    rw [← compare_rotCube_one]
    exact (rotCube_isDomain (one_mem _) y i).1.measurableSet
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cube y i)) :=
    isFiniteMeasure_cube y i
  have hH := Weighted.matTranspose_volumeAverageMat_of_skew hm hK.1
  have hb : IsUniformlyElliptic (cube y i)
      (fun x ↦ a x + (K x - volumeAverageMat (cube y i) K)) := by
    have h1 := haK.add_constant_skew (H := -volumeAverageMat (cube y i) K) (by
      rw [show matTranspose (-volumeAverageMat (cube y i) K) =
        -matTranspose (volumeAverageMat (cube y i) K) from rfl, hH])
    refine cast (congrArg _ (funext fun x ↦ ?_)) h1
    rw [add_assoc, sub_eq_add_neg]
  refine ⟨hb, (h y i s σ hs hs' hσ a K ha hK hb).trans ?_⟩
  set E := homogErrorS s 1 y i a σ
  set B := (skewSize σ i (cube y i) K).toReal
  have h2 : (1 + E + B) ^ 2 ≤ 9 := by nlinarith
  calc A * s⁻¹ * (1 + E + B) ^ 2 * (E + B) ≤ A * s⁻¹ * 9 * (E + B) := by gcongr
    _ ≤ _ := by nlinarith

/-- [AZ, Lemma 5.3(a)] on one cube, in the linear range. -/
private theorem error_add_const_le [NeZero d] {s : ℝ} (hs : 0 < s) {y : Vec d} {i : ℤ} {σ σ' X : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') {b : CoeffField d} {H : Mat d} (hb : IsUniformlyElliptic (cube y i) b)
    (hH : matTranspose H = -H) (hX : X ≤ 1 / 4) (hD : σ⁻¹ * matrixOperatorNorm H ≤ X)
    (hϑ : |σ' / σ - 1| ≤ X) :
    homogErrorS s 1 y i (fun x ↦ b x + H) σ' ≤ 6 * homogErrorS s 1 y i b σ + 5 * X := by
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot := compare_rotCube_one y i
  have hfin := isFiniteMeasure_cube y i
  have hsub : ∀ k, ∀ Q ∈ subcubeFamily (1 : Mat d) y i k, Q ⊆ cube y i := fun k Q hQ ↦ by
    unfold subcubeFamily at hQ
    split_ifs at hQ with hk
    · obtain ⟨z, hz, rfl⟩ := hQ
      exact (perturb_subcube_subset 1 y hk hz).trans hrot.subset
    · exact hQ.elim
  have hbH : IsUniformlyElliptic (rotCube 1 y i) (fun x ↦ b x + H) := by
    rw [hrot]
    exact hb.add_constant_skew hH
  have h := familyError_add_constant_skew hb (FirstOrder.foFamily_isWeighted hs y i) hsub hH hσ hσ'
    hϑ hX
  rw [(FirstOrder.foScaleWeight_hasSum hs i).tsum_eq, Real.sqrt_one, one_mul,
    ← homogErrorS_eq_familyError hI hbH hs hσ',
    ← homogErrorS_eq_familyError hI (by rwa [hrot]) hs hσ] at h
  have hE := homogErrorS_nonneg hs (1 : Mat d) y i b σ
  have hD0 : 0 ≤ σ⁻¹ * matrixOperatorNorm H :=
    mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _)
  have h5 : Real.sqrt 5 ≤ 3 := (Real.sqrt_le_iff).2 (by norm_num)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hE) ?_)
  · exact (mul_le_mul h5 (by linarith : _ ≤ (2 : ℝ)) (by linarith) (by norm_num)).trans_eq
      (by norm_num)
  · have := mul_le_mul h5 hD hD0 (by norm_num)
    linarith

/-- **[AZ, Lemma 5.3(b.1) and (a)] in the linear range**: the error after adding a skew field `K` and
changing the comparator from `σ` to `σ'`. -/
theorem exists_error_add_skew_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : Vec d) (i : ℤ) (σ σ' : ℝ), 0 < σ → 0 < σ' →
      ∀ (a : CoeffField d) (K : Vec d → Mat d),
      IsUniformlyElliptic (cube y i) a → IsUniformlyElliptic (cube y i) (fun x ↦ a x + K x) →
      IsSkewW2Infty (cube y i) K → homogErrorS s 1 y i a σ ≤ 1 → ∀ X : ℝ, X ≤ 1 / 4 →
      (skewSize σ i (cube y i) K).toReal ≤ X →
      σ⁻¹ * matrixOperatorNorm (volumeAverageMat (cube y i) K) ≤ X → |σ' / σ - 1| ≤ X →
      homogErrorS s 1 y i (fun x ↦ a x + K x) σ' ≤ C * (homogErrorS s 1 y i a σ + X) := by
  obtain ⟨A, hA, h⟩ := exists_error_add_centred_le d hd hs hs'
  refine ⟨6 * A + 5, by linarith, ?_⟩
  intro y i σ σ' hσ hσ' a K ha haK hK hE X hX hB hD hϑ
  obtain ⟨hb, h1⟩ := h y i σ hσ a K ha haK hK hE (by linarith)
  have hm : MeasurableSet (cube y i) := by
    rw [← compare_rotCube_one]
    exact (rotCube_isDomain (one_mem _) y i).1.measurableSet
  have h2 := error_add_const_le hs hσ hσ' hb
    (Weighted.matTranspose_volumeAverageMat_of_skew hm hK.1) hX hD hϑ
  simp only [add_assoc, sub_add_cancel] at h2
  have hE0 := homogErrorS_nonneg hs (1 : Mat d) y i a σ
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (by linarith))
  refine h2.trans ?_
  linarith only [h3, hE0]

end QuenchedIntermittency.ShellGoodErrors
