module

public import SpontaneousStochasticity.Cellprob.RecenteredDefect
public import SpontaneousStochasticity.Cellprob.MatrixDepth
import SpontaneousStochasticity.Cellprob.PerturbedCost
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.CoarseObservables.Annealed

/-! # Restoring the skew gauge in the two signed cell matrix factors -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Observable
open scoped ENNReal Matrix.Norms.Elementwise

/-- The factor divided by the squared shear bound of the sample gauge. -/
@[expose] noncomputable def cellMatrixNormalizedFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) : ℝ≥0∞ :=
  cellMatrixFactor hg j Q nu / ENNReal.ofReal ((1 + matrixNorm (cellGauge hg j Q)) ^ 2)

/-- The normalized factor is measurable at every fixed positive viscosity. -/
theorem measurable_cellMatrixNormalizedFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (nu : {v : ℝ // 0 < v}) :
    Measurable (fun j : OmegaReg d gamma => cellMatrixNormalizedFactor hg j Q nu) := by
  let f : Mat d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have h : Measurable (fun j : OmegaReg d gamma => matrixNorm (cellGauge hg j Q)) :=
    f.continuous.norm.measurable.comp (measurable_cellGauge hg Q)
  exact (measurable_cellMatrixFactor hg Q nu).div
    (((measurable_const.add h).pow_const (2 : ℕ)).ennreal_ofReal)

private theorem cellGauge_negate {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (j : OmegaReg d gamma) :
    cellGauge hg (Gauge.negateOmegaReg j) Q = -cellGauge hg j Q := by
  unfold cellGauge
  simp_rw [Gauge.anchoredStream_negate_omegaReg, Gauge.cutoff_negate_omegaReg]
  rw [show (fun x => -anchoredStream hg j x -
      -(Algsuperdiff.Section3.Cutoff.cutoff Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j)).toFun x) =
      (fun x => -(anchoredStream hg j x -
      (Algsuperdiff.Section3.Cutoff.cutoff Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j)).toFun x)) from
    funext (fun _ => by abel)]
  ext i l
  let f (x : Vec d) := anchoredStream hg j x -
    Algsuperdiff.Section3.Cutoff.cutoff Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j) x
  change Book.Ch02.average (cubeDomain Q) (fun x => -(f x i l)) =
    -Book.Ch02.average (cubeDomain Q) (fun x => f x i l)
  rw [Book.Ch02.average, Book.Ch02.average, integral_neg, mul_neg]

private theorem matrixNorm_cellGauge_negate {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (j : OmegaReg d gamma) :
    matrixNorm (cellGauge hg (Gauge.negateOmegaReg j) Q) = matrixNorm (cellGauge hg j Q) := by
  rw [cellGauge_negate hg Q j]
  let e := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  change ‖e (-cellGauge hg j Q)‖ = ‖e (cellGauge hg j Q)‖
  rw [map_neg, norm_neg]

private theorem signed_coarseBlockMatrix_eq {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (U : Domain d)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) :
    Book.Ch02.coarseBlockMatrix U (Cellpair.anchoredCellCoeff hg j U nu true) =
      Book.Ch02.coarseBlockMatrix U (Cellpair.anchoredCellCoeff hg (Gauge.negateOmegaReg j) U nu false) := by
  apply Book.Ch02.coarseBlockMatrix_eq_ofAEEq
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Cellpair.anchoredCellCoeff_apply, Bool.false_eq_true, ite_true, ite_false,
      Gauge.anchoredStream_negate_omegaReg])

private theorem forwardMatrix_weighted_le_recenteredError {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d) (I : CellIndex Q)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (sigma : PositiveScalar)
    {S : ℝ} (hS : max sigma.1 sigma.1⁻¹ ≤ S) :
    let U := cubeDomain I.2.1
    let a := Cellpair.anchoredCellCoeff hg j U nu false
    let Y := cellRecenteredError hg j Q nu (isotropicComparatorMatrix sigma)
    cubeScaleFactor I.2.1 ^ (1 / 2 : ℝ) * ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤
      (2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * S / (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))) *
        ((1 + matrixNorm (cellGauge hg j Q)) ^ 2 * (1 + Y ^ 2)) := by
  intro U a Y
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let F := cellCompactCoeffFamily Q nu (cellRecenteredSkew hg j Q)
  let f (x : Vec d) := anchoredStream hg j x - cellGauge hg j Q
  let c := cellGauge hg j Q
  have hc := cellGauge_skew hg j Q
  have hneg : matTranspose (-c) = -(-c) := by
    change Matrix.transpose (-c) = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hc
  let a' := Algsuperdiff.Frozen.Section24.perturbCoeffOn U a
    (cellConstantSkewPerturbation U (-c) hneg) 1
  have ha (x : Vec d) : a'.toCoeffField x = nu.1 • (1 : Mat d) + f x := by
    change a.toCoeffField x + (1 : ℝ) • (-c) = _
    simp only [one_smul, a, Cellpair.anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    dsimp only [f, c]
    abel
  have hga (x : Vec d) : a.toCoeffField x = a'.toCoeffField x + c := by
    rw [ha]
    simp only [a, Cellpair.anchoredCellCoeff_apply, Bool.false_eq_true, ite_false]
    change nu.1 • (1 : Mat d) + anchoredStream hg j x =
      nu.1 • (1 : Mat d) + (anchoredStream hg j x - c) + c
    abel
  have haeeq : CoeffOn.AEEq (F.coeffOn I.2.1) a' :=
    (cellCompactCoeffFamily_ae_eq_descendant Q nu (cellRecenteredSkew hg j Q) f
      (cellRecenteredSkew_apply hg j Q) (openCubeSet_subset_of_mem_descendantsAtDepth I.2.2)).trans
        (Filter.Eventually.of_forall (fun x => (ha x).symm))
  have hrestore := cellCoarse_norm_le_add_const_skew hc hga
  rw [← Book.Ch02.coarseBlockMatrix_eq_ofAEEq haeeq] at hrestore
  have hM := cellMatrix_weighted_le_defect Q I F sigma.2
  dsimp only at hM
  rw [← show Y = Book.Ch02.HomogenizationErrorOnCube Q (1 / 4)
      .infinity (.finite 2) F (scalarMatrix sigma.1) from
    cellRecenteredError_eq hg j Q nu (isotropicComparatorMatrix sigma)] at hM
  let r := cubeScaleFactor I.2.1
  let p := (1 + matrixNorm c) ^ 2
  let T := 2 * cubeScaleFactor Q ^ (1 / 2 : ℝ)
  let b := 1 - (3 : ℝ) ^ (-1 / 2 : ℝ)
  have hr : 0 ≤ r ^ (1 / 2 : ℝ) := by dsimp [r, cubeScaleFactor]; positivity
  have hT : 0 ≤ T := by dsimp [T, cubeScaleFactor]; positivity
  have hb : 0 < b := by
    dsimp only [b]
    refine sub_pos.mpr ?_
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  calc
    _ ≤ r ^ (1 / 2 : ℝ) * (p *
        ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U (F.coeffOn I.2.1))‖) :=
      mul_le_mul_of_nonneg_left hrestore hr
    _ = p * (r ^ (1 / 2 : ℝ) *
        ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U (F.coeffOn I.2.1))‖) :=
      mul_left_comm _ _ _
    _ ≤ p * ((T * max sigma.1 sigma.1⁻¹ / b) * (1 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ ≤ p * ((T * S / b) * (1 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hT) hb.le) (by positivity))
        (sq_nonneg _)
    _ = _ := by ring

/-- The two-sign factor, after division by the gauge weight, is dominated
by the two squared recentered errors with a deterministic scalar bound. -/
theorem cellMatrixNormalizedFactor_le_recenteredErrors {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (sigma : PositiveScalar)
    {S : ℝ} (hS : max sigma.1 sigma.1⁻¹ ≤ S) :
    let Y (j : OmegaReg d gamma) := cellRecenteredError hg j Q nu (isotropicComparatorMatrix sigma)
    cellMatrixNormalizedFactor hg j Q nu ≤
      ENNReal.ofReal (2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * S / (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))) *
        ((1 + ENNReal.ofReal (Y j) ^ 2) + (1 + ENNReal.ofReal (Y (Gauge.negateOmegaReg j)) ^ 2)) := by
  intro Y
  let C := 2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * S / (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))
  have hS0 : 0 ≤ S := sigma.2.le.trans ((le_max_left _ _).trans hS)
  have hb : 0 < 1 - (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    refine sub_pos.mpr ?_
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hC : 0 ≤ C := by dsimp [C, cubeScaleFactor]; positivity
  let p := ENNReal.ofReal ((1 + matrixNorm (cellGauge hg j Q)) ^ 2)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_pos (by change 0 < 1 + ‖_‖; positivity))).ne'
  let W (j : OmegaReg d gamma) := 1 + ENNReal.ofReal (Y j) ^ (2 : ℕ)
  let H := ENNReal.ofReal C * (W j + W (Gauge.negateOmegaReg j))
  have hy0 (j : OmegaReg d gamma) : 0 ≤ Y j := by
    let : CompactSpace (closure (openCubeSet Q)) :=
      isCompact_iff_compactSpace.1 (CoarseObservables.cutoff_isCompact_closure_openCubeSet Q)
    let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    dsimp only [Y]
    rw [cellRecenteredError_eq]
    change 0 ≤ Real.rpow _ (1 / 2)
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_nonneg _
  have hb (j' : OmegaReg d gamma) (I : CellIndex Q) :
      ENNReal.ofReal (cubeScaleFactor I.2.1 ^ (1 / 2 : ℝ) *
        ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain I.2.1)
          (Cellpair.anchoredCellCoeff hg j' (cubeDomain I.2.1) nu false))‖) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ((1 + matrixNorm (cellGauge hg j' Q)) ^ 2) * W j') := by
    have H := ENNReal.ofReal_le_ofReal (forwardMatrix_weighted_le_recenteredError hg Q I j' nu sigma hS)
    change _ ≤ ENNReal.ofReal (C * ((1 + matrixNorm (cellGauge hg j' Q)) ^ 2 * (1 + Y j' ^ 2))) at H
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, ENNReal.ofReal_pow (hy0 j')] at H
    exact H
  have hM : cellMatrixFactor hg j Q nu ≤ H * p := by
    unfold cellMatrixFactor
    refine iSup_le fun reverse => iSup_le fun I => ?_
    cases reverse
    · exact (hb j I).trans (by
        dsimp only [H]
        rw [mul_assoc, mul_comm (W j + W (Gauge.negateOmegaReg j)) p]
        exact mul_le_mul_right (mul_le_mul_right le_self_add _) _)
    · rw [signed_coarseBlockMatrix_eq hg _ j nu]
      refine (hb (Gauge.negateOmegaReg j) I).trans ?_
      dsimp only [H]
      rw [matrixNorm_cellGauge_negate, mul_assoc,
        mul_comm (W j + W (Gauge.negateOmegaReg j)) p]
      exact mul_le_mul_right (mul_le_mul_right le_add_self _) _
  change cellMatrixFactor hg j Q nu / p ≤ H
  rw [div_eq_mul_inv]
  exact (mul_le_mul_left hM _).trans_eq (by rw [mul_assoc,
    ENNReal.mul_inv_cancel hp0 ENNReal.ofReal_ne_top, mul_one])

end SpontaneousStochasticity.Cellprob
