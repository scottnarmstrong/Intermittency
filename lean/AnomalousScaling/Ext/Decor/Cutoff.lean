module

public import AnomalousScaling.Proof.Recurrence.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The matrix cutoff in *The multifractal structure*, §6.1

The cutoff is radial in Frobenius distance from the identity. Its argument is polynomial
in the entries, so it is smooth at the identity as well.
-/

public section

open Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise ContDiff Topology

namespace AnomalousScaling.Decor

variable {d : ℕ}

/-- The smooth cutoff used in the first-order term. -/
@[expose] noncomputable def slopeCutoff (A : Mat d) : ℝ :=
  Real.smoothTransition ((64 / 3 : ℝ) * (1 / 16 - matrixFrobeniusNormSq (A - 1)))

/-- The plateau and the support of the radial cutoff. -/
theorem slopeCutoff_bounds (A : Mat d) :
    slopeCutoff A ∈ Set.Icc (0 : ℝ) 1 ∧
    (matrixFrobeniusNorm (A - 1) ≤ 1 / 8 → slopeCutoff A = 1) ∧
    (1 / 4 ≤ matrixFrobeniusNorm (A - 1) → slopeCutoff A = 0) := by
  have hn := matrixFrobeniusNorm_nonneg (A - 1)
  have he : matrixFrobeniusNorm (A - 1) ^ 2 = matrixFrobeniusNormSq (A - 1) :=
    Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _)
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro h
    apply Real.smoothTransition.one_of_one_le
    have := (sq_le_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1 / 8)).2 h
    linarith
  · intro h
    apply Real.smoothTransition.zero_of_nonpos
    have := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hn).2 h
    linarith

theorem contDiff_slopeCutoff : ContDiff ℝ ∞ (slopeCutoff (d := d)) := by
  have h : ContDiff ℝ ∞ (fun A : Mat d ↦
      (64 / 3 : ℝ) * (1 / 16 - matrixFrobeniusNormSq (A - 1))) := by
    unfold matrixFrobeniusNormSq
    refine contDiff_const.mul (contDiff_const.sub (ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ ?_))
    change ContDiff ℝ ∞ (fun A : Mat d ↦ (A i j - (1 : Mat d) i j) ^ 2)
    fun_prop
  exact Real.smoothTransition.contDiff.comp h

/-- The cutoff rank-one test in the first-order term. -/
@[expose] noncomputable def cutoffSlopeTest (p : ℝ) (x : Vec d) (A : Mat d) : Mat d :=
  slopeCutoff A • AnomalousScaling.Proof.recurrenceTest p x A

private theorem decor_vecNorm_smul (t : ℝ) (x : Vec d) :
    vecNorm (t • x) = |t| * vecNorm x :=
  norm_smul t (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))

private theorem decor_cutoffSlopeTest_smul (p : ℝ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    cutoffSlopeTest p (t • x) = t ^ p • cutoffSlopeTest p x := by
  funext A
  have hAx : matVecMul (matTranspose A) (t • x) = t • matVecMul (matTranspose A) x :=
    Matrix.mulVec_smul _ _ _
  have hpow : t ^ (p - 2) * t * t = t ^ p := by
    rw [← Real.rpow_add_one ht.ne', ← Real.rpow_add_one ht.ne']
    congr 1
    ring
  ext i j
  simp only [cutoffSlopeTest, AnomalousScaling.Proof.recurrenceTest,
    AnomalousScaling.Proof.recurrenceVectorPower, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hAx]
  change slopeCutoff A * (t * x i *
      (vecNorm (t • matVecMul (matTranspose A) x) ^ (p - 2) *
        (t * matVecMul (matTranspose A) x j))) = _
  change _ = t ^ p * (slopeCutoff A * (x i *
    (vecNorm (matVecMul (matTranspose A) x) ^ (p - 2) * matVecMul (matTranspose A) x j)))
  rw [decor_vecNorm_smul, abs_of_pos ht, Real.mul_rpow ht.le (vecNorm_nonneg _), ← hpow]
  ring

private noncomputable def decorRegularizedTest (z : (ℝ × Vec d) × Mat d) : Mat d :=
  let v := matVecMul (matTranspose z.2) z.1.2
  let q := vecNormSq v
  (q + Real.smoothTransition (1 / 2 - q)) ^ ((z.1.1 - 2) / 2) •
    (slopeCutoff z.2 • Matrix.vecMulVec z.1.2 v)

private theorem decor_contDiff_regularizedTest :
    ContDiff ℝ ∞ (decorRegularizedTest (d := d)) := by
  let v (z : (ℝ × Vec d) × Mat d) := matVecMul (matTranspose z.2) z.1.2
  let q (z : (ℝ × Vec d) × Mat d) := vecNormSq (v z)
  have hv : ContDiff ℝ ∞ v := by
    apply contDiff_pi.2
    intro i
    change ContDiff ℝ ∞ (fun z : (ℝ × Vec d) × Mat d ↦ ∑ j, z.2 j i * z.1.2 j)
    exact ContDiff.sum fun j _ ↦ by fun_prop
  have hq : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ (fun z ↦ ∑ i, v z i * v z i)
    exact ContDiff.sum fun i _ ↦ ((contDiff_pi.1 hv) i).mul ((contDiff_pi.1 hv) i)
  have hpos (z) : 0 < q z + Real.smoothTransition (1 / 2 - q z) := by
    by_cases h : q z = 0
    · rw [h, zero_add]
      exact Real.smoothTransition.pos_of_pos (by norm_num)
    · exact add_pos_of_pos_of_nonneg
        (lt_of_le_of_ne (by rw [show q z = vecNorm (v z) ^ 2 from
          (vecNorm_sq_eq_vecNormSq _).symm]; positivity) (Ne.symm h)) (Real.smoothTransition.nonneg _)
  have hpow : ContDiff ℝ ∞ (fun z : (ℝ × Vec d) × Mat d ↦
      (q z + Real.smoothTransition (1 / 2 - q z)) ^ ((z.1.1 - 2) / 2)) :=
    (hq.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub hq))).rpow
      (by fun_prop) (fun z ↦ (hpos z).ne')
  have hprod : ContDiff ℝ ∞ (fun z : (ℝ × Vec d) × Mat d ↦ Matrix.vecMulVec z.1.2 (v z)) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    change ContDiff ℝ ∞ (fun z : (ℝ × Vec d) × Mat d ↦ z.1.2 i * v z j)
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × Vec d) × Mat d ↦ z.1.2 i)).mul
      ((contDiff_pi.1 hv) j)
  exact hpow.smul ((contDiff_slopeCutoff.comp contDiff_snd).smul hprod)

private theorem decor_unit_test_eq {x : Vec d} (hx : vecNorm x = 1) (p : ℝ) (A : Mat d) :
    cutoffSlopeTest p x A = decorRegularizedTest ((p, x), A) := by
  by_cases hA : 1 / 4 ≤ matrixFrobeniusNorm (A - 1)
  · simp [cutoffSlopeTest, decorRegularizedTest, (slopeCutoff_bounds A).2.2 hA]
  let v := matVecMul (matTranspose A) x
  have hv : 3 / 4 ≤ vecNorm v := by
    have hlin : matVecMul (matTranspose (A - 1)) x = v - x := by
      change ((A - 1).transpose).mulVec x = A.transpose.mulVec x - x
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hsmall := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (A - 1)) x
    rw [hlin, AnomalousScaling.Proof.matrixOperatorNorm_matTranspose, hx, mul_one] at hsmall
    have htri : vecNorm x ≤ vecNorm v + vecNorm (v - x) := by
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      change ‖u‖ ≤ ‖w‖ + ‖w - u‖
      rw [← norm_neg (w - u), neg_sub]
      exact norm_le_insert' u w
    have := matrixOperatorNorm_le_matrixFrobeniusNorm (A - 1)
    linarith
  have hq : 1 / 2 ≤ vecNormSq v := by
    rw [← vecNorm_sq_eq_vecNormSq]
    nlinarith
  have hb : (vecNormSq v) ^ ((p - 2) / 2) = vecNorm v ^ (p - 2) := by
    rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast_mul (vecNorm_nonneg _)]
    congr 1
    push_cast
    ring
  unfold decorRegularizedTest
  dsimp only
  change cutoffSlopeTest p x A = (vecNormSq v + Real.smoothTransition (1 / 2 - vecNormSq v)) ^
    ((p - 2) / 2) • (slopeCutoff A • Matrix.vecMulVec x v)
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq), add_zero, hb]
  ext i j
  simp only [cutoffSlopeTest, AnomalousScaling.Proof.recurrenceTest,
    AnomalousScaling.Proof.recurrenceVectorPower, Matrix.smul_apply, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul]
  change slopeCutoff A * (x i * (vecNorm v ^ (p - 2) * v j)) = _
  ring

private theorem decor_entrywise_norm_le (A : Mat d) : ‖A‖ ≤ matrixOperatorNorm A := by
  refine (pi_norm_le_iff_of_nonneg (matrixOperatorNorm_nonneg A)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (matrixOperatorNorm_nonneg A)).2 fun j ↦ ?_
  exact abs_entry_le_matrixOperatorNorm A i j

private theorem decor_operatorNorm_le (A : Mat d) : matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  refine ((matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    (matrixFrobeniusNorm_le_sum_abs_entries A)).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem decor_smooth_slice (p : ℝ) (x : Vec d) :
    ContDiff ℝ ∞ (fun A : Mat d ↦ decorRegularizedTest ((p, x), A)) :=
  decor_contDiff_regularizedTest.comp (contDiff_const.prodMk contDiff_id)

private theorem decor_norm_slice_deriv_le (p : ℝ) (x : Vec d) (A : Mat d) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun B : Mat d ↦ decorRegularizedTest ((p, x), B)) A‖ ≤
      ‖iteratedFDeriv ℝ j decorRegularizedTest ((p, x), A)‖ := by
  let L := ContinuousLinearMap.inr ℝ (ℝ × Vec d) (Mat d)
  let f := fun z : (ℝ × Vec d) × Mat d ↦ decorRegularizedTest (((p, x), 0) + z)
  have hf : ContDiff ℝ ∞ f :=
    decor_contDiff_regularizedTest.comp (contDiff_const.add contDiff_id)
  have hL : ∀ B : Mat d, ((p, x), 0) + L B = ((p, x), B) := by
    intro B
    change ((p, x) + 0, (0 : Mat d) + B) = _
    rw [add_zero, zero_add]
  have he : (fun B : Mat d ↦ decorRegularizedTest ((p, x), B)) = f ∘ L :=
    funext fun B ↦ congrArg decorRegularizedTest (hL B).symm
  have hcomp : iteratedFDeriv ℝ j (f ∘ L) A =
      (iteratedFDeriv ℝ j f (L A)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hf A (by simp)
  rw [he, hcomp]
  have ht : iteratedFDeriv ℝ j f (L A) = iteratedFDeriv ℝ j decorRegularizedTest ((p, x), A) := by
    rw [show f = (fun z ↦ decorRegularizedTest (((p, x), 0) + z)) from rfl,
      iteratedFDeriv_comp_add_left, hL]
  rw [ht]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)))

private theorem decor_unit_deriv_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 → ∀ x : Vec d, vecNorm x = 1 → ∀ A : Mat d, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (cutoffSlopeTest p x) A‖ ≤ C := by
  let K := (Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Vec d) 1) ×ˢ
    Metric.closedBall (1 : Mat d) (1 / 4)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  let G (z : (ℝ × Vec d) × Mat d) :=
    ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j decorRegularizedTest z‖
  have hG : Continuous G :=
    continuous_finsetSum _ fun j _ ↦
      (decor_contDiff_regularizedTest.continuous_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ ∞)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp hp₂ x hx A j hj ↦ ?_⟩
  by_cases hA : 1 / 4 < matrixFrobeniusNorm (A - 1)
  · have hc : Continuous (fun B : Mat d ↦ matrixFrobeniusNorm (B - 1)) := by
      unfold matrixFrobeniusNorm matrixFrobeniusNormSq
      fun_prop
    have he : cutoffSlopeTest p x =ᶠ[𝓝 A] (fun _ ↦ 0) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hA)] with B hB
      exact show slopeCutoff B • _ = 0 by rw [(slopeCutoff_bounds B).2.2 hB.le, zero_smul]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp
  have hx' : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    exact (PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i).trans_eq hx
  have hA' := ((decor_entrywise_norm_le (A - 1)).trans
    (matrixOperatorNorm_le_matrixFrobeniusNorm _)).trans (le_of_not_gt hA)
  have hz : ((p, x), A) ∈ K :=
    ⟨⟨⟨hp, hp₂⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx'⟩,
      by simpa only [Metric.mem_closedBall, dist_eq_norm] using hA'⟩
  rw [show cutoffSlopeTest p x = fun B ↦ decorRegularizedTest ((p, x), B) from
    funext (decor_unit_test_eq hx p)]
  refine (decor_norm_slice_deriv_le p x A j).trans ?_
  calc
    _ ≤ G ((p, x), A) := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
    _ ≤ ‖G ((p, x), A)‖ := le_abs_self _
    _ ≤ C := hC _ hz
    _ ≤ max C 0 := le_max_left _ _

private theorem decor_test_zero (p : ℝ) :
    cutoffSlopeTest (d := d) p 0 = fun _ ↦ 0 := by
  funext A
  ext i j
  simp [cutoffSlopeTest, AnomalousScaling.Proof.recurrenceTest]

private theorem decor_normalize (p : ℝ) {x : Vec d} (hx : x ≠ 0) :
    let u := (vecNorm x)⁻¹ • x
    vecNorm u = 1 ∧ cutoffSlopeTest p x = vecNorm x ^ p • cutoffSlopeTest p u := by
  intro u
  have ht : 0 < vecNorm x :=
    norm_pos_iff.mpr (fun h ↦ hx (WithLp.toLp_injective 2 h))
  have hxu : vecNorm x • u = x := by
    change vecNorm x • ((vecNorm x)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  refine ⟨?_, (congrArg (cutoffSlopeTest p) hxu).symm.trans (decor_cutoffSlopeTest_smul p ht u)⟩
  change vecNorm ((vecNorm x)⁻¹ • x) = 1
  rw [decor_vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne']

/-- Smoothness in the matrix argument, including at the zero observation. -/
theorem contDiff_cutoffSlopeTest (p : ℝ) (x : Vec d) :
    ContDiff ℝ ∞ (cutoffSlopeTest p x) := by
  by_cases hx : x = 0
  · rw [hx, decor_test_zero]
    exact contDiff_const
  let u := (vecNorm x)⁻¹ • x
  obtain ⟨hu, he⟩ := decor_normalize p hx
  rw [he, show cutoffSlopeTest p u = fun B ↦ decorRegularizedTest ((p, u), B) from
    funext (decor_unit_test_eq hu p)]
  exact (decor_smooth_slice p u).const_smul (vecNorm x ^ p)

/-- The order-positive cutoff test is jointly measurable in the observation and the matrix. -/
theorem measurable_cutoffSlopeTest {p : ℝ} (hp : 0 < p) :
    Measurable (fun z : Vec d × Mat d ↦ cutoffSlopeTest p z.1 z.2) := by
  have he (x : Vec d) (A : Mat d) : cutoffSlopeTest p x A =
      vecNorm x ^ p • decorRegularizedTest ((p, (vecNorm x)⁻¹ • x), A) := by
    by_cases hx : x = 0
    · simp [hx, decor_test_zero, vecNorm, Real.zero_rpow hp.ne']
    obtain ⟨hu, hcut⟩ := decor_normalize p hx
    rw [congrFun hcut A, Pi.smul_apply, decor_unit_test_eq hu]
  simp_rw [he]
  have hv : Continuous (fun z : Vec d × Mat d ↦ vecNorm z.1) :=
    AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.comp continuous_fst
  have hT : Measurable (decorRegularizedTest (d := d)) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have h : Continuous (fun z : (ℝ × Vec d) × (Fin d → Fin d → ℝ) ↦
        decorRegularizedTest ((z.1.1, z.1.2), Matrix.of z.2) i j) :=
      (decor_contDiff_regularizedTest.continuous.comp continuous_id).matrix_elem i j
    exact h.measurable
  exact (hv.rpow_const (fun _ ↦ Or.inr hp.le)).measurable.smul
    (hT.comp ((measurable_const.prodMk (hv.measurable.inv.smul measurable_fst)).prodMk measurable_snd))

/-- The cutoff test and its first two derivatives are uniformly (O(|x|^p)) for (1 \le p \le 2).
The same constant controls its one-shell difference in operator norm. -/
theorem cutoffSlopeTest_estimates (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 → ∀ x : Vec d,
      (∀ A : Mat d, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j (cutoffSlopeTest p x) A‖ ≤ C * vecNorm x ^ p) ∧
      (∀ A : Mat d, matrixOperatorNorm (cutoffSlopeTest p x A) ≤ C * vecNorm x ^ p) ∧
      (∀ A B : Mat d, matrixOperatorNorm (cutoffSlopeTest p x A - cutoffSlopeTest p x B) ≤
        C * vecNorm x ^ p * matrixOperatorNorm (A - B)) := by
  obtain ⟨C, hC, hunit⟩ := decor_unit_deriv_bound d
  have hd : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
  have hD (p : ℝ) (hp : 1 ≤ p) (hp₂ : p ≤ 2) (x : Vec d) (A : Mat d) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (cutoffSlopeTest p x) A‖ ≤ C * vecNorm x ^ p := by
    by_cases hx : x = 0
    · rw [hx, decor_test_zero, iteratedFDeriv_fun_zero]
      simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hC (Real.rpow_nonneg (vecNorm_nonneg (0 : Vec d)) p)
    let u := (vecNorm x)⁻¹ • x
    obtain ⟨hu, he⟩ := decor_normalize p hx
    rw [he, iteratedFDeriv_const_smul_apply ((contDiff_cutoffSlopeTest p u).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hunit p hp hp₂ u hu A j hj)
      (Real.rpow_nonneg (vecNorm_nonneg x) p)
  refine ⟨max C ((d : ℝ) ^ 2 * C), hC.trans (le_max_left _ _), fun p hp hp₂ x ↦ ?_⟩
  have hx : 0 ≤ vecNorm x ^ p := Real.rpow_nonneg (vecNorm_nonneg x) p
  refine ⟨?_, ?_, ?_⟩
  · intro A j hj
    exact (hD p hp hp₂ x A j hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  · intro A
    refine (decor_operatorNorm_le _).trans ?_
    have hbound : ‖cutoffSlopeTest p x A‖ ≤ C * vecNorm x ^ p := by
      simpa only [norm_iteratedFDeriv_zero] using hD p hp hp₂ x A 0 (by decide)
    exact (mul_le_mul_of_nonneg_left hbound hd).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
  · intro A B
    have hdiff := (contDiff_cutoffSlopeTest p x).differentiable (by simp)
    have hLip := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun Z _ ↦ hdiff Z) (fun Z _ ↦ by
        simpa only [norm_iteratedFDeriv_one] using hD p hp hp₂ x Z 1 (by decide))
      (Set.mem_univ B) (Set.mem_univ A)
    refine (decor_operatorNorm_le _).trans ((mul_le_mul_of_nonneg_left hLip hd).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
      (decor_entrywise_norm_le (A - B)) (norm_nonneg _)
      (mul_nonneg (hC.trans (le_max_left _ _)) hx)

end AnomalousScaling.Decor
