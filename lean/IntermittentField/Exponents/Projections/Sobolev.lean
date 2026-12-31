module

public import AnomalousScaling.Prelim.HomogDet.Transport
public import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.LocalStability.Est.Moments

/-!
# Projection Poincaré inequality for Sobolev functions

The Sobolev case of Lemma 8.1. Apply the Neumann Poincaré estimate
on each cube at the starting depth and combine the bounds by Minkowski.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

private theorem exproj_coord_depth_le {d : ℕ} (Q : TriadicCube d) (G : Vec d → Vec d)
    (k : ℕ) (a : Fin d) :
    cubeBesovCircDepthSeminorm Q 1 2 (fun p ↦ G p a) k ≤
      cubeScaleFactor Q * cubeBesovNegativeVectorDepthSeminorm Q 1 G k := by
  have havg : cubeBesovCircDepthAverage Q 2 (fun p ↦ G p a) k ≤
      cubeBesovNegativeVectorDepthAverage Q G k := by
    refine descendantsAverage_le_descendantsAverage Q k fun R _ ↦ ?_
    have h : ‖cubeAverage R (fun p ↦ G p a)‖ ^ (2 : ℝ≥0∞).toReal =
        (cubeAverageVec R G a) ^ 2 := by
      change ‖cubeAverage R (fun p ↦ G p a)‖ ^ (2 : ℝ≥0∞).toReal =
        (cubeAverage R (fun p ↦ G p a)) ^ 2
      norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h]
    exact (Finset.single_le_sum (f := fun b ↦ (cubeAverageVec R G b) ^ 2)
      (fun b _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans_eq
        (Finset.sum_congr rfl fun b _ ↦ pow_two _)
  have hscale : cubeBesovCircDepthWeight Q 1 k =
      cubeScaleFactor Q * (3 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)) := by
    rw [cubeBesovCircDepthWeight, Real.rpow_one, neg_one_mul, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, div_eq_mul_inv]
  rw [cubeBesovCircDepthSeminorm, hscale, cubeBesovNegativeVectorDepthSeminorm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zpow_nonneg three_pos.le _)
    (Real.rpow_nonneg three_pos.le _))
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt havg

/-- Lemma 8.1 for a Sobolev function on a translated triadic cube. After translating to the origin, the depth
average gives the squared normalized oscillation after projection at depth
j. The negative vector depth seminorm includes the weight at depth j + n. -/
theorem exproj_poincare_h1 (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (w : H1Function (rotCube 1 x i)) (j : ℕ),
      let Q := originCube d i
      let u := H1Function.rigidPull (R := 1) (one_mem _) x i w
      ENNReal.ofReal ((cubeBesovDepthAverage Q 2 u.toFun j) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (C * cubeScaleFactor Q) *
          ∑' n : ℕ, ENNReal.ofReal (cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n)) := by
  classical
  let C₁ := fullVectorPoincareCubeConstant (originCube d 0) * (3 : ℝ) ^ ((d : ℝ) + 1)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (fullVectorPoincareCubeConstant_nonneg _)
    (Real.rpow_nonneg three_pos.le _)
  refine ⟨(C₁ + 1) * d, mul_pos (by linarith only [hC₁])
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))), ?_⟩
  intro x i w j Q u
  let L : ℝ := (cubeBesovDepthAverage Q 2 u.toFun j) ^ (1 / 2 : ℝ)
  let A (R : TriadicCube d) (N : ℕ) := ∑ a : Fin d,
    cubeBesovCircPartialNorm R 1 2 1 (N + 1) (fun p ↦ u.grad p a)
  let B (R : TriadicCube d) := ∑ a : Fin d, cubeBesovCircNorm R 1 2 1 (fun p ↦ u.grad p a)
  have hCeq : Book.Ch01.Legacy.fullVectorPoincareConstant Q =
      fullVectorPoincareCubeConstant (originCube d 0) := by
    change fullVectorPoincareCubeConstant Q = _
    rw [fullVectorPoincareCubeConstant_eq_dimensionConstant,
      fullVectorPoincareCubeConstant_eq_dimensionConstant (originCube d 0)]
  have hlocal := Book.Ch01.Legacy.h1_descendantLocalFullCircPoincare Q u j
    j (Finset.mem_range.mpr (Nat.lt_succ_self j))
  rw [hCeq] at hlocal
  have hloc : L ≤ C₁ * (descendantsAverage Q j (fun R ↦ B R ^ 2)) ^ (1 / 2 : ℝ) := by
    dsimp only [L]
    unfold cubeBesovDepthAverage
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
    simp only [Real.rpow_two]
    have hsq : descendantsAverage Q j (fun R ↦ cubeBesovOscillation R 2 u.toFun ^ 2) ≤
        descendantsAverage Q j (fun R ↦ (C₁ * B R) ^ 2) := by
      refine descendantsAverage_le_descendantsAverage Q j fun R hR ↦ ?_
      have hRmem := memLp_on_descendant_of_memLp hR u.memL2_normalizedCubeMeasure
      have hRloc := hlocal R hR
      rw [cubeBesovOscillation_cubeFluctuation_eq_of_memLp_two R Q hRmem] at hRloc
      exact pow_le_pow_left₀ (cubeBesovOscillation_nonneg _ _ _) hRloc 2
    have hexpand : (fun R ↦ (C₁ * B R) ^ 2) = fun R ↦ C₁ ^ 2 * B R ^ 2 :=
      funext fun R ↦ mul_pow C₁ (B R) 2
    rw [hexpand, descendantsAverage_mul_left] at hsq
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁]
      using Real.sqrt_le_sqrt hsq
  have hconv := tendsto_cubeBesovDepthWeight_mul_L2_descendantsAverage_sum_components_circPartialNorm_to_circNorm
    Q 0 u.grad j u.grad_coord_memL2_normalizedCubeMeasure
  simp only [cubeBesovDepthWeight, neg_zero, Real.rpow_zero, one_mul] at hconv
  have hlim : Filter.Tendsto (fun N ↦ ENNReal.ofReal
      (C₁ * (descendantsAverage Q j (fun R ↦ A R N ^ 2)) ^ (1 / 2 : ℝ)))
      Filter.atTop (nhds (ENNReal.ofReal
        (C₁ * (descendantsAverage Q j (fun R ↦ B R ^ 2)) ^ (1 / 2 : ℝ)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hconv.const_mul C₁)
  refine (ENNReal.ofReal_le_ofReal hloc).trans (le_of_tendsto hlim (.of_forall fun N ↦ ?_))
  let I := (Finset.univ : Finset (Fin d)).product (Finset.range (N + 2))
  let F (R : TriadicCube d) (p : Fin d × ℕ) :=
    cubeBesovCircDepthSeminorm R 1 2 (fun y ↦ u.grad y p.1) p.2
  have hA : ∀ R, A R N = ∑ p ∈ I, F R p := by
    intro R
    simp only [A, cubeBesovCircPartialNorm_one_eq_sum]
    exact (Finset.sum_product _ _ (F R)).symm
  have hM := descendantsAverage_L2_sum_le_sum_descendantsAverage_L2 Q j I F
    (fun R _ p _ ↦ cubeBesovCircDepthSeminorm_nonneg R 1 2 _ p.2)
  simp_rw [← hA] at hM
  have hF (p : Fin d × ℕ) :
      (descendantsAverage Q j (fun R ↦ F R p ^ 2)) ^ (1 / 2 : ℝ) ≤
        cubeScaleFactor Q * cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + p.2) := by
    simp only [F]
    rw [descendantsAverage_sq_cubeBesovCircDepthSeminorm_eq_shifted, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (cubeBesovCircDepthSeminorm_nonneg Q 1 2 _ _)]
    exact exproj_coord_depth_le Q u.grad _ _
  have hC : 0 ≤ cubeScaleFactor Q := zpow_nonneg three_pos.le _
  have hsum := hM.trans (Finset.sum_le_sum fun p (_ : p ∈ I) ↦ hF p)
  have hreindex :
      ∑ p ∈ I, cubeScaleFactor Q * cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + p.2) =
        ∑ _a : Fin d, ∑ n ∈ Finset.range (N + 2),
          cubeScaleFactor Q * cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n) :=
    Finset.sum_product' _ _ (fun (_ : Fin d) n ↦
      cubeScaleFactor Q * cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n))
  rw [hreindex] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hnonneg n : 0 ≤ cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n) :=
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hscale : C₁ * (d * (cubeScaleFactor Q * ∑ n ∈ Finset.range (N + 2),
      cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n))) ≤
      ((C₁ + 1) * d * cubeScaleFactor Q) * ∑ n ∈ Finset.range (N + 2),
        cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (j + n) := by
    rw [mul_assoc ((C₁ + 1) * d), mul_assoc (C₁ + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith only : C₁ ≤ C₁ + 1)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Finset.sum_nonneg fun n _ ↦ hnonneg n)))
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum hC₁).trans hscale)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnonneg n)]
  exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)

end IntermittentField
