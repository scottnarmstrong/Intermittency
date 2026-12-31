module

public import IntermittentField.Exponents.Projections.Coefficients
public import IntermittentField.Exponents.Projections.Sobolev
public import IntermittentField.Exponents.Replacement.Local.Product
public import IntermittentField.Exponents.Replacement.Local.Besov
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# Local estimates for Lemma 8.3: the Poincaré bound for the projections

Step 3 of the proof of Lemma 8.3 (sections/08-exponents.tex:119–128). From `exproj_poincare_h1` and
`exproj_besov`: `‖(1 - P_j)ψ‖ ≲ 3^{ℓ-3j/4} Z σ^{-1/2} ‖√ν ∇g‖` on a cube of scale `ℓ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem exrepl_loc_neg_depth_eq (ℓ : ℤ) (G : Vec d → Vec d) (m : ℕ) :
    cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) 1 G m =
      (3 : ℝ) ^ (-(3 / 4 : ℝ) * m) *
        cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) (1 / 4) G m := by
  unfold cubeBesovNegativeVectorDepthSeminorm
  simp only [Real.rpow_eq_pow]
  rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  ring

theorem exrepl_loc_depthAvg_sub_const (Q : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure Q)) (c : ℝ) (j : ℕ) :
    cubeBesovDepthAverage Q 2 (fun y ↦ f y - c) j = cubeBesovDepthAverage Q 2 f j := by
  rw [exrepl_loc_depthAvg_eq, exrepl_loc_depthAvg_eq]
  unfold descendantsAverage
  refine congrArg _ (Finset.sum_congr rfl fun R hR ↦ ?_)
  unfold cubeBesovOscillation
  rw [cubeFluctuation_sub_const_of_memLp_two R (memLp_on_descendant_of_memLp hR hf)]

private theorem exrepl_loc_geom (q K : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (hK : 0 ≤ K) (j : ℕ)
    (N : ℕ → ℝ) (hN : ∀ m, N m ≤ q ^ m * K) :
    ∑' n : ℕ, ENNReal.ofReal (N (j + n)) ≤ ENNReal.ofReal (q ^ j * K * (1 - q)⁻¹) := by
  have hs : Summable fun n : ℕ ↦ q ^ (j + n) * K :=
    ((summable_geometric_of_lt_one hq0 hq).mul_left (q ^ j) |>.mul_right K).congr
      fun n ↦ by ring
  calc ∑' n : ℕ, ENNReal.ofReal (N (j + n)) ≤ ∑' n : ℕ, ENNReal.ofReal (q ^ (j + n) * K) :=
        ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hN _)
    _ = ENNReal.ofReal (∑' n : ℕ, q ^ (j + n) * K) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs).symm
    _ = _ := by
        congr 1
        have : ∀ n : ℕ, q ^ (j + n) * K = (q ^ j * K) * q ^ n := fun n ↦ by ring
        simp_rw [this]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]

/-- Step 3 of Lemma 8.3: `‖(1 - P_j)(g - c)‖ ≤ C 3^{ℓ - 3j/4} Z σ^{-1/2} ‖√ν ∇g‖` for a solution `g` on
a cube of scale `ℓ`, with the norm of `ℓ²`-averages of the oscillations over the cubes of depth `j`. -/
theorem exrepl_poincare_projection (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (ℓ : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x ℓ) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x ℓ), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x ℓ (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x ℓ), IsDivFormWeakSolutionOn a (rotCube 1 x ℓ) u 0 →
      ∀ (c : ℝ) (j : ℕ),
      √(cubeBesovDepthAverage (originCube d ℓ) 2
          (fun y ↦ (H1Function.rigidPull (R := 1) (one_mem _) x ℓ u).toFun y - c) j) ≤
        C * (3 : ℝ) ^ ℓ * (3 : ℝ) ^ (-(3 / 4 : ℝ) * j) * Z * (√σ)⁻¹ *
          √(ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (u.grad p)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exproj_poincare_h1 d
  obtain ⟨C₂, hC₂, H₂⟩ := exproj_besov (d := d)
  set q : ℝ := (3 : ℝ) ^ (-(3 / 4 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨C₁ * (1 - q)⁻¹ * √C₂, by have := sub_pos.2 hq1; positivity, ?_⟩
  intro x ℓ a ha ν hν hs H hH σ Z hσ hZ u hu c j
  set w := H1Function.rigidPull (R := 1) (one_mem _) x ℓ u with hw
  set D := ν * volumeAverage (rotCube 1 x ℓ) fun p ↦ vecNormSq (u.grad p) with hD
  set B := besovNegSeminorm (1 / 4) 1 x ℓ u.grad with hB
  have hD0 : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hE0 : 0 ≤ homogErrorS (1 / 32) 1 x ℓ (fun p ↦ a p - H) σ := homogErrorS_nonneg (by norm_num) ..
  have hZ0 : 0 ≤ Z := by linarith only [hE0, hZ]
  set r : ℝ := (3 : ℝ) ^ ((1 / 4 : ℝ) * ℓ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set E : ℝ := r * (√C₂ * Z * (√σ)⁻¹ * √D) with hE
  have hE0' : 0 ≤ E := by positivity
  -- the Besov bound of Lemma 8.2(b)
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * ℓ)) * (ENNReal.ofReal σ * B ^ 2) ≤
      ENNReal.ofReal (C₂ * Z ^ 2 * D) :=
    le_trans (mul_le_mul' le_rfl le_self_add) (H₂ x ℓ a ha ν hν hs H hH σ Z hσ hZ u hu)
  obtain ⟨hBfin, hB'E'⟩ := exrepl_loc_besov_real (X := B) ℓ hσ (by positivity) h1
  set B' := B.toReal with hB'
  have hB'0 : 0 ≤ B' := ENNReal.toReal_nonneg
  have hBeq : B = ENNReal.ofReal B' := (ENNReal.ofReal_toReal hBfin).symm
  have hB'E : B' ≤ E := hB'E'.trans_eq (by
    rw [hE, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hC₂.le,
      Real.sqrt_sq hZ0]
    ring)
  have hq_pow : ∀ m : ℕ, q ^ m = (3 : ℝ) ^ (-(3 / 4 : ℝ) * m) := fun m ↦ by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hpull : besovNegSeminorm (1 / 4) 1 0 ℓ w.grad = B := by
    have : w.grad = rigidPullVec 1 x u.grad :=
      funext fun y ↦ H1Function.rigidPull_grad (one_mem _) x ℓ u y
    rw [this, hB]
    exact besovNegSeminorm_rigidPullVec (one_mem _) (1 / 4) x ℓ u.grad_memVectorL2
  have hterm : ∀ m : ℕ, cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) 1 w.grad m ≤
      q ^ m * (E / r) := by
    intro m
    have h := exrepl_loc_term_le_besov (1 / 4) ℓ w.grad m
    rw [hpull, hBeq, ENNReal.ofReal_le_ofReal_iff hB'0] at h
    rw [exrepl_loc_neg_depth_eq, hq_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    rw [le_div_iff₀ hr0]
    nlinarith [mul_comm r (cubeBesovNegativeVectorDepthSeminorm (originCube d ℓ) (1 / 4) w.grad m)]
  have h1 := H₁ x ℓ u j
  simp only at h1
  have hsum := exrepl_loc_geom q (E / r) hq0.le hq1 (by positivity) j _ hterm
  have hfin := h1.trans (mul_le_mul' le_rfl hsum)
  have hcs : 0 ≤ C₁ * cubeScaleFactor (originCube d ℓ) :=
    mul_nonneg hC₁.le (zpow_nonneg (by norm_num) _)
  have hq' : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (sub_pos.2 hq1).le
  rw [← ENNReal.ofReal_mul hcs, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hcs (mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) (by positivity)) hq'))] at hfin
  rw [exrepl_loc_depthAvg_sub_const _ w.memL2_normalizedCubeMeasure, Real.sqrt_eq_rpow]
  refine hfin.trans (le_of_eq ?_)
  rw [hE, hq_pow]
  field_simp
  simp [cubeScaleFactor_originCube]
  ring

end IntermittentField
