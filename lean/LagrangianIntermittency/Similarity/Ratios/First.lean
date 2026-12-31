module

public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.sigmaBar_mul_mean_grad_sq_le
import LagrangianIntermittency.Similarity.Ratios.Cell
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The first ratio, pointwise

`3^n |𝔹_Q ξ| / (τ_n D_Q[ξ])^{1/2} ≤ 2 (1 + ℰ)²` for `Q = x + □_n ⊆ □_m` and `ℰ = ℰ_{1/32}(Q)`
(Lemma 4.1(a), `01-statements.tex:467`, and `ℰ_{1/8} ≤ ℰ_{1/32}`; `04:54`). The quotient is `0` when
`D_Q[ξ] = 0` (`0/0 = 0`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02

namespace LagrangianIntermittency

variable {d : ℕ}

theorem liratio_three_sq (n : ℤ) : ((3 : ℝ) ^ n) ^ 2 = (3 : ℝ) ^ (2 * n) := by
  rw [sq, ← zpow_add₀ (by norm_num)]
  ring_nf

/-- `x / √T ≤ L` when `x² ≤ L² T` (with `x / 0 = 0`). -/
theorem liratio_div_sqrt_le {x T L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (h : x ^ 2 ≤ L ^ 2 * T) : x / Real.sqrt T ≤ L := by
  rcases hT.eq_or_lt with rfl | hT
  · simp [hL]
  rw [div_le_iff₀ (Real.sqrt_pos.2 hT)]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hx, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at this

/-- The first ratio of Proposition 3.10, pointwise. -/
theorem liratio_first (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {m n : ℤ} (hnm : n ≤ m) {x : Vec d} (hQ : cube x n ⊆ cube 0 m) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    (3 : ℝ) ^ n * vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube x n) ω) ξ) /
        Real.sqrt (diffusiveTime M n * dissipation M m (cube x n) ξ ω) ≤
      Real.sqrt 2 * (1 + cubeError M m x n (1 / 32) ω) ^ 2 := by
  have := neZero_of_model M
  obtain ⟨w, hw, hB, hD, -⟩ := liratio_exists_restrict M m hQ ξ ω
  have hs := sigmaBar_mul_mean_grad_sq_le d hd cstar hcstar γ M hM hRot m x n hnm ω w
    (by simpa using hw)
  have hs0 : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have h0 : 0 ≤ cubeError M m x n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
  have h1 : cubeError M m x n (1 / 8) ω ≤ cubeError M m x n (1 / 32) ω :=
    homogErrorS_antitone (by norm_num) (by norm_num) ..
  set E := cubeError M m x n (1 / 32) ω with hE
  set E8 := cubeError M m x n (1 / 8) ω with hE8
  have hD0 : 0 ≤ dissipation M m (cube x n) ξ ω := by
    rw [hD _ subset_rfl]
    exact mul_nonneg M.nu_pos.le (compare_average_nonneg fun p ↦ vecNormSq_nonneg _)
  rw [hD _ subset_rfl] at hD0 ⊢
  dsimp only at hs
  rw [← vecNorm_sq_eq_vecNormSq] at hs
  rw [← hB]
  have hsq : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hA : 1 + Real.sqrt 2 * E8 + 2 * E8 ^ 2 ≤ 2 * (1 + E) ^ 4 := by
    have h2 : 1 + E8 ≤ 1 + E := by linarith
    have h3 : (1 + E) ^ 2 ≤ (1 + E) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (1 + E8) ^ 2 ≤ (1 + E) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h5 : 1 + Real.sqrt 2 * E8 + 2 * E8 ^ 2 ≤ 2 * (1 + E8) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq h0, h0]
    linarith only [h3, h4, h5]
  have key := hs.trans (mul_le_mul_of_nonneg_right hA hD0)
  have hP : 0 < (3 : ℝ) ^ (2 * n) := zpow_pos (by norm_num) _
  refine (liratio_div_sqrt_le (mul_nonneg (zpow_nonneg (by norm_num) _) (vecNorm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (mul_nonneg (div_nonneg hP.le hs0.le) hD0)
    ?_).trans le_rfl
  rw [mul_pow, liratio_three_sq, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
    show (3 : ℝ) ^ (2 * n) / sigmaBar M n * _ = _ from rfl]
  calc _ = (3 : ℝ) ^ (2 * n) / sigmaBar M n * (sigmaBar M n * _) := by field_simp
    _ ≤ (3 : ℝ) ^ (2 * n) / sigmaBar M n * _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end LagrangianIntermittency
