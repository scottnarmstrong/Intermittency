module

public import AnomalousScaling.Prelim.Defs.Error
public import ScalarMultifractal.Levels.LOne.Projections
public import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowCD.Energy
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Levels.LOne.Step

/-!
# The Caccioppoli inequality in `L¹` (Lemma 7.4(a))

Source: `sections/07-levels.tex:67-79`. For a solution `u` of `∇ · a∇u = 0` in `R = x + □_i` with
`1 + ℰ_{1/32}(R; a - H, σ) ≤ Z`, the energy density in `x + □_{i-2}` is at most
`C Z^{4d+4} σ M₁(R; u)²`. The step of the previous file is iterated over balls whose radii increase
from `3^{i-2}/2` to `3^i/6`; the increments are `2 · 3^{i-3-n}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Filter Topology

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- The absorption of the energy over infinitely many steps. -/
private theorem absorb {φ : ℕ → ℝ} {A D Φ : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D) (hφ : ∀ n, φ n ≤ Φ)
    (h : ∀ n, φ n ≤ (2 * A)⁻¹ * φ (n + 1) + D * A ^ n) : φ 0 ≤ 2 * D := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have key (n : ℕ) : φ 0 ≤ (2 * A)⁻¹ ^ n * φ n + 2 * D * (1 - (1 / 2) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ (2 * A)⁻¹ ^ n)
      have h2 : (2 * A)⁻¹ ^ n * (D * A ^ n) = D * (1 / 2) ^ n := by
        rw [mul_inv, mul_pow, inv_pow A]
        field_simp
      rw [mul_add, h2, ← mul_assoc, ← pow_succ] at h1
      have h3 : 2 * D * (1 - (1 / 2) ^ (n + 1)) =
          D * (1 / 2) ^ n + 2 * D * (1 - (1 / 2) ^ n) := by ring
      linarith
  have hle (n : ℕ) : φ 0 ≤ (2 * A)⁻¹ ^ n * Φ + 2 * D := by
    have h1 := mul_le_mul_of_nonneg_left (hφ n) (by positivity : 0 ≤ (2 * A)⁻¹ ^ n)
    have h2 : 0 ≤ 2 * D * (1 / 2) ^ n := by positivity
    linarith [key n]
  have ht : Tendsto (fun n : ℕ ↦ (2 * A)⁻¹ ^ n * Φ + 2 * D) atTop (𝓝 (0 * Φ + 2 * D)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).mul_const Φ).add_const _
  simpa using ge_of_tendsto' ht hle

/-- The choice of the depth of the cells: the first coefficient is small and the second is
`Z^{4d+4}` times a power of `P`. -/
private theorem exists_depth {d : ℕ} {C A P Z : ℝ} (hC : 0 < C) (hA : 1 ≤ A) (hP : 1 ≤ P)
    (hZ : 1 ≤ Z) : ∃ g : ℕ,
      C * P * Z ^ 6 * ((3 : ℝ) ^ g)⁻¹ ^ 3 ≤ (2 * A)⁻¹ ∧
      C * P * Z ^ 4 * ((3 : ℝ) ^ g) ^ (2 * d) ≤
        C * (3 * (1 + 2 * C * A)) ^ (2 * d) * Z ^ (4 * d + 4) * P ^ (2 * d + 1) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 2 * C * A := ⟨_, rfl⟩
  rw [← hM]
  have hCA : 0 < C * A := mul_pos hC hA0
  have hM1 : 1 ≤ M := by linarith
  have hT : 1 ≤ Z ^ 2 * M * P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hZ) hM1) hP
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hT (by norm_num : (1 : ℝ) < 3)
  refine ⟨n + 1, ?_, ?_⟩
  · have h1 : (Z ^ 2 * M * P) ^ 3 ≤ ((3 : ℝ) ^ (n + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hn2.le 3
    have h2 : 2 * A * C * P ≤ M ^ 3 * P ^ 3 := by
      have h3 : M ≤ M ^ 3 := le_self_pow₀ hM1 (by norm_num)
      have h4 : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
      exact mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    calc C * P * Z ^ 6 * (2 * A) = Z ^ 6 * (2 * A * C * P) := by ring
      _ ≤ Z ^ 6 * (M ^ 3 * P ^ 3) := by gcongr
      _ = (Z ^ 2 * M * P) ^ 3 := by ring
      _ ≤ _ := h1
  · have h1 : (3 : ℝ) ^ (n + 1) ≤ 3 * (Z ^ 2 * M * P) := by
      rw [pow_succ]
      linarith
    calc C * P * Z ^ 4 * ((3 : ℝ) ^ (n + 1)) ^ (2 * d)
        ≤ C * P * Z ^ 4 * (3 * (Z ^ 2 * M * P)) ^ (2 * d) := by gcongr
      _ = _ := by
        rw [show 3 * (Z ^ 2 * M * P) = 3 * M * Z ^ 2 * P by ring, mul_pow, mul_pow _ (Z ^ 2),
          ← pow_mul]
        ring

/-- The bound for the energy integral. -/
private theorem exists_energy_integral_le (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) u 0 → ∀ r : ℝ,
        ν * ∫ p in cube x (i - 2), vecNormSq (u.grad p) ≤ C * Z ^ (4 * d + 4) *
          (σ * (((3 : ℝ) ^ (-i)) ^ 2 * (((3 : ℝ) ^ i) ^ d)⁻¹ *
            (∫ p in cube x i, |u.toFun p - r|) ^ 2)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exists_energy_step d hd
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (3 ^ (2 * d + 3)) ^ (2 * d + 1) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨2 * (C * (3 * (1 + 2 * C * A)) ^ (2 * d) * A ^ 3), by positivity,
    fun x i a ha ν hν hs H hH σ Z hσ hZ u hu r ↦ ?_⟩
  have hE0 := homogErrorS_nonneg (s := 1 / 32) (by norm_num) 1 x i (fun p ↦ a p - H) σ
  have hZ1 : 1 ≤ Z := by linarith
  set X := σ * (((3 : ℝ) ^ (-i)) ^ 2 * (((3 : ℝ) ^ i) ^ d)⁻¹ *
    (∫ p in cube x i, |u.toFun p - r|) ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos three_pos i
  -- the radii
  set ρ : ℕ → ℝ := fun n ↦ (3 : ℝ) ^ i / 6 - 3 ^ (i - 2 - n) with hρ
  have hρs (n : ℕ) : ρ n + 2 * (3 : ℝ) ^ (i - (n + 3 : ℕ)) = ρ (n + 1) := by
    have h1 : (3 : ℝ) ^ (i - 2 - n) = 3 * 3 ^ (i - (n + 3 : ℕ)) := by
      rw [← zpow_one_add₀ (by norm_num)]
      congr 1
      push_cast
      ring
    have h2 : i - 2 - ((n + 1 : ℕ) : ℤ) = i - (n + 3 : ℕ) := by push_cast; ring
    simp only [hρ]
    rw [h1, h2]
    ring
  have hρ6 (n : ℕ) : ρ n ≤ (3 : ℝ) ^ i / 6 := sub_le_self _ (zpow_nonneg three_pos.le _)
  have hρ0 : ρ 0 = (3 : ℝ) ^ (i - 2) / 2 := by
    simp only [hρ, Nat.cast_zero, sub_zero]
    rw [zpow_sub₀ (by norm_num), show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
    ring
  have hball (n : ℕ) : Metric.ball x (ρ n) ⊆ cube x i := by
    rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball (by linarith [hρ6 n])
  have hgr := TwoLevel.twoCD_integrable_vecNormSq_grad u
  -- the iteration
  have h := absorb (φ := fun n ↦ ν * ∫ p in Metric.ball x (ρ n), vecNormSq (u.grad p)) (A := A)
    (D := C * (3 * (1 + 2 * C * A)) ^ (2 * d) * Z ^ (4 * d + 4) * A ^ 3 * X)
    (Φ := ν * ∫ p in cube x i, vecNormSq (u.grad p)) hA1 (by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (setIntegral_mono_set hgr
      (.of_forall fun p ↦ vecNormSq_nonneg _) (hball n).eventuallyLE) hν.le) fun n ↦ by
    obtain ⟨g, hg1, hg2⟩ := exists_depth (d := d) (P := 3 ^ ((2 * d + 3) * (n + 3))) hC hA1
      (one_le_pow₀ (by norm_num)) hZ1
    have h1 := HC x i a ha ν hν hs H hH σ Z hσ hZ u hu (n + 3) g (ρ n) r
      (by rw [hρs]; linarith [hρ6 (n + 1)])
    rw [hρs, ← hX] at h1
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right hg1
      (mul_nonneg hν.le (integral_nonneg fun _ ↦ vecNormSq_nonneg _)))
      ((mul_le_mul_of_nonneg_right hg2 hX0).trans_eq ?_))
    have hP : ((3 : ℝ) ^ ((2 * d + 3) * (n + 3))) ^ (2 * d + 1) = A ^ 3 * A ^ n := by
      rw [hA, ← pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hP]
    ring
  simp only [hρ0, ← Dimension.cube_eq_ball] at h
  exact h.trans_eq (by ring)

/-- **Lemma 7.4(a)**: the Caccioppoli inequality in `L¹`. The matrix `H` is any skew constant, so
that the error is that of the recentred coefficient field. -/
theorem caccioppoli_oscillationOne (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) u 0 →
        ν * volumeAverage (cube x (i - 2)) (fun p ↦ vecNormSq (u.grad p)) ≤
          C * Z ^ (4 * d + 4) * σ * oscillationOne (cube x i) i u.toFun ^ 2 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exists_energy_integral_le d hd
  refine ⟨9 ^ d * C, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu ↦ ?_⟩
  have h := HC x i a ha ν hν hs H hH σ Z hσ hZ u hu (volumeAverage (cube x i) u.toFun)
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos three_pos i
  have e : oscillationOne (cube x i) i u.toFun = (3 : ℝ) ^ (-i) * ((((3 : ℝ) ^ i) ^ d)⁻¹ *
      ∫ p in cube x i, |u.toFun p - volumeAverage (cube x i) u.toFun|) := by
    rw [oscillationOne, volumeAverage.eq_1 _ fun p ↦ |u.toFun p - volumeAverage (cube x i) u.toFun|,
      TwoLevel.chain_volume_cube]
  have e2 : (3 : ℝ) ^ (i - 2) = 3 ^ i / 9 := by
    rw [zpow_sub₀ (by norm_num), show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
  rw [e, volumeAverage, TwoLevel.chain_volume_cube, e2]
  set J := ∫ p in cube x i, |u.toFun p - volumeAverage (cube x i) u.toFun|
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (((3 : ℝ) ^ i / 9) ^ d)⁻¹)
  refine (by ring : _ = _).trans_le (h4.trans_eq ?_)
  rw [div_pow, inv_div, mul_pow, mul_pow]
  field_simp

end ScalarMultifractal.Levels.LOne
