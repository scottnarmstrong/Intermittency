module

public import AnomalousScaling.Prelim.Defs.Error
public import IntermittentField.Local.Base.Comparison
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import IntermittentField.Exponents.Projections.Coefficients

/-! # The energy of a small cube by the projections on its neighbourhood (Section 14.2, Step 2b)

Source: `sections/14b-one.tex:286-290`, before (e.dif0.split). On `W = x + □_i` let `B_n` be the mean over the
cubes of `W` of depth `n` of `|(∇u)_{Q'}|²`. For a solution `u` on `W` and a cube `J = y + □_{i-2}` near the
centre of `W`, the energy density of `u` on `J` is at most `C Z⁴ σ ∑_{n ≤ T} 3^{-n} B_n`, plus
`C 3^{-T/2} Z⁶` times the energy density on `W`, for every depth `T`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn volumeAverage_sq_nonneg normalizedL2On)
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

/-- The mean of `|(F)_{Q'}|²` over the cubes `Q'` of depth `n` of the grid of `x + □_i`. -/
@[expose] noncomputable def depthEnergy (x : Vec d) (i : ℤ) (F : Vec d → Vec d) (n : ℕ) : ℝ≥0∞ :=
  (∑ᶠ z ∈ cellIndex d (i - n) i, ENNReal.ofReal (vecNormSq (volumeAverageVec
      (rotCube 1 (x + (3 : ℝ) ^ (i - n) • fun j ↦ (z j : ℝ)) (i - n)) F))) /
    (cellIndex d (i - n) i).ncard

private theorem besov_sq (s : ℝ) (x : Vec d) (i : ℤ) (F : Vec d → Vec d) :
    besovNegSeminorm s 1 x i F ^ 2 =
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((i - n : ℤ) : ℝ))) * depthEnergy x i F n := by
  rw [besovNegSeminorm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  rfl

private theorem weight_eq (s : ℝ) (x : Vec d) (i : ℤ) (F : Vec d → Vec d) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * i)) * besovNegSeminorm s 1 x i F ^ 2 =
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * n)) * depthEnergy x i F n := by
  rw [besov_sq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  congr 3
  push_cast
  ring

/-- **The split at the depth `T`.** -/
theorem exists_energy_le_depthEnergy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x i) a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x i), IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0 →
      ∀ y : Vec d, ‖y - x‖ ≤ (3 : ℝ) ^ i / 3 → ∀ T : ℕ,
      ENNReal.ofReal (ν * volumeAverage (rotCube 1 y (i - 2)) fun p ↦ vecNormSq (u.grad p)) ≤
        ENNReal.ofReal (C * Z ^ 4 * σ) *
          ∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) * depthEnergy x i u.grad n +
        ENNReal.ofReal (C * Z ^ 6 * (3 : ℝ) ^ (-(T : ℝ) / 2)) *
          ENNReal.ofReal (ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)) := by
  obtain ⟨K, hK, HK⟩ := IntermittentField.exproj_cacc (d := d)
  obtain ⟨B, hB, HB⟩ := IntermittentField.exproj_besov (d := d)
  obtain ⟨O, hO, HO⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  set c := K * (O * (1 / 2 : ℝ)⁻¹) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c + c * B, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu y hy T ↦ ?_⟩
  have h1 := HK x i a ha ν hν hs H hH σ Z hσ hZ u hu y hy
  have h2 := HB x i a ha ν hν hs H hH σ Z hσ hZ u hu
  have h3 := HO 1 (one_mem _) x i (1 / 2) (by norm_num) (by norm_num) u
  set E := ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p) with hE
  set D := depthEnergy x i u.grad
  have hosc0 : 0 ≤ cubeOscillation (rotCube 1 x i) i u.toFun :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- the oscillation by the seminorm of order `1/2`
  have h4 : ENNReal.ofReal (cubeOscillation (rotCube 1 x i) i u.toFun ^ 2) ≤
      ENNReal.ofReal ((O * (1 / 2 : ℝ)⁻¹) ^ 2) *
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) * D n := by
    have e := weight_eq (1 / 2) x i u.grad
    have e' : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * (1 / 2 : ℝ)) * n)) * D n =
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) * D n := by
      refine tsum_congr fun n ↦ ?_
      norm_num
    rw [← e', ← e, ENNReal.ofReal_pow hosc0]
    refine (pow_le_pow_left' h3 2).trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_mul_natCast (by norm_num), show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc]
    congr 4
    push_cast
    ring
  -- the tail by the seminorm of order `1/4`
  have h5 : ENNReal.ofReal σ * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((n + (T + 1) : ℕ) : ℝ))) *
      D (n + (T + 1)) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(T : ℝ) / 2)) * ENNReal.ofReal (B * Z ^ 2 * E) := by
    have e := weight_eq (1 / 4) x i u.grad
    have h6 : ENNReal.ofReal σ * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * (1 / 4 : ℝ)) * n)) * D n ≤
        ENNReal.ofReal (B * Z ^ 2 * E) := by
      rw [← e, mul_left_comm, show -(2 * (1 / 4 : ℝ)) = -(1 / 2) by norm_num]
      exact (mul_le_mul' le_rfl le_self_add).trans h2
    refine le_trans ?_ (mul_le_mul' le_rfl h6)
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [← Summable.sum_add_tsum_nat_add' (k := T + 1) (f := fun n : ℕ ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-(2 * (1 / 4 : ℝ)) * n)) * D n) ENNReal.summable]
    refine le_trans ?_ (mul_le_mul' le_rfl le_add_self)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)) le_rfl
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hZ0 : 0 ≤ Z := zero_le_one.trans ((le_add_of_nonneg_right (homogErrorS_nonneg (by norm_num) _ _ _ _ _)).trans hZ)
  have hE0 : 0 ≤ E := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl h4).trans ?_
  rw [← Summable.sum_add_tsum_nat_add' (k := T + 1) ENNReal.summable, ← mul_assoc, mul_add]
  refine add_le_add (mul_le_mul' ?_ le_rfl) ?_
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ c * B * (Z ^ 4 * σ) := by positivity
    calc _ = c * (Z ^ 4 * σ) := by rw [hc]; ring
      _ ≤ _ := by linarith
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * Z ^ 4), mul_right_comm _ (ENNReal.ofReal σ),
      mul_assoc]
    refine (mul_le_mul' le_rfl h5).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ c * (Z ^ 6 * (3 : ℝ) ^ (-(T : ℝ) / 2) * E) := by positivity
    calc _ = c * B * (Z ^ 6 * (3 : ℝ) ^ (-(T : ℝ) / 2) * E) := by rw [hc]; ring
      _ ≤ _ := by linarith

end ScalarMultifractal.One.Diff.Moments
