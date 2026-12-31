module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.PathMoments.LowerGradient.Cells

import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.PathMoments.LowerGradient.Moments

/-!
# The cells at the boundary

`sections/12-paths.tex:24-28`. The cells whose cube `Q_{n+1}` leaves `□_{m-2}` are a fraction `C 3^{-N}` of all cells.
By the Cauchy--Schwarz inequality and the bound `C 3^{N/2}` of the column moment of order `2p`, they contribute a
bounded amount to the column moment of order `p`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

/-- **The boundary cells contribute `O(1)`.** -/
theorem exists_columnMoment_le_interior_add (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∃ C : ℝ, 0 < C ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
    molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ljlowB_columnMoment M p m n Set.univ ξ ≤
        ljlowB_columnMoment M p m n (ljlowB_interiorCells d n m) ξ + ENNReal.ofReal C := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨cr, γ₁, Crow, Hs, hcr, -, hγ₁, -, hCrow, hHs, H⟩ := ljlowB_columns d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, HT⟩ := exconv_blockLength_threshold hκ.1 (Hs * (1 + 1) + Crow) one_pos
  refine ⟨min (cr / 2) (1 / 3), min γ₁ γ₂, by positivity, lt_min hγ₁ hγ₂, fun γ hγ hle p hp hpc ↦ ?_⟩
  obtain ⟨hh, -⟩ := HT γ hγ (hle.trans (min_le_right _ _))
  set h : ℝ := (blockLength κ γ : ℝ) with hhd
  have hh1 : 1 ≤ h := by nlinarith only [hh, hHs, hCrow]
  have hh0 : 0 < h := one_pos.trans_le hh1
  have hx0 : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have hp2 : γ * p ^ 2 ≤ 1 / 9 := by
    have h1 : p ≤ 1 / 3 * (γ * h) ^ (-(1 / 2 : ℝ)) :=
      hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le)
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : ((γ * h) ^ (-(1 / 2 : ℝ))) ^ 2 = (γ * h)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
      norm_num
    rw [mul_pow, h3, mul_inv] at h2
    have h4 : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh1
    calc γ * p ^ 2 ≤ γ * ((1 / 3) ^ 2 * (γ⁻¹ * h⁻¹)) := mul_le_mul_of_nonneg_left h2 hγ.le
      _ = 1 / 9 * h⁻¹ := by field_simp; norm_num
      _ ≤ 1 / 9 := by linarith
  set K : ℝ := (d : ℝ) ^ (2 * p / 2) * Real.exp (Crow * (2 * p) * Real.sqrt γ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(18 * d * K) ^ (1 / 2 : ℝ), by positivity, fun M hM hRot m n hnm hϱ ξ hξ ↦ ?_⟩
  set N : ℝ := (m : ℝ) - n with hN
  have hN0 : 0 ≤ N := by
    have : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
    rw [hN]; linarith
  have h1 := ljlowB_columnMoment_le_add M hnm (ljlowB_interiorCells d n m) (p := 2 * p) (by positivity)
    (ljlowB_ncard_diff_interiorCells_le hnm) one_lt_two (Measure.dirac ξ)
  rw [show 2 * p * (1 - 1 / 2) = p by ring] at h1
  simp only [lintegral_dirac] at h1
  have h2 := (H 1 zero_le_one γ hγ (hle.trans (min_le_left _ _)) (by linarith) M hM hRot n hϱ (2 * p) (by linarith)
    (by
      have := hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le)
      linarith) m hnm (Measure.dirac ξ) (by
        rw [ae_dirac_eq]; exact hξ)).2
  rw [lintegral_dirac] at h2
  refine h1.trans (add_le_add le_rfl ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_))
  set Hh := height M.nu γ cstar m n
  have hH0 : 0 ≤ Hh := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hH1 : Hh ≤ γ * N * Real.log 3 := height_le_mul_sub _ hγ hcstar.1 hnm
  have hA0 : 0 ≤ growthExponent d (2 * p) := by unfold growthExponent; positivity
  have hA : growthExponent d (2 * p) ≤ p ^ 2 := by
    unfold growthExponent
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hp, mul_nonneg (mul_nonneg hd0.le (by linarith : 0 ≤ p)) (by linarith : 0 ≤ p - 1)]
  have hexp : growthExponent d (2 * p) * Hh + (Crow * (2 * p) * Real.sqrt γ +
      Crow / h * growthExponent d (2 * p) * heightError 1 Hh) ≤
      Crow * (2 * p) * Real.sqrt γ + N * Real.log 3 := by
    have e1 : heightError 1 Hh ≤ 2 * Hh := (min_le_left _ _).trans (by linarith)
    have e2 : Crow / h ≤ 1 := (div_le_one hh0).2 (by nlinarith only [hh, hHs])
    have e3 : Crow / h * growthExponent d (2 * p) * heightError 1 Hh ≤ 1 * growthExponent d (2 * p) * (2 * Hh) :=
      mul_le_mul (mul_le_mul_of_nonneg_right e2 hA0) e1 (le_min (by positivity) (by
        have : 0 ≤ Real.log (1 + 1) := Real.log_nonneg (by norm_num)
        positivity)) (by positivity)
    have e4 : growthExponent d (2 * p) * Hh ≤ p ^ 2 * (γ * N * Real.log 3) := mul_le_mul hA hH1 hH0 (by positivity)
    have e5 : p ^ 2 * (γ * N * Real.log 3) ≤ 1 / 9 * (N * Real.log 3) := by
      have := mul_le_mul_of_nonneg_right hp2 (mul_nonneg hN0 hl3.le)
      linarith
    have := mul_nonneg hN0 hl3.le
    linarith
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
  have h9 : (3 : ℝ) ^ (-((m : ℝ) - n - 2)) = 9 * (3 : ℝ) ^ (-N) := by
    rw [show -((m : ℝ) - n - 2) = 2 + -N by rw [hN]; ring, Real.rpow_add (by norm_num)]
    norm_num
  have h3N : Real.exp (N * Real.log 3) = (3 : ℝ) ^ N := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hinv : (3 : ℝ) ^ (-N) * (3 : ℝ) ^ N = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  calc _ ≤ 2 * d * (9 * (3 : ℝ) ^ (-N)) * ((d : ℝ) ^ (2 * p / 2) *
        (Real.exp (Crow * (2 * p) * Real.sqrt γ) * (3 : ℝ) ^ N)) := by
        rw [h9, ← h3N, ← Real.exp_add]
        gcongr
    _ = 18 * d * K * ((3 : ℝ) ^ (-N) * (3 : ℝ) ^ N) := by rw [hK]; ring
    _ = _ := by rw [hinv, mul_one]

end ScalarMultifractal.Paths.Rate
