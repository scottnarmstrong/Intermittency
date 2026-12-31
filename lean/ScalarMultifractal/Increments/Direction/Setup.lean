module

public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Increments.Direction.Law
import AnomalousScaling.Common.Range.Arithmetic
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import ScalarMultifractal.Increments.Direction.DominantSlope

/-! # The parameters and the geometry of the window

`sections/11-increments.tex:44-52` (Steps 1 and 2 of the proof of Proposition 11.2): the smallness of `γ`, and
the dominant slope for the averages of a centred window. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency

namespace ScalarMultifractal

variable {d : ℕ}

/-- The smallness of `γ` in terms of the length `h` of the blocks. -/
theorem exists_window_threshold (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ) (H₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      H₀ ≤ blockLength κ γ ∧ 0 < blockLength κ γ ∧
      Real.exp (-(Real.log 2 * γ ^ (-3 / 4 : ℝ))) ≤ η ∧
      4 * (qiwinlowA_density d)⁻¹ * (3 : ℝ) ^ (-((d : ℤ) * blockLength κ γ)) ≤ η ∧
      ∀ L K : ℤ, 2 ≤ K → L - K * blockLength κ γ ≤ L - 5 ∧
        40 * qiwinlowA_radius d ≤ 3 ^ (L - 5 - (L - K * blockLength κ γ)).toNat := by
  have hρ := qiwinlowA_density_pos d
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (40 * qiwinlowA_radius d) (show 1 < 3 by norm_num)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (4 * (qiwinlowA_density d)⁻¹ / η) (show (1 : ℝ) < 3 by norm_num)
  have hlog : 0 < 1 + |Real.log η| := by positivity
  obtain ⟨γ₀, hγ₀, -, H⟩ := Range.exists_block_length_threshold hκ (max H₀ (a + b + 5)) (a := 3 / 4)
    (by norm_num) 0 (div_pos (Real.log_pos one_lt_two) hlog)
  refine ⟨γ₀, hγ₀, fun γ hγ hle ↦ ?_⟩
  have hnn : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnn
  obtain ⟨hlarge, hpow⟩ := H γ hγ hle m hm.symm
  rw [Real.rpow_zero, mul_one] at hpow
  have hnat : a + b + 5 ≤ m := by exact_mod_cast (le_max_right _ _).trans hlarge
  rw [hm]
  refine ⟨by exact_mod_cast (le_max_left _ _).trans hlarge, by omega, ?_, ?_, fun L K hK ↦ ?_⟩
  · refine (Real.le_log_iff_exp_le hη).1 ?_
    have h : 1 + |Real.log η| ≤ Real.log 2 * γ ^ (-3 / 4 : ℝ) := by
      rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring, Real.rpow_neg hγ.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hγ _), mul_comm]
      exact (le_div_iff₀ hlog).1 hpow
    linarith only [h, neg_le_abs (Real.log η)]
  · have h : (3 : ℝ) ^ b ≤ (3 : ℝ) ^ ((d : ℤ) * (m : ℤ)) := by
      rw [← Nat.cast_mul, zpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    rw [zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm η]
    exact (div_le_iff₀ hη).1 (hb.le.trans h)
  · have h : 2 * (m : ℤ) ≤ K * m := mul_le_mul_of_nonneg_right hK (by omega)
    exact ⟨by omega, ha.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- The averages of a centred window, in terms of the matrices of its cells. -/
theorem dirCellMoment_centred [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hl : n + 2 ≤ l) (p : ℝ) (e ζ : Vec d)
    (ω : ℤ → ShellField d) : dirCellMoment hν l 0 n p (cellIndex d n (l - 2)) e ζ ω =
      cellAvg (cellIndex d n (l - 2)) fun y ↦
        |vecDot e (matVecMul (cellMatrix hν hl (z := 0) (z' := y) (by simp) ω) ζ)| ^ p := by
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  unfold dirCellMoment
  congr 1
  funext y
  rw [← cubeMatrix_eq_cellMatrix, h0]

/-- **The dominant slope of the local window**, for the averages over the cells of the centred window. -/
theorem exists_slope_dirCellMoment [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n k : ℤ} (hn : n + 2 ≤ k + 2)
    {p : ℝ} (hp : 2 ≤ p) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    (hT : 0 < (structureFn M e' p (k + 2) n hn).toReal) :
    ∃ f : Vec d, vecNorm f = 1 ∧ ∀ (ζ : Vec d) {a : ℝ}, 0 ≤ a → a ≤ |vecDot f ζ| →
      ((d : ℝ)⁻¹ * a) ^ p * (structureFn M e' p (k + 2) n hn).toReal ≤
        ∫ ω, dirCellMoment M.nu_pos (k + 2) 0 n p (cellIndex d n k) e ζ ω ∂M.P.toMeasure := by
  obtain ⟨f, hf, H⟩ := dominant_slope d hd cstar hcstar γ M hM hR n (k + 2) hn p hp e e' he he'
    (ENNReal.toReal_pos_iff.1 hT).1 (ENNReal.toReal_pos_iff.1 hT).2
  refine ⟨f, hf, fun ζ a ha hle ↦ ?_⟩
  have h := (H ζ).2
  simp only [← dirCellMoment_centred] at h
  rw [add_sub_cancel_right] at h
  have hp0 : 0 < p := by linarith only [hp]
  have hI : 0 ≤ ∫ ω, dirCellMoment M.nu_pos (k + 2) 0 n p (cellIndex d n k) e ζ ω ∂M.P.toMeasure :=
    integral_nonneg fun _ ↦ dirCellMoment_nonneg _ _ _ _ _ _ _ _ _
  rw [← Real.rpow_le_rpow_iff (by positivity) hI (show 0 < 1 / p by positivity),
    Real.mul_rpow (by positivity) hT.le, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne',
    Real.rpow_one]
  refine le_trans ?_ h
  gcongr

end ScalarMultifractal
