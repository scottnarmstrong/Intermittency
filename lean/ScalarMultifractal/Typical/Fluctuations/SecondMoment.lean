module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Frozen.moments_order_one
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Trace

/-! # The second moment of the matrices at zero viscosity (Proposition 10.11, Step 2)

Source: `sections/10b-heights.tex:139`, `E ⨍_Q |𝔹_Q|_F^2 = ∑_a 𝒮^0_2(N) ≤ C e^{2 H}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

/-- The Frobenius norm is the sum over the rows. -/
private theorem frobNorm_sq_eq_rows {d : ℕ} (A : Mat d) :
    MatrixChaos.frobNorm A ^ 2 =
      ∑ a : Fin d, vecNorm (matVecMul (matTranspose A) (Height.coordDirection a).1) ^ (2 : ℝ) := by
  rw [MatrixChaos.frobNorm_sq_eq_sum_entries]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.rpow_two, vecNorm_sq_eq_vecNormSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : matVecMul (matTranspose A) (Height.coordDirection a).1 j = A a j := by
    simp [matVecMul, matTranspose, Height.coordDirection, Pi.single_apply]
  rw [this, sq]

/-- **The second moment at zero viscosity** is at most `C e^{2 H}`. -/
theorem exists_inviscid_frob_sq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
          MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ 2)
            ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.exp (2 * (((N : ℝ) - 2) * γ * Real.log 3))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, Hs, γ₁, hc, hC, hHs, hγ₁, -, H1, -⟩ := moments_order_one d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hγ₂', H2⟩ := Height.exists_threshold hκ.1 (max 1 C) 2 hc
  refine ⟨d * Real.exp (2 * C), min γ₁ γ₂, by positivity, by positivity,
    fun γ hγ hle M hM hrot N hN ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, -, hord⟩ := H2 γ hγ hle.2
  set h : ℝ := (blockLength κ γ : ℝ)
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hhC : C ≤ h := (le_max_right _ _).trans hh
  set H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3 with hH
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := sub_nonneg.2 (by exact_mod_cast hN)
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hA2 : growthExponent d 2 = 1 := by unfold growthExponent; field_simp; ring
  have key (a : Fin d) :=
    (H1 γ hγ hle.1 M hM hrot 2 (by norm_num) hord _ (Height.coordDirection a).2).2 N (by omega)
  have hb (a : Fin d) : inviscidStructureFn M (Height.coordDirection a).1 2 N (by omega) ≤
    ENNReal.ofReal (Real.exp (2 * C + 2 * H)) := by
    obtain ⟨-, h0, ht, hlog⟩ := key a
    rw [← ENNReal.ofReal_toReal ht.ne]
    refine ENNReal.ofReal_le_ofReal
      ((Real.log_le_iff_le_exp (ENNReal.toReal_pos h0.ne' ht.ne)).1 ?_)
    rw [hA2, abs_le] at hlog
    have h1 : C * 2 * Real.sqrt γ ≤ 2 * C := by
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by linarith [hle.2] : γ ≤ 1)) hC.le
      linarith
    have h2 : C * h⁻¹ * γ * 1 * (((N : ℤ) : ℝ) - 2) ≤ H := by
      have h3 : C * h⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ hhC (by linarith)
      have h4 : 0 ≤ ((N : ℝ) - 2) * γ := by positivity
      calc _ = C * h⁻¹ * (((N : ℝ) - 2) * γ) := by push_cast; ring
        _ ≤ 1 * (((N : ℝ) - 2) * γ) := mul_le_mul_of_nonneg_right h3 h4
        _ ≤ ((N : ℝ) - 2) * γ * Real.log 3 := by rw [one_mul]; exact le_mul_of_one_le_right h4 hl3
    have h5 : γ * 1 * (((N : ℤ) : ℝ) - 2) * Real.log 3 = H := by rw [hH]; push_cast; ring
    rw [h5] at hlog
    linarith [hlog.2]
  have hfin := (finite_cellIndex d (-(N : ℤ)) (-2)).fintype
  calc _ = ∫⁻ ω, ∑ a : Fin d, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
         vecNorm (matVecMul (matTranspose
        (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) (Height.coordDirection a).1) ^
          (2 : ℝ)) ∂M.P.toMeasure := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ ?_]
        · congr 1
          simp only [crvar2_cellAvg_eq, frobNorm_sq_eq_rows, ← Finset.mul_sum]
          rw [Finset.sum_comm]
        · rw [crvar2_cellAvg_eq]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    _ = ∑ a : Fin d, inviscidStructureFn M (Height.coordDirection a).1 2 N (by omega) :=
        lintegral_finsetSum' _ fun a _ ↦ (key a).1
    _ ≤ d * ENNReal.ofReal (Real.exp (2 * C + 2 * H)) :=
        (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hb a).trans_eq
          (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Real.exp_add]
        congr 1
        ring

end ScalarMultifractal.Typical.Fluctuations
