module

public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Crossover.Columns.Moments
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Prelim.Pullback.Haar
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.log_structureFn_sub_height_le
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import QuenchedIntermittency.Common.Rates.PowerMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short-depth and doubled-order bounds for the second moment

`sections/03-moments.tex:154–158` (Theorem 5.6, Step 1). The doubled-order first-moment bound also
applies at arbitrary depth.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- Jensen on the fine cells and the directional moment comparison bound the
second moment by the first moment at twice the order. The latter has the stated
height bound, and for depths below four blocks the second moment is bounded
by the square of the structure function up to a factor exponential in the order. -/
theorem qisecond_twop_and_small_depth_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c K C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ K ∧ 1 ≤ C ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ, 0 < γflat ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hl : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          (∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure) ∧
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure) ≤
          ENNReal.ofReal ((d : ℝ) ^ p * Real.exp
            (2 * K * p * Real.sqrt γ + 3 / 2 * growthExponent d (2 * p) *
              (γ * ((m : ℝ) - n) * Real.log 3))) ∧
        (m - n < 4 * blockLength κ γ →
          (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C ^ p) * structureFn M e' p m n hl ^ 2) := by
  obtain ⟨chat, γhat, K, H, hchat, hchat₁, hγhat, -, hK, hH, hIF⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γlo, hγlo, hlo⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  let c := chat / 2
  let D : ℝ := d
  let B := Real.exp (2 * K + 6 * Real.log 3)
  let C := (D * B) * (4 / 3 : ℝ) ^ (2 : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₂ : c ≤ 1 / 2 := by dsimp [c]; linarith only [hchat₁]
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d by omega)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hDB : 1 ≤ D * B := one_le_mul_of_one_le_of_one_le hD hB
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hDB (by norm_num)
  refine ⟨c, K, C, hc, hc₂.trans (by norm_num), hK, hC, fun R hR ↦ ?_⟩
  obtain ⟨δ, hδ, -, Hδ⟩ :=
    Range.exists_block_length_threshold hκ.1 (H * (1 + R)) zero_lt_one 0 zero_lt_one
  refine ⟨min γhat (min δ γlo), lt_min hγhat (lt_min hδ hγlo.1), ?_⟩
  intro γ hγ hγmax M hM hrot p hp hpmax n hmol m hl e' ξ he' hξ
  let := neZero_of_model M
  let h := blockLength κ γ
  have hnat : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hgeom : H * (1 + R) ≤ (h : ℝ) := by
    have H' := (Hδ γ hγ (hγmax.trans ((min_le_right ..).trans (min_le_left ..))) h.toNat
      (Int.toNat_of_nonneg hnat)).1
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hnat] at H'
  have hh : (1 : ℝ) ≤ h := (one_le_mul_of_one_le_of_one_le hH (by linarith)).trans hgeom
  have hR' : molecularRatio M.nu γ cstar (n + 2) ≤ R := hmol.trans (div_le_self hR hh)
  have hp₀ : 0 ≤ p := by linarith
  have hp₂ : 2 ≤ 2 * p := by linarith
  have hp₂max : 2 * p ≤ chat * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ 2 * (c * (γ * h) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpmax (by norm_num)
      _ = _ := by dsimp only [c]; ring
  have hJensen :
      (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
        ∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure := by
    apply lintegral_mono
    intro ω
    change ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ≤
      ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω)
    rw [← ENNReal.ofReal_pow]
    · apply ENNReal.ofReal_le_ofReal
      unfold spatialAvg
      have hJ := Common.qicommon_cellAvg_rpow_le (cellIndex d n (m - 2))
        (fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ))
        (fun _ ↦ vecNorm_nonneg _) (show 0 < p by linarith) (show p ≤ 2 * p by linarith)
      rw [mul_div_cancel_right₀ _ (show p ≠ 0 by linarith), Real.rpow_two] at hJ
      exact hJ
    · unfold spatialAvg cellAvg
      exact div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  let X := ∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure
  let S := structureFn M e' (2 * p) m n hl
  have hdirs := (columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hp₂ ξ hξ).2.1
  have htrans := (columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hp₂ e' he').2.2.1
  dsimp only at hdirs htrans
  have heq (ω : ℤ → ShellField d) :
      spatialAvg M (2 * p) m n hl ξ ω =
        cellAvg (cellIndex d n (m - 2)) (fun y ↦
          vecNorm (matVecMul (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ξ) ^ (2 * p)) := by
    unfold spatialAvg
    congr 1
    funext y
    have he := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y.1) (by simp) ω
    rw [TwoLevel.latticePt_zero] at he
    rw [he]
  have hPosD : 0 < D := by linarith
  have hcancel : ENNReal.ofReal (D ^ p) * ENNReal.ofReal (D ^ (-(2 * p) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hPosD.le _), ← Real.rpow_add hPosD,
      show p + -(2 * p) / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have hX : X ≤ ENNReal.ofReal (D ^ p) * S := by
    simp_rw [← heq] at hdirs
    exact hdirs.trans (by
      have h' := mul_le_mul' (le_refl (ENNReal.ofReal (D ^ p))) htrans
      simpa only [← mul_assoc, hcancel, one_mul, D, S] using h')
  have hS := (hIF R hR γ hγ (hγmax.trans (min_le_left ..)) hgeom M hM hrot n hR'
    (2 * p) hp₂ hp₂max e' he' m hl).2.2.2
  let A := growthExponent d (2 * p)
  let L := Real.log 3
  have hA : 0 ≤ A := by dsimp [A, growthExponent]; positivity
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  let E := 2 * K * p * Real.sqrt γ + 3 / 2 * A * (γ * ((m : ℝ) - n) * L)
  have hE : K * (2 * p) * Real.sqrt γ + 3 / 2 * A * height M.nu γ cstar m n ≤ E := by
    calc
      _ ≤ K * (2 * p) * Real.sqrt γ + 3 / 2 * A * (γ * ((m : ℝ) - n) * L) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (height_le_mul_sub M.nu hγ hcstar.1 hl)
          (mul_nonneg (by norm_num) hA))
      _ = E := by dsimp only [E]; ring
  have hExp : X ≤ ENNReal.ofReal (D ^ p * Real.exp E) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hPosD.le _)]
    exact hX.trans (mul_le_mul' le_rfl (hS.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hE))))
  refine ⟨hJensen, hExp, fun hdepth ↦ ?_⟩
  obtain ⟨hsmall, hcsmall, hroot⟩ :=
    PathMoments.ljmpar_order_consequences hc.le hc₂ hγ hh hp₀ hpmax
  have hAmax : A ≤ p ^ 2 := by
    calc
      A ≤ (2 * p) ^ 2 / 4 := PathMoments.ljmpar_growthExponent_le d hp₂
      _ = p ^ 2 := by ring
  have hspan : (m : ℝ) - n ≤ 4 * (h : ℝ) := by
    have H' : (m : ℝ) ≤ (n + 4 * h : ℤ) := by exact_mod_cast (show m ≤ n + 4 * h by omega)
    push_cast at H'
    linarith
  have hClock : A * (γ * ((m : ℝ) - n) * L) ≤ L := by
    have hml : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ m by omega))
    calc
      _ ≤ p ^ 2 * (γ * (4 * (h : ℝ)) * L) := by gcongr
      _ = (4 * (γ * p ^ 2 * h)) * L := by ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right (by linarith) hL
      _ = L := one_mul _
  have hRoot : 2 * K * p * Real.sqrt γ ≤ 2 * K * p := by
    calc
      _ = 2 * K * (p * Real.sqrt γ) := by ring
      _ ≤ 2 * K * 1 := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hp (zero_le_one.trans hK)]
  have hEsmall : E ≤ (2 * K + 6 * L) * p := by
    have h := mul_le_mul_of_nonneg_right (show 3 / 2 ≤ 6 * p by linarith) hL
    dsimp only [E]
    linarith only [hRoot, mul_le_mul_of_nonneg_left hClock (by norm_num : 0 ≤ (3 / 2 : ℝ)), h]
  have hXB : X ≤ ENNReal.ofReal ((D * B) ^ p) := by
    refine hExp.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow hPosD.le (zero_le_one.trans hB), show B ^ p = Real.exp ((2 * K + 6 * L) * p) by
      dsimp [B, L]; rw [← Real.exp_mul]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEsmall) (Real.rpow_nonneg hPosD.le _)
  have hlow := hlo hγ (hγmax.trans ((min_le_right ..).trans (min_le_right ..)))
    M hM hrot hl he' he' hp
  rw [structureFunction_eq_cellAvg_of_pos M hrot hl he' he' (zero_lt_one.trans_le hp)] at hlow
  have hpow : ((3 / 4 : ℝ) ^ p) ^ (2 : ℕ) = ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ p := by
    rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ p), ← Real.rpow_mul (by norm_num : 0 ≤ (3 / 4 : ℝ)),
      ← Real.rpow_natCast (3 / 4 : ℝ), ← Real.rpow_mul (by norm_num : 0 ≤ (3 / 4 : ℝ))]
    congr 1
    ring
  have hscale : ENNReal.ofReal (C ^ p) * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ^ 2 =
      ENNReal.ofReal ((D * B) ^ p) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow,
      ← Real.mul_rpow (by positivity : 0 ≤ C) (by positivity : 0 ≤ ((3 / 4 : ℝ) ^ (2 : ℕ)))]
    congr 2
    dsimp only [C]
    ring
  exact hJensen.trans (hXB.trans (hscale.ge.trans (mul_le_mul' le_rfl (pow_le_pow_left' hlow 2))))

/-- Jensen on the fine cells and the directional moment comparison bound the
second moment by the first moment at twice the order. The latter has the stated
height bound, and for depths below four blocks the second moment is bounded
by the square of the structure function up to a factor exponential in the order. -/
theorem qisecond_twop_and_small_depth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c K C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ K ∧ 1 ≤ C ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ, 0 < γflat ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hl : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          (∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure) ∧
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M (2 * p) m n hl ξ ω) ∂M.P.toMeasure) ≤
          ENNReal.ofReal ((d : ℝ) ^ p * Real.exp
            (2 * K * p * Real.sqrt γ + 3 / 2 * growthExponent d (2 * p) *
              (γ * ((m : ℝ) - n) * Real.log 3))) ∧
        (m - n < 4 * blockLength κ γ →
          (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hl ξ ω) ^ 2 ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C ^ p) * structureFn M e' p m n hl ^ 2) := by
  obtain ⟨c, K, C, hc, hc', hK, hC, H⟩ := qisecond_twop_and_small_depth_of_one_le d hd cstar hcstar κ hκ
  refine ⟨c, K, C, hc, hc', hK, hC, fun R hR ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H R hR
  exact ⟨γ₀, hγ₀, fun γ hγ hγmax M hM hrot p hp ↦ H γ hγ hγmax M hM hrot p (one_le_two.trans hp)⟩

end QuenchedIntermittency
