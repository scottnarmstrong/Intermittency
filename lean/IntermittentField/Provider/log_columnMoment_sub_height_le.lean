module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.height

import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Frozen.structureFn_eq_structureFunction
import Mathlib.Tactic.GCongr

/-! Proof of `IntermittentField.log_columnMoment_sub_height_le`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 4.1(3), `e.cross.columns`: the columns `𝔹_Q ξ`. -/
theorem log_columnMoment_sub_height_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∃ CR : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      haveI := neZero_of_model M
      let Λ := height M.nu γ cstar m n
      let X := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ξ) ^ p)
          ∂M.P.toMeasure
      0 < X ∧ X < ⊤ ∧
        |Real.log X.toReal - growthExponent d p * Λ| ≤ C * p + CR * p ^ 2 * Λ / blockLength κ γ := by
  obtain ⟨c, γ₀, C₀, H, hc, hc₁, hγ₀, hγ₀', hC₀, hH, hgrowth⟩ :=
    IntermittentField.log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨γi, Ci, hγi, _, hCi, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd₀ : (0 : ℝ) < d := zero_lt_one.trans_le hd₁
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd₁
  let C := C₀ + Ci + Real.log (d : ℝ) / 2
  have hC : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨c, min γ₀ γi, C, H, hc, hc₁, lt_min hγ₀ hγi,
    (min_le_left _ _).trans hγ₀', hC₀.trans hC, hH, ?_⟩
  intro R hR
  refine ⟨C * (1 + R), ?_⟩
  intro γ hγ hγle hblock M hM hRot n hρ p hp hpmax ξ hξ m hm
  let := neZero_of_model M
  let h : ℝ := blockLength κ γ
  let Λ := height M.nu γ cstar m n
  let A := growthExponent d p
  let X := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ξ) ^ p)
      ∂M.P.toMeasure
  let Y := structureFn M ξ p m n hm
  let Y₀ := structureFn M ξ p (n + 2) n le_rfl
  let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
    Book.Ch02.matrixFrobeniusNorm (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ^ p)
      ∂M.P.toMeasure
  let a := (d : ℝ) ^ (-p / 2)
  change 0 < X ∧ X < ⊤ ∧
    |Real.log X.toReal - A * Λ| ≤ C * p + (C * (1 + R)) * p ^ 2 * Λ / h
  have hγle₀ : γ ≤ γ₀ := hγle.trans (min_le_left _ _)
  have hγsmall : γ ≤ 1 / 256 := hγle₀.trans hγ₀'
  have honeR : 1 ≤ 1 + R := by linarith
  have hh₁ : 1 ≤ h := hH.trans
    ((le_mul_of_one_le_right (zero_le_one.trans hH) honeR).trans hblock)
  have hh : 0 < h := zero_lt_one.trans_le hh₁
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := calc
    _ ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := hpmax
    _ ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := mul_le_of_le_one_left (by positivity) hc₁
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hγ
      (le_mul_of_one_le_right hγ.le hh₁) (by norm_num)
  have hbridge := structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγsmall⟩
    M hM hRot n ξ ξ hξ hξ p hp (n + 2) le_rfl
  obtain ⟨hbpos, hbfin, hbase⟩ := ((hinner γ hγ (hγle.trans (min_le_right _ _)) M hM hRot).2
    n ξ ξ hξ hξ).2 p hp hpγ
  rw [← hbridge] at hbpos hbfin hbase
  obtain ⟨hypos, hyfin, hg, _⟩ := hgrowth R hR γ hγ hγle₀ hblock
    M hM hRot n hρ p hp hpmax ξ hξ m hm
  change 0 < Y at hypos
  change Y < ⊤ at hyfin
  obtain ⟨hxl, hxu, hyl, hyu⟩ := columns_signedPerm_moment_bounds hd hcstar M hM hRot hm hp ξ hξ
  change ENNReal.ofReal a * Z ≤ X at hxl
  change X ≤ Z at hxu
  change ENNReal.ofReal a * Z ≤ Y at hyl
  change Y ≤ Z at hyu
  have haz : 0 < a := Real.rpow_pos_of_pos hd₀ _
  have hzpos : 0 < Z := hypos.trans_le hyu
  have hzfin : Z < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have h := hyl.trans_lt hyfin
    simp [htop, ENNReal.mul_top, (ENNReal.ofReal_pos.mpr haz).ne'] at h
  have hxpos : 0 < X :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr haz).ne' hzpos.ne').trans_le hxl
  have hxfin := hxu.trans_lt hzfin
  have hx := ENNReal.toReal_pos hxpos.ne' hxfin.ne
  have hy := ENNReal.toReal_pos hypos.ne' hyfin.ne
  have hz := ENNReal.toReal_pos hzpos.ne' hzfin.ne
  have hb : 0 < Y₀.toReal := ENNReal.toReal_pos hbpos.ne' hbfin.ne
  have logBounds (U : ℝ≥0∞) (hU : 0 < U.toReal) (hUfin : U < ⊤)
      (hl : ENNReal.ofReal a * Z ≤ U) (hu : U ≤ Z) :
      (-p / 2) * Real.log (d : ℝ) + Real.log Z.toReal ≤ Real.log U.toReal ∧
        Real.log U.toReal ≤ Real.log Z.toReal := by
    have hl' := ENNReal.toReal_mono hUfin.ne hl
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal haz.le] at hl'
    have hll := Real.log_le_log (mul_pos haz hz) hl'
    rw [Real.log_mul haz.ne' hz.ne', Real.log_rpow hd₀] at hll
    exact ⟨hll, Real.log_le_log hU (ENNReal.toReal_mono hzfin.ne hu)⟩
  have hxy : |Real.log X.toReal - Real.log Y.toReal| ≤ (p / 2) * Real.log (d : ℝ) := by
    obtain ⟨hlx, hux⟩ := logBounds X hx hxfin hxl hxu
    obtain ⟨hly, huy⟩ := logBounds Y hy hyfin hyl hyu
    exact abs_le.mpr ⟨by linarith only [hlx, huy], by linarith only [hly, hux]⟩
  change |Real.log (Y.toReal / Y₀.toReal) - A * Λ| ≤
    C₀ * p * Real.sqrt γ + C₀ * A / h *
      min ((1 + R) * Λ) (Λ + 1 / 2 * Real.log (1 + R)) at hg
  rw [Real.log_div hy.ne' hb.ne'] at hg
  have hγsqrt : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (hγsmall.trans (by norm_num))
  have hΛ : 0 ≤ Λ := by
    have hgap : 0 ≤ (m : ℝ) - n - 2 := by
      have hh' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hm
      linarith
    have hρ' : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
      have := hcstar.1
      unfold molecularRatio
      positivity
    obtain ⟨_, hl, _⟩ := exp_two_mul_height_and_bounds cstar hcstar γ
      ⟨hγ, hγsmall.trans (by norm_num)⟩ M.nu M.nu_pos.le n m (by omega)
    exact le_trans (by positivity) ((le_max_left _ _).trans hl)
  have hp₀ : 0 ≤ p := by linarith
  have hA : 0 ≤ A := by dsimp [A, growthExponent]; positivity
  have hAq : A ≤ p ^ 2 / 4 := by
    dsimp [A, growthExponent]
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 2))).2
    have hdpp := mul_nonneg (mul_nonneg hd₀.le hp₀) (sub_nonneg.mpr hp)
    nlinarith only [hdpp]
  have herror : C₀ * A / h * min ((1 + R) * Λ) (Λ + 1 / 2 * Real.log (1 + R)) ≤
      (C * (1 + R)) * p ^ 2 * Λ / h := calc
    _ ≤ C₀ * A / h * ((1 + R) * Λ) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = (C₀ * (1 + R)) * A * Λ / h := by ring
    _ ≤ _ := by
      have hAq' : A ≤ p ^ 2 := hAq.trans (by nlinarith only [sq_nonneg p])
      gcongr
  refine ⟨hxpos, hxfin, ?_⟩
  calc
    _ ≤ |Real.log X.toReal - Real.log Y.toReal| +
        |Real.log Y.toReal - Real.log Y₀.toReal - A * Λ| + |Real.log Y₀.toReal| := by
      rw [show Real.log X.toReal - A * Λ =
        ((Real.log X.toReal - Real.log Y.toReal) +
          (Real.log Y.toReal - Real.log Y₀.toReal - A * Λ)) + Real.log Y₀.toReal by ring]
      exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (p / 2) * Real.log (d : ℝ) + (C₀ * p * Real.sqrt γ +
        (C * (1 + R)) * p ^ 2 * Λ / h) + Ci * p * Real.sqrt γ :=
      add_le_add (add_le_add hxy (hg.trans (add_le_add_right herror _))) hbase
    _ ≤ _ := by
      have h₀ := mul_le_mul_of_nonneg_left hγsqrt (mul_nonneg (zero_le_one.trans hC₀) hp₀)
      have hi := mul_le_mul_of_nonneg_left hγsqrt (mul_nonneg (zero_le_one.trans hCi) hp₀)
      dsimp only [C]
      linarith only [h₀, hi]

end

end IntermittentField.Provider
