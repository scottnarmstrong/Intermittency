module

public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Ext.Upd.Roughest.HolderForward
import IntermittentField.Block.Factors.Scales
import QuenchedIntermittency.Ext.Upd.Roughest.SecantNumerics
import QuenchedIntermittency.Ext.Upd.Roughest.SecantRates
import QuenchedIntermittency.Frozen.exponents_one_realization
import QuenchedIntermittency.Frozen.inviscidExponent_spec
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined

/-! # The energy-positive secant bracket of Theorem 3.15(c)

The conclusion is the `γ₅` clause of the joint statement of Theorems 3.13–3.15
(`sections/01-statements.tex:318–322`). The order coefficient may be chosen below the common range
before the final disorder threshold.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- At the two orders of Theorem 3.15(c), the annealed exponent secant
bounds the roughness exponent of every energy-positive slope on one event. -/
theorem qirough_secant_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
    ∀ (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ γq c₀ C : ℝ, 0 < γq ∧ γq ≤ γA ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ (cflat : ℝ), 0 < cflat → cflat ≤ c₀ →
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ ≤ γq ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ₅ →
        let h : ℝ := blockLength κ γ
        let P : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        let t : ℝ := (1 - h ^ (-(1 / 2 : ℝ))) * P
        3 ≤ P ∧ 2 ≤ t ∧ t < P ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ (ξP ξt : ℝ), IsInviscidExponent M P ξP ∧ IsInviscidExponent M t ξt ∧
        let b : ℝ := (ξP - ξt) / (P - t)
        γ * P / (d + 2) * (1 - C / Real.sqrt h) ≤ b ∧
        1 - b ≤ 1 - cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          ((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
          roughestExponent ξ hξ ω ≤ ((1 - b : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, Creg, hA, hreg, Hreg⟩ := qirough_regular_ae d hd cstar hcstar.1
  refine ⟨γA, Creg, hA, hreg, fun κ hκ ↦ ?_⟩
  obtain ⟨γB, crg, C₁, hB, hcrg, hC₁, HB⟩ :=
    inviscidExponents_wellDefined d hd cstar hcstar κ hκ
  obtain ⟨γQ, cQ, hQ, hcQ, HQ⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  let γq := min γA (min γB γQ)
  let c₀ := min 1 (min crg cQ)
  let C := (1 / 2 : ℝ) + C₁ * (1 + d / 2)
  refine ⟨γq, c₀, C, lt_min hA (lt_min hB hQ), min_le_left _ _,
    lt_min one_pos (lt_min hcrg hcQ), min_le_left _ _, by dsimp [C]; positivity, ?_⟩
  intro cflat hcflat hc₀
  obtain ⟨γN, hN, -, HN⟩ :=
    bkfac_threshold_rpow hκ.1 32 one_pos 1 (c := (cflat / 3) ^ 2) (by positivity)
  let γ₅ := min γq γN
  refine ⟨γ₅, lt_min (lt_min hA (lt_min hB hQ)) hN, min_le_left _ _, ?_⟩
  intro γ hγ hγ₅ h P t
  have hγq := hγ₅.trans (min_le_left _ _ : γ₅ ≤ γq)
  have hγA := hγq.trans (min_le_left _ _ : γq ≤ γA)
  have hγB := hγq.trans ((min_le_right _ _).trans (min_le_left _ _) : γq ≤ γB)
  have hγQ := hγq.trans ((min_le_right _ _).trans (min_le_right _ _) : γq ≤ γQ)
  obtain ⟨hh32, hγh⟩ := HN γ hγ (hγ₅.trans (min_le_right _ _))
  simp only [Real.rpow_one] at hγh
  have hh : 1 < h := (by norm_num : (1 : ℝ) < 32).trans_le hh32
  have hh₀ : 0 < h := zero_lt_one.trans hh
  have hγh₀ : 0 < γ * h := mul_pos hγ hh₀
  have hroot : 0 < Real.sqrt h := Real.sqrt_pos.2 hh₀
  have hsqrt : 3 ≤ Real.sqrt h := (Real.le_sqrt (by norm_num) hh₀.le).2
    ((by norm_num : (3 : ℝ) ^ 2 ≤ 32).trans hh32)
  have hPform : P = cflat / Real.sqrt (γ * h) := by
    dsimp only [P]
    rw [Real.rpow_neg hγh₀.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hP : 3 ≤ P := by
    rw [hPform, le_div_iff₀ (Real.sqrt_pos.2 hγh₀), mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact (Real.sqrt_le_left (by positivity)).2 hγh
  have ht_eq : t = (1 - (Real.sqrt h)⁻¹) * P := by
    dsimp only [t]
    rw [Real.rpow_neg hh₀.le, ← Real.sqrt_eq_rpow]
  have ht : 2 ≤ t := by
    have hrinv := (inv_le_inv₀ hroot (show (0 : ℝ) < 3 by norm_num)).2 hsqrt
    have hr : 2 / 3 ≤ 1 - (Real.sqrt h)⁻¹ := by linarith only [hrinv]
    rw [ht_eq]
    calc
      2 = (2 / 3 : ℝ) * 3 := by norm_num
      _ ≤ _ := mul_le_mul hr hP (by norm_num) (by linarith only [hr])
  have htP : t < P := by
    rw [ht_eq]
    exact (mul_lt_iff_lt_one_left (by linarith only [hP])).2
      (sub_lt_self _ (inv_pos.mpr hroot))
  refine ⟨hP, ht, htP, fun M hM hrot ↦ ?_⟩
  obtain ⟨_, HB⟩ := HB γ hγ hγB
  obtain ⟨_, _, _, hbd⟩ := HB M hM hrot
  obtain ⟨hξ, _, Hrate⟩ := HQ γ hγ hγQ M hM hrot
  have hPcap : P ≤ crg * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (hc₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (Real.rpow_nonneg hγh₀.le _)
  have hPflat : P ≤ cQ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (hc₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (Real.rpow_nonneg hγh₀.le _)
  have hP₂ : 2 ≤ P := (by norm_num : (2 : ℝ) ≤ 3).trans hP
  let ξP := inviscidExponent M P (hξ P hP₂ hPflat)
  let ξt := inviscidExponent M t (hξ t ht (htP.le.trans hPflat))
  have hξP : IsInviscidExponent M P ξP := (inviscidExponent_spec _).1
  have hξt : IsInviscidExponent M t ξt := (inviscidExponent_spec _).1
  refine ⟨ξP, ξt, hξP, hξt, ?_⟩
  intro b
  have hPlo := (abs_le.mp (hbd P hP₂ hPcap ξP hξP)).1
  have hthi := (abs_le.mp (hbd t ht (htP.le.trans hPcap) ξt hξt)).2
  have hlo : γ * growthExponent d P * (1 - C₁ / h) ≤ ξP := by
    rw [div_eq_mul_inv, mul_sub, mul_one]
    linarith only [hPlo]
  have hhi : ξt ≤ γ * growthExponent d t * (1 + C₁ / h) := by
    rw [div_eq_mul_inv, mul_add, mul_one]
    linarith only [hthi]
  have hb : γ * P / (d + 2) * (1 - C / Real.sqrt h) ≤ b :=
    qirough_secant_lower_bound d hγ hh hP₂ ht hC₁.le ht_eq hlo hhi
  have hγP : γ * P = cflat * Real.sqrt (γ / h) := by
    rw [hPform, Real.sqrt_div hγ.le, Real.sqrt_mul hγ.le]
    have hγroot : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
    field_simp
    exact (Real.sq_sqrt hγ.le).symm
  have hb' : cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) ≤ b := by
    rw [show cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) =
      (cflat * Real.sqrt (γ / h)) / (d + 2) * (1 - C / Real.sqrt h) by ring, ← hγP]
    exact hb
  refine ⟨hb, sub_le_sub_left hb' 1, fun μ hμ ↦ ?_⟩
  filter_upwards [Hrate μ hμ, Hreg γ hγ hγA M hM hrot] with ω hr hR ξ hξUnit hActive
  have hq : (1 : ℝ) ≤ (cQ * (γ * h) ^ (-(1 / 2 : ℝ))) / 2 := by
    linarith only [hP₂.trans hPflat]
  have hTP := (hr P 1 hP₂ hPflat le_rfl hq ξ hξUnit hActive).1
  have hTt := (hr t 1 ht (htP.le.trans hPflat) le_rfl hq ξ hξUnit hActive).1
  exact ⟨(hR ξ hξUnit).2.2.1, qirough_exponent_le_secant ξ hξUnit ω
    (zero_lt_two.trans_le ht) htP hTt hTP.limsup_eq.ge⟩

end QuenchedIntermittency
