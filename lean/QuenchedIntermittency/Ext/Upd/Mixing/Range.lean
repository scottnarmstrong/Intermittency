module

public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Ext.Upd.Mixing.LogRates
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Range.Choice
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Frozen.log_structureFn_sub_height_le

/-! The finite annealed upper-rate range at positive viscosity. -/

public section

open Filter MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem rate_le_of_height_bound {γ cstar C p : ℝ} (M : ABKModel d) (n : ℤ)
    (e : Vec d) (hp : 2 ≤ p) (hγ : 0 < γ) (hcstar : 0 < cstar) (hγp : γ * p ≤ 1)
    (hS : ∀ (m : ℤ) (hm : n + 2 ≤ m),
      structureFn M e p m n hm ≤ ENNReal.ofReal
        (Real.exp (C * p * Real.sqrt γ + 3 / 2 * growthExponent d p * height M.nu γ cstar m n))) :
    upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) ≤ (p : EReal) := by
  have hp0 : 0 < p := by linarith
  have hg := AnomalousScaling.Constants.growthExponent_bounds_of_one_le d (show 1 ≤ p by linarith)
  have hg0 : 0 ≤ growthExponent d p := (by positivity : 0 ≤ p ^ 2 / (2 * ((d : ℝ) + 2))).trans hg.1
  have hgγ : 3 / 2 * growthExponent d p * γ ≤ p := by
    have h₁ := mul_le_mul_of_nonneg_right hg.2.1 hγ.le
    have h₂ := mul_le_mul_of_nonneg_right hγp hp0.le
    nlinarith only [h₁, h₂, hp0]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine qmix_upperLogRate_le_of_const_mul (C := Real.exp (C * p * Real.sqrt γ)) (Real.exp_pos _)
    (qmix_upperLogRate_le_of_exp (Eventually.of_forall fun _ ↦ le_rfl)) (Eventually.of_forall fun k ↦ ?_)
  have hH := height_le_mul_sub M.nu hγ hcstar (m := n + 2 + k) (n := n) (by omega)
  have hN : (((n + 2 + k : ℤ) : ℝ) - (n : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
  rw [hN] at hH
  have hmul := mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hg0)
  have hbound : 3 / 2 * growthExponent d p * height M.nu γ cstar (n + 2 + k) n ≤
      p * (((k : ℝ) + 2) * Real.log 3) := by
    calc
      _ ≤ (3 / 2 * growthExponent d p * γ) * (((k : ℝ) + 2) * Real.log 3) := by
        convert hmul using 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgγ (by positivity)
  refine (hS _ (by omega)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add le_rfl hbound))

/-- The order window can be made nonempty simultaneously with the bounds on the annealed
upper rate, uniformly over models, depths and unit reference directions. -/
theorem qmix_annealed_rate_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ cflat : ℝ, 0 < cflat → cflat ≤ c →
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γU : ℝ, 0 < γU ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γU →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        2 ≤ pflat ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e : Vec d, vecNorm e = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
          let a := upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega))
          0 ≤ a ∧ a ≤ (p : EReal) := by
  obtain ⟨c, γH, C, Hstar, hc, hc1, hγH, hγHmax, _, hHstar, HH⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨γF, hγF, HF⟩ := scale_face d hd cstar hcstar
  refine ⟨c, hc, hc1, fun cflat hcf hcfc Cmol hmol ↦ ?_⟩
  have htarget : 1 ≤ Hstar * (1 + Cmol) :=
    one_le_mul_of_one_le_of_one_le hHstar (by linarith)
  obtain ⟨δ, hδ, _, HD⟩ := Range.exists_block_length_threshold hκ.1
    (Hstar * (1 + Cmol)) (a := 1) one_pos 1 (c' := (cflat / 2) ^ 2) (by positivity)
  refine ⟨min γH (min γF δ), lt_min hγH (lt_min hγF hδ), ?_⟩
  intro γ hγ hsmall h pflat
  simp only [le_min_iff] at hsmall
  have hκ0 : 0 ≤ κ := by linarith only [hκ.1]
  have hh0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg hκ0 (abs_nonneg _))
  have hhNat : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hh0
  have hhReal : ((blockLength κ γ).toNat : ℝ) = h := by
    change ((blockLength κ γ).toNat : ℝ) = ((blockLength κ γ : ℤ) : ℝ)
    exact_mod_cast hhNat
  obtain ⟨hhH, hγh⟩ := HD γ hγ hsmall.2.2 (blockLength κ γ).toNat hhNat
  rw [hhReal] at hhH hγh
  simp only [Real.rpow_one] at hγh
  have hh1 : 1 ≤ h := htarget.trans hhH
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hsqrt : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.2 (mul_pos hγ hh)
  have hpf : pflat = cflat / Real.sqrt (γ * h) := by
    dsimp only [pflat]
    rw [Real.rpow_neg (mul_nonneg hγ.le hh.le), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hγle : γ ≤ h := ((hsmall.1.trans hγHmax).trans (show (1 / 256 : ℝ) ≤ 1 by norm_num)).trans hh1
  have hγsqrt : γ ≤ Real.sqrt (γ * h) := by
    apply le_of_sq_le_sq _ hsqrt.le
    rw [Real.sq_sqrt (mul_nonneg hγ.le hh.le)]
    simpa only [pow_two] using (mul_le_mul_of_nonneg_left hγle hγ.le)
  refine ⟨?_, ?_⟩
  · rw [hpf, le_div_iff₀ hsqrt]
    have hle : Real.sqrt (γ * h) ≤ cflat / 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rwa [Real.sq_sqrt (mul_nonneg hγ.le hh.le)]
    linarith
  intro M hM hrot n hρ e he p hp hpp
  have hmol' : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol :=
    hρ.trans (div_le_self hmol hh1)
  have hcap : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpp.trans (mul_le_mul_of_nonneg_right hcfc (Real.rpow_nonneg (mul_nonneg hγ.le hh.le) _))
  have hγp : γ * p ≤ 1 := by
    have hprod := (le_div_iff₀ hsqrt).1 (hpf ▸ hpp)
    have hγp' := mul_le_mul_of_nonneg_right hγsqrt (show 0 ≤ p by linarith)
    exact (hγp'.trans (by simpa only [mul_comm] using hprod)).trans (hcfc.trans hc1)
  have hface := (HF γ hγ hsmall.2.1 M hM hrot e he p (by linarith)).1
  exact ⟨qmix_upperLogRate_nonneg (Real.rpow_pos_of_pos (by norm_num) p)
    (Eventually.of_forall fun _ ↦ hface _ _ _),
    rate_le_of_height_bound M n e hp hγ hcstar.1 hγp fun m hm ↦
      (HH Cmol hmol γ hγ hsmall.1 hhH M hM hrot n hmol' p hp hcap e he m hm).2.2.2⟩

end QuenchedIntermittency
