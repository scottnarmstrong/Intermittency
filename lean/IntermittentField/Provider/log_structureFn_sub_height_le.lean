module
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn

import AnomalousScaling.Exports.GrowthTau
import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import IntermittentField.Frozen.structureFn_eq_structureFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Proof of `IntermittentField.log_structureFn_sub_height_le`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

/-- Proposition 4.1(2), `e.cross.law`, and the upper bound that follows it. -/
theorem log_structureFn_sub_height_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      let Λ := height M.nu γ cstar m n
      0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
      |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p (n + 2) n le_rfl).toReal) -
          growthExponent d p * Λ| ≤
        C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ *
          min ((1 + R) * Λ) (Λ + 1 / 2 * Real.log (1 + R)) ∧
      structureFn M e' p m n hm ≤
        ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ + 3 / 2 * growthExponent d p * Λ)) := by
  obtain ⟨c, C, C', γ₀, hc, hc₁, hC, hC', hγ₀, hγ₀max, hgrowth⟩ :=
    Exports.log_structureFunction_sub_tau_le_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨γi, Ci, hγi, _, hCi, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  let K := C' * (2 * ((d : ℝ) + 2)) / Real.log 3
  let D := max (C + C') K
  let Hstar := max C' (2 * D)
  have hD : C + C' ≤ D := le_max_left _ _
  have hD₁ : 1 ≤ D := (by linarith only [hC, hC'] : 1 ≤ C + C').trans hD
  have hHstar : 1 ≤ Hstar := hC'.trans (le_max_left _ _)
  have hDle : D ≤ D + Ci := le_add_of_nonneg_right (zero_le_one.trans hCi)
  refine ⟨c, min γ₀ γi, D + Ci, Hstar, hc, hc₁, lt_min hγ₀ hγi,
    (min_le_left _ _).trans hγ₀max, hD₁.trans hDle, hHstar, ?_⟩
  intro R hR γ hγ hγle hblock M hM hrot n hρ p hp hpmax e' he' m hm
  let h : ℝ := blockLength κ γ
  let ρ := molecularRatio M.nu γ cstar (n + 2)
  let Λ := height M.nu γ cstar m n
  let A := growthExponent d p
  let t := γ * ((m : ℝ) - (n + 2)) * Real.log 3
  let B := min ((1 + R) * Λ) (Λ + 1 / 2 * Real.log (1 + R))
  have honeR : 1 ≤ 1 + R := by linarith only [hR]
  have hh₁ : 1 ≤ h := hHstar.trans
    ((le_mul_of_one_le_right (zero_le_one.trans hHstar) honeR).trans hblock)
  have hh : 0 < h := zero_lt_one.trans_le hh₁
  have hC'block : C' * (1 + ρ) ≤ h :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hρ 1) (zero_le_one.trans hC')).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hblock)
  have hγle₀ : γ ≤ γ₀ := hγle.trans (min_le_left _ _)
  have hγsmall : γ ≤ 1 / 256 := hγle₀.trans hγ₀max
  have hbridge (s : ℤ) (hs : n + 2 ≤ s) :=
    structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγsmall⟩
      M hM hrot n e' e' he' he' p hp s hs
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := calc
    _ ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := hpmax
    _ ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := mul_le_of_le_one_left (by positivity) hc₁
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hγ
      (le_mul_of_one_le_right hγ.le hh₁) (by norm_num)
  have hinnerModel := (hinner γ hγ (hγle.trans (min_le_right _ _)) M hM hrot).2
  obtain ⟨hbpos, hbfin, hbase⟩ := (hinnerModel n e' e' he' he').2 p hp hpγ
  obtain ⟨hmpos, hmfin, hgrowth⟩ :=
    hgrowth γ hγ hγle₀ p hp hpmax M hM hrot n hC'block e' e' he' he' m hm
  have hclock : Λ = tau M.nu γ cstar (n + 2) (m - (n + 2)).toNat := by
    simp only [Λ, height, sub_sub]
  rw [← hclock] at hgrowth
  dsimp only
  rw [hbridge m hm, hbridge (n + 2) le_rfl]
  -- The height bounds control the scale-count error, including at the base scale.
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgap : 0 ≤ (m : ℝ) - (n + 2) := sub_nonneg.mpr (by exact_mod_cast hm)
  have ht : 0 ≤ t := by positivity
  have hρ₀ : 0 ≤ ρ := by
    have := hcstar.1
    unfold ρ molecularRatio
    positivity
  obtain ⟨_, hheight, _⟩ := exp_two_mul_height_and_bounds cstar hcstar γ
    ⟨hγ, hγsmall.trans (by norm_num)⟩ M.nu M.nu_pos.le n m (by omega)
  have hheight' : max (t / (1 + ρ)) (t - 1 / 2 * Real.log (1 + ρ)) ≤ Λ := by
    simpa only [t, ρ, Λ, sub_add_eq_sub_sub] using hheight
  have hdiv : t / (1 + ρ) ≤ Λ := (le_max_left _ _).trans hheight'
  have hΛ : 0 ≤ Λ := (div_nonneg ht (by positivity)).trans hdiv
  have htB : t ≤ B := by
    apply le_min
    · exact ((div_le_iff₀ (by positivity : 0 < 1 + ρ)).mp hdiv).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (add_le_add_right hρ 1) hΛ)
    · have hlog := Real.log_le_log (by positivity : 0 < 1 + ρ) (add_le_add_right hρ 1)
      have hsub := (le_max_right _ _).trans hheight'
      linarith only [hlog, hsub]
  have hA : 0 ≤ A := by
    unfold A growthExponent
    positivity
  have hB : 0 ≤ B := ht.trans htB
  have hpsq : p ^ 2 ≤ 2 * ((d : ℝ) + 2) * A := by
    unfold A growthExponent
    rw [mul_div_cancel₀ _ (by positivity : 2 * ((d : ℝ) + 2) ≠ 0)]
    simpa only [pow_two] using mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Nat.cast_nonneg d)) (show 0 ≤ p by linarith only [hp])
  have hscale : γ * ((m : ℝ) - (n + 2)) ≤ B / Real.log 3 :=
    (le_div_iff₀ hlog3).2 htB
  have herr : C' / h * p ^ 2 * γ * ((m : ℝ) - (n + 2)) ≤ D * A / h * B := calc
    _ = C' / h * (p ^ 2 * (γ * ((m : ℝ) - (n + 2)))) := by ring
    _ ≤ C' / h * ((2 * ((d : ℝ) + 2) * A) * (B / Real.log 3)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpsq hscale (by positivity) (by positivity))
        (by positivity)
    _ = K * A / h * B := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hh.le) hB
  have hbound :
      |Real.log ((structureFunction M n e' e' p m).toReal /
          (structureFunction M n e' e' p (n + 2)).toReal) - A * Λ| ≤
        D * p * Real.sqrt γ + D * A / h * B :=
    hgrowth.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity))
        (Real.sqrt_nonneg γ)) herr)
  refine ⟨hmpos, hmfin, ?_, ?_⟩
  · exact hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDle
        (by positivity)) (Real.sqrt_nonneg γ))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDle hA) hh.le) hB))
  · -- Recover the moment from its logarithm at the base scale.
    have hhalf : D * (1 + R) / h ≤ 1 / 2 := by
      have hhbig : 2 * D * (1 + R) ≤ h :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hblock
      exact (div_le_iff₀ hh).2 (by linarith only [hhbig])
    have herror : D * A / h * B ≤ 1 / 2 * A * Λ := calc
      _ ≤ D * A / h * ((1 + R) * Λ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = D * (1 + R) / h * (A * Λ) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hhalf (mul_nonneg hA hΛ)
    have hmreal := ENNReal.toReal_pos hmpos.ne' hmfin.ne
    have hbreal := ENNReal.toReal_pos hbpos.ne' hbfin.ne
    have hlog := (le_abs_self _).trans hbound
    rw [Real.log_div hmreal.ne' hbreal.ne'] at hlog
    have hlogUpper : Real.log (structureFunction M n e' e' p m).toReal ≤
        (D + Ci) * p * Real.sqrt γ + 3 / 2 * A * Λ := by
      linarith only [hlog, herror, (le_abs_self _).trans hbase]
    have hexp := Real.exp_le_exp.mpr hlogUpper
    rw [Real.exp_log hmreal] at hexp
    simpa only [ENNReal.ofReal_toReal hmfin.ne] using ENNReal.ofReal_le_ofReal hexp

end

end IntermittentField.Provider
