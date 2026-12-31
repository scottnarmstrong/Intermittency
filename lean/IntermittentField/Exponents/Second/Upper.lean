module

public import IntermittentField.Exponents.Second.Energy
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.Model.Core.Facts

/-!
# Second order: the upper bound of (e.B.second) (08:262)

For `ν > 0` small, `extwo_upper_nu` with `t = 4N` and the total energy bound give
`𝒮^ν_2 ≤ C (N+2)^{12} 3^{γN}`; we let `ν ↓ 0` with `exconv_limit`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- `3^N ≤ e^{2N}`. -/
theorem extwo_three_zpow_le (N : ℤ) (hN : 0 ≤ N) : (3 : ℝ) ^ N ≤ Real.exp (2 * (N : ℝ)) := by
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  calc (3 : ℝ) ^ N = (3 : ℝ) ^ (N : ℝ) := (Real.rpow_intCast _ _).symm
    _ ≤ Real.exp 2 ^ (N : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 2]) hN'
    _ = _ := by rw [← Real.exp_mul]

/-- The elementary estimate behind the upper bound. -/
theorem extwo_upper_arith {Ct Cf C₁ γ : ℝ} (hCt : 0 < Ct) (hCf : 0 < Cf) (hC₁ : 0 ≤ C₁) (hγ : 0 ≤ γ)
    (N : ℤ) (hN : 2 ≤ N) (d : ℕ) :
    4 * (3 : ℝ) ^ (γ * N) * (Ct * (1 + 4 * (N : ℝ)) ^ 6) ^ 2 * C₁ +
        d * ((Cf * (3 : ℝ) ^ N) ^ 2 * (Ct * Real.exp (-(4 * (N : ℝ))))) ≤
      (4 * Ct ^ 2 * 4 ^ 12 * C₁ + d * (Cf ^ 2 * Ct)) * ((N : ℝ) + 2) ^ 12 * (3 : ℝ) ^ (γ * N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hP : 1 ≤ ((N : ℝ) + 2) ^ 12 := one_le_pow₀ (by linarith)
  have hT : 1 ≤ (3 : ℝ) ^ (γ * N) := Real.one_le_rpow (by norm_num) (by positivity)
  have h1 : (1 + 4 * (N : ℝ)) ^ 12 ≤ 4 ^ 12 * ((N : ℝ) + 2) ^ 12 := by
    rw [← mul_pow]; refine pow_le_pow_left₀ ?_ ?_ _ <;> linarith
  have h3 : ((3 : ℝ) ^ N) ^ 2 ≤ Real.exp (4 * (N : ℝ)) := by
    have := extwo_three_zpow_le N (by omega)
    calc ((3 : ℝ) ^ N) ^ 2 ≤ Real.exp (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h4 : ((3 : ℝ) ^ N) ^ 2 * Real.exp (-(4 * (N : ℝ))) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h3
  have e1 : (Ct * (1 + 4 * (N : ℝ)) ^ 6) ^ 2 = Ct ^ 2 * (1 + 4 * (N : ℝ)) ^ 12 := by ring
  have e2 : (Cf * (3 : ℝ) ^ N) ^ 2 * (Ct * Real.exp (-(4 * (N : ℝ)))) =
      Cf ^ 2 * Ct * (((3 : ℝ) ^ N) ^ 2 * Real.exp (-(4 * (N : ℝ)))) := by ring
  rw [e1, e2]
  have h5 : 4 * (3 : ℝ) ^ (γ * N) * (Ct ^ 2 * (1 + 4 * (N : ℝ)) ^ 12) * C₁ ≤
      4 * Ct ^ 2 * 4 ^ 12 * C₁ * ((N : ℝ) + 2) ^ 12 * (3 : ℝ) ^ (γ * N) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (3 : ℝ) ^ (γ * N) * Ct ^ 2 * C₁)
    nlinarith
  have h6 : d * (Cf ^ 2 * Ct * (((3 : ℝ) ^ N) ^ 2 * Real.exp (-(4 * (N : ℝ))))) ≤
      d * (Cf ^ 2 * Ct) * (((N : ℝ) + 2) ^ 12 * (3 : ℝ) ^ (γ * N)) := by
    have hPT : 1 ≤ ((N : ℝ) + 2) ^ 12 * (3 : ℝ) ^ (γ * N) := one_le_mul_of_one_le_of_one_le hP hT
    have h0 : 0 ≤ (d : ℝ) * (Cf ^ 2 * Ct) := by positivity
    calc _ = (d : ℝ) * (Cf ^ 2 * Ct) * (((3 : ℝ) ^ N) ^ 2 * Real.exp (-(4 * (N : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans hPT) h0
  nlinarith

/-- Passage `ν ↓ 0` in a bound valid for all small viscosities. -/
theorem extwo_limit_le {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N) (X : ℝ≥0∞),
      (∀ ν : {v : ℝ // 0 < v}, structureFn { M with nu := ν.1, nu_pos := ν.2 } e' 2 0 (-N) (by omega) ≤ X) →
      inviscidStructureFn M e' 2 N hN ≤ X := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, h0, H⟩ := exconv_limit d hd cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle M hM hrot e' he N hN X hX ↦ ?_⟩
  have := ivlim_neBot
  have hl : -N + 2 ≤ 0 := by omega
  have key : ∀ (N' : ℤ) (h2 : 2 ≤ N'), N' = 0 - -N → Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' 2 0 (-N) hl) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (inviscidStructureFn M e' 2 N' h2)) := by
    rintro N' h2 rfl
    exact H γ hγ hle M hM hrot e' he 2 le_rfl 0 (-N) hl
  exact le_of_tendsto' (key N hN (by ring)) hX

/-- The upper bound of (e.B.second): `𝒮⁰_2(N) ≤ C (N+2)^{12} 3^{γN}`. -/
theorem extwo_two_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' 2 N hN ≤
        ENNReal.ofReal (C * ((N : ℝ) + 2) ^ 12 * (3 : ℝ) ^ (γ * N)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γa, Cf, ha, hCf, HA⟩ := extwo_upper_nu d hd cstar hc
  obtain ⟨Ct, γt, hCt, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γc, hγc, HC⟩ := extwo_energy_upper d cstar hc.1
  obtain ⟨γl, hγl, HL⟩ := extwo_limit_le hd hc
  refine ⟨min (min (min γa γt) γc) γl, lt_min (lt_min (lt_min ha hγt) hγc) hγl, fun γ hγ hle ↦ ?_⟩
  have hγa : γ ≤ γa := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγt' : γ ≤ γt := (hle.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγc' : γ ≤ γc := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγl' : γ ≤ γl := hle.trans (min_le_right _ _)
  obtain ⟨C₁, hC₁, HC'⟩ := HC γ hγ hγc'
  refine ⟨4 * Ct ^ 2 * 4 ^ 12 * C₁.toReal + d * (Cf ^ 2 * Ct), by positivity, fun M hM hrot e' he N hN ↦ ?_⟩
  refine HL γ hγ hγl' M hM hrot e' he N hN _ fun ν ↦ ?_
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by linarith
  refine (HA γ hγ hγa M' hM hrot e' he N hN (Ct * (1 + 4 * (N : ℝ)) ^ 6)
    (ENNReal.ofReal (Ct * Real.exp (-(4 * (N : ℝ))))) (fun y hy ↦ ?_)).trans ?_
  · exact HT γ M' hM hrot hγt' _ _ (by omega) _ h1
  refine le_trans (add_le_add (mul_le_mul' le_rfl (HC' M hM hrot ν)) le_rfl) ?_
  rw [← ENNReal.ofReal_toReal hC₁.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (extwo_upper_arith (C₁ := C₁.toReal) hCt hCf ENNReal.toReal_nonneg hγ.le N hN d)

end IntermittentField
