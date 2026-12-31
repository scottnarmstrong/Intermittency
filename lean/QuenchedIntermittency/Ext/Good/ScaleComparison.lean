module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Range.Choice
import QuenchedIntermittency.Ext.Good.ResidueSelection
import QuenchedIntermittency.Ext.Window.Growth

/-! # The normalized comparison between the scale of a good cell and the outer scale

The last step of *The multifractal structure*, `sections/06-pressure.tex:160`: Lemma 5.5(b) from the window to the
last scale `m₂` below it in the residue of `m`, then Lemma 5.5(a) from `m₂` to `m`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The structure function at the scale `l + 2` of a window is at least
`c 3^{-γ A_d(p) (1 + C/h) (m - l)}` times the one at the outer scale, at the orders `1 ≤ p < 2`. -/
theorem qgood_scale_comparison_lt_two (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cexp Cs : ℝ, 1 ≤ Cexp ∧ 0 < Cs ∧ ∀ Cmol ≥ (0 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → p < 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ {m l kin : ℤ}, ∀ (hm : n + 2 ≤ m) (hl : n + 2 ≤ l + 2),
      l + 2 ≤ m → n + kin ≤ l → blockLength κ γ < kin →
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / (blockLength κ γ : ℝ)) *
        ((m - l : ℤ) : ℝ)))) * structureFn M e p m n hm ≤ structureFn M e p (l + 2) n hl := by
  obtain ⟨C, hC, HR⟩ := qwindow_residue_growth_le_two d hd hcstar hκ
  obtain ⟨c, D, hc, -, hD, HS⟩ := qgood_selected_residue_comparison_of_growth d hd hcstar hκ
  obtain ⟨ca, hca, -, HA⟩ := qwindow_almostMonotone d hd hcstar hκ
  let B := C + 4 * (1 + C)
  refine ⟨C, D ^ (-2 : ℝ) * Real.exp (-B), hC, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, HR⟩ := HR R
  obtain ⟨γ₂, hγ₂, HS⟩ := HS R hR
  obtain ⟨γ₃, hγ₃, HA⟩ := HA R
  obtain ⟨γ₄, hγ₄, HO⟩ := qwindow_order_le_two hκ.1 (lt_min hc hca)
  obtain ⟨γ₅, hγ₅, -, HB⟩ := Range.exists_block_length_threshold hκ.1 1 one_pos 1 one_pos
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), ⟨lt_min hγ₁.1 (lt_min hγ₂.1 (lt_min hγ₃.1 (lt_min hγ₄.1 hγ₅))),
    (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ hγ hle p hp hp₂ M hM hrot n hmol e he m l kin hm hl hlm hln hkin
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hle
  have hhcast : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhr : ((blockLength κ γ).toNat : ℝ) = blockLength κ γ := by exact_mod_cast hhcast
  obtain ⟨hh₁, hγh⟩ := HB γ hγ h₅ _ hhcast
  rw [hhr, Real.rpow_one, Real.rpow_one] at hγh
  rw [hhr] at hh₁
  have hh₀ : (0 : ℝ) ≤ blockLength κ γ := zero_le_one.trans hh₁
  have hpc := HO γ hγ h₄ p hp₂.le
  obtain ⟨hdvd, hlo, hhi, hm₂, hsel, -⟩ := HS
    ⟨hγ, h₂, hp, hpc.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))⟩ hp₂ M hM hrot hM.2.2 n hmol
    (fun u hu r b ↦ qwindow_almostMonotone_mono (by norm_num) (HA ⟨hγ, h₃, hp,
      hpc.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))⟩ M hM hrot n hmol u hu r b))
    e he hl hlm hln hkin
  generalize m - ⌈((m - l - 2 : ℤ) : ℝ) / (blockLength κ γ : ℝ)⌉ * blockLength κ γ = m₂ at hdvd hlo hhi hm₂ hsel
  have hup := HR γ hγ h₁ p hp hp₂.le M hM hrot n hmol e he m₂ m hm₂ hm (by omega) hdvd
  refine le_trans ?_ hsel
  let E := γ * growthExponent d p * (1 + C / blockLength κ γ)
  have hA₀ : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hA : growthExponent d p ≤ 2 := (Constants.growthExponent_bounds_of_one_le d hp).2.1.trans
    (by nlinarith only [hp, hp₂])
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hE : E * blockLength κ γ ≤ 2 * (1 + C) := by
    calc _ = γ * blockLength κ γ * (growthExponent d p * (1 + C / blockLength κ γ)) := by ring
      _ ≤ 1 * (2 * (1 + C)) := by gcongr; exact div_le_self (by positivity) hh₁
      _ = _ := one_mul _
  have hlog : 0 ≤ Real.log 3 ∧ Real.log 3 ≤ 2 :=
    ⟨Real.log_nonneg (by norm_num), Real.log_three_lt_d9.le.trans (by norm_num)⟩
  have hroot : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (h₁.trans (hγ₁.2.trans (by norm_num)))
  have hexp : C * Real.sqrt γ + Real.log 3 * E * ((m - m₂ : ℤ) : ℝ) ≤
      B + Real.log 3 * E * ((m - l : ℤ) : ℝ) := by
    have hspan : ((m - m₂ : ℤ) : ℝ) ≤ ((m - l : ℤ) : ℝ) + blockLength κ γ := by
      exact_mod_cast (show m - m₂ ≤ m - l + blockLength κ γ by omega)
    have a₁ := mul_le_mul_of_nonneg_left hspan (mul_nonneg hlog.1 hE₀)
    have a₂ := mul_le_mul hlog.2 hE (by positivity) zero_le_two
    have a₃ := mul_le_mul_of_nonneg_left hroot (zero_le_one.trans hC)
    dsimp only [B]
    linarith only [a₁, a₂, a₃]
  refine (mul_le_mul' le_rfl hup).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc _ ≤ D ^ (-2 : ℝ) * Real.exp (-B) * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ))) *
        Real.exp (B + Real.log 3 * E * ((m - l : ℤ) : ℝ)) := by gcongr
    _ = D ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show -B + (Real.log 3 * -(E * ((m - l : ℤ) : ℝ)) + (B + Real.log 3 * E * ((m - l : ℤ) : ℝ))) = 0 by ring,
        Real.exp_zero, mul_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD (by linarith only [hp₂])

end QuenchedIntermittency
