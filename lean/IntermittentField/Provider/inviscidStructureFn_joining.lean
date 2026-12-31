module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Joining.Main.Step2
import IntermittentField.Exponents.Joining.Chain.Arith
import IntermittentField.Exponents.Joining.Chain.Const
import IntermittentField.Exponents.Joining.Short

/-! Proof of the theorem `IntermittentField.inviscidStructureFn_joining` (`sections/01-statements.tex:221-270`,
(e.B.joining); source `08-exponents.tex:199-228`).

For `N₂ ≥ h + 2` and `N₁ ≥ g + c_d` the joining bound is Step 2 (`exjmain_step2`: the window bound, the tiling average over
the windows and `ν ↓ 0`) followed by the arithmetic of `exjchain_arith`; otherwise it is Step 3 (`exjoin_short`). The
constants of the three results are combined by `exjchain_const`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem inviscidStructureFn_joining (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ Cpγ : ℝ, 0 < Cpγ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (Cpγ * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ))) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨cd, hcd, c, γ₀, hc, hγ₀, H2⟩ := exjmain_step2 d hd cstar hcstar κ hκ
  obtain ⟨γa, hγa, HA⟩ := exjchain_arith d hd cstar hcstar κ
  obtain ⟨γs, crgs, hγs, hcrgs, HSh⟩ := exjoin_short d hd cstar hcstar κ hκ
  obtain ⟨γB, crg, hγB, hcrg, hcrg1, hγB1, Hc⟩ :=
    exjchain_const hκ.1 (c := min c crgs) (γ₀ := min γ₀ (min γa γs)) (lt_min hc hcrgs)
      (lt_min hγ₀ (lt_min hγa hγs))
  refine ⟨γB, crg, hγB, hcrg, fun γ hγ hle ↦ ⟨(Hc γ hγ hle).2, fun p hp2 hpc ↦ ?_⟩⟩
  have hX : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Hc γ hγ hle).1.le _
  have hle' : γ ≤ min γ₀ (min γa γs) := hle.trans hγB1
  obtain ⟨hl0, hl1⟩ := le_min_iff.1 hle'
  obtain ⟨hl2, hl3⟩ := le_min_iff.1 hl1
  obtain ⟨C₁, hC₁, H3⟩ := H2 (γ := γ) (p := p) ⟨hγ, hl0, hp2,
    hpc.trans (mul_le_mul_of_nonneg_right (hcrg1.trans (min_le_left _ _)) hX)⟩
  obtain ⟨C, hC, HAr⟩ := HA γ hγ hl2 p hp2 C₁ hC₁
  obtain ⟨Cs, hCs, HSh'⟩ := HSh γ hγ hl3 p hp2
    (hpc.trans (mul_le_mul_of_nonneg_right (hcrg1.trans (min_le_right _ _)) hX)) cd
  refine ⟨max C Cs, lt_max_of_lt_left hC, fun M hM hrot e' he N₁ N₂ h₁ h₂ ↦ ?_⟩
  have hN : (4 : ℝ) ≤ (N₁ : ℝ) + N₂ := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    linarith
  have hA1 : 1 ≤ ((N₁ + N₂ : ℝ) + 3) := by linarith
  by_cases hcase : ((blockLength κ γ).toNat : ℤ) + 2 ≤ N₂ ∧
      ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd ≤ N₁
  · have h₃ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) := by omega
    refine (HAr M hM hrot e' he N₁ N₂ h₁ h₂ h₃ (H3 M hM hrot e' he N₁ N₂ h₁ h₂ h₃ hcase.1 hcase.2)).trans ?_
    gcongr
    exact le_max_left _ _
  · have hsh : ((blockLength κ γ).toNat : ℤ) + 2 > N₂ ∨ N₁ < ((blockLength κ γ).toNat : ℤ) +
        ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd := by
      by_contra h
      push Not at h
      exact hcase h
    refine (HSh' M hM hrot e' he N₁ N₂ h₁ h₂ (hsh.imp (fun h ↦ by omega) id)).trans ?_
    gcongr
    · exact le_max_right _ _
    · have : 0 ≤ (d : ℝ) + γ := by positivity
      nlinarith
