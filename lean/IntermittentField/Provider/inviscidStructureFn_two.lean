module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Second.Two
import IntermittentField.Exponents.Second.Upper
import IntermittentField.Exponents.Second.Bound

/-! # Proof of `IntermittentField.inviscidStructureFn_two` (Theorem 3.4(c), (e.B.second), 08:240-266)

`c_γ (N+2)^{-C_γ} 3^{γN} ≤ 𝒮⁰_2(N) ≤ C_γ (N+2)^{C_γ} 3^{γN}` for `N ≥ 2` (`extwo_two_lower`,
`extwo_two_upper`), and `ξ_2 = γ` follows since `log_3 (N+2)/N → 0`. The statement is `p = 2` only
and needs no energy measure: Step 1 is carried out at `ν > 0` (the energy `𝔼 e_k·𝕐^ν_{A_*}e_k`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem inviscidStructureFn_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∃ cγ Cγ : ℝ, 0 < cγ ∧ 0 < Cγ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ (N : ℤ) (hN : 2 ≤ N),
          ENNReal.ofReal (cγ * ((N : ℝ) + 2) ^ (-Cγ) * (3 : ℝ) ^ (γ * N)) ≤
              inviscidStructureFn M e' 2 N hN ∧
            inviscidStructureFn M e' 2 N hN ≤
              ENNReal.ofReal (Cγ * ((N : ℝ) + 2) ^ Cγ * (3 : ℝ) ^ (γ * N))) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' 2 (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 γ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γu, hγu, HU⟩ := extwo_two_upper d hd cstar hcstar
  obtain ⟨γl, hγl, HL⟩ := extwo_two_lower d hd cstar hcstar
  refine ⟨min γu γl, lt_min hγu hγl, fun γ hγ hle ↦ ?_⟩
  obtain ⟨C, hC, HU'⟩ := HU γ hγ (hle.trans (min_le_left _ _))
  obtain ⟨c, hc, HL'⟩ := HL γ hγ (hle.trans (min_le_right _ _))
  have hC' : 0 < max C 24 := lt_max_of_lt_right (by norm_num)
  have hlow : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d,
      Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal (c * ((N : ℝ) + 2) ^ (-max C 24) *
        (3 : ℝ) ^ (γ * N)) ≤ inviscidStructureFn M e' 2 N hN := fun M hM hrot e' he N hN ↦ by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (HL' M hM hrot e' he N hN)
    have hN' : (1 : ℝ) ≤ (N : ℝ) + 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have := Real.rpow_le_rpow_of_exponent_le hN' (show -max C 24 ≤ -(24 : ℝ) by linarith [le_max_right C 24])
    gcongr
  have hup : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d,
      Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' 2 N hN ≤
        ENNReal.ofReal (max C 24 * ((N : ℝ) + 2) ^ max C 24 * (3 : ℝ) ^ (γ * N)) := fun M hM hrot e' he N hN ↦ by
    refine (HU' M hM hrot e' he N hN).trans (ENNReal.ofReal_le_ofReal ?_)
    have hN' : (1 : ℝ) ≤ (N : ℝ) + 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h1 : ((N : ℝ) + 2) ^ 12 ≤ ((N : ℝ) + 2) ^ max C 24 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith [le_max_right C 24])
    have h2 : 0 ≤ (3 : ℝ) ^ (γ * N) := by positivity
    gcongr
    exact le_max_left _ _
  refine ⟨c, max C 24, hc, hC', fun M hM hrot e' he ↦ ⟨fun N hN ↦ ⟨hlow M hM hrot e' he N hN,
    hup M hM hrot e' he N hN⟩, ?_⟩⟩
  have hfin : ∀ k : ℕ, inviscidStructureFn M e' 2 ((k : ℤ) + 2) (by omega) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup M hM hrot e' he _ _)
  refine extwo_tendsto_of_bounds (c := c) (C := max C 24) hc hC' (fun k ↦ ?_) (fun k ↦ ?_)
  · have := (ENNReal.ofReal_le_iff_le_toReal (hfin k)).1 (hlow M hM hrot e' he ((k : ℤ) + 2) (by omega))
    simpa [add_assoc, show (4 : ℝ) = 2 + 2 by norm_num] using this
  · have := (ENNReal.le_ofReal_iff_toReal_le (hfin k) (by positivity)).1 (hup M hM hrot e' he ((k : ℤ) + 2) (by omega))
    simpa [add_assoc, show (4 : ℝ) = 2 + 2 by norm_num] using this

end

end IntermittentField.Provider
