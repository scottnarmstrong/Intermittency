module

public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Reinsert.Pair.SignedPairingAlgebra
import SpontaneousStochasticity.Reinsert.Pair.SignedInnerBounds
import SpontaneousStochasticity.Reinsert.Pair.MixedInnerBounds
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Energy.Kernels

/-! # The reinsertion estimate for the mean pairing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Reinsert Interfaces.Blocksetup Grad
open scoped ENNReal InnerProductSpace

private theorem reinsertion_pairing_sum {a b c d A B : ℝ} {r : ℝ≥0∞}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ENNReal.ofReal |a| ≤ ENNReal.ofReal A * r)
    (hb : ENNReal.ofReal |b| ≤ ENNReal.ofReal A * r)
    (hc : ENNReal.ofReal |c| ≤ ENNReal.ofReal B * r)
    (hd : ENNReal.ofReal |d| ≤ ENNReal.ofReal B * r) :
    ENNReal.ofReal |(a + b) / 2 + c + d| ≤ ENNReal.ofReal (A + 2 * B) * r := by
  have h₁ : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
  have h₂ : |(a + b) / 2 + c + d| ≤ (|a| + |b|) / 2 + |c| + |d| :=
    (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left h₁ _)) _)
  let A' := ENNReal.ofReal A * r
  let B' := ENNReal.ofReal B * r
  refine (ENNReal.ofReal_le_ofReal h₂).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (add_le_add (add_le_add (mul_le_mul_left (add_le_add ha hb) _) hc) hd).trans_eq ?_
  change (A' + A') * ENNReal.ofReal ((2 : ℝ)⁻¹) + B' + B' = _
  have hhalf : (A' + A') * ENNReal.ofReal ((2 : ℝ)⁻¹) = A' := by
    rw [← two_mul, mul_right_comm, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num), mul_inv_cancel₀ (by norm_num), ENNReal.ofReal_one, one_mul]
  rw [hhalf, ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, add_mul, two_mul, add_mul]
  dsimp only [A', B']
  ac_rfl

/-- Reinserting the lower shells changes the mean pairing by at most
C γ h₀ σₘ ϱₘ, as in sections/05-contraction.tex:290–291. -/
theorem reinsertionPairingStmt_holds : reinsertionPairingStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨ζ, hζ, hζc, hζn, _, hζs, hζmass⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨B, hB, Hχ⟩ := exists_reinsertion_pairing_test ζ hζ hζc hζn hζs hζmass
  obtain ⟨Cs, g₁, hCs, hg₁, h32, HS⟩ :=
    exists_reinsertion_signed_inner_bounds d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cm, g₂, hCm, hg₂, _, HM⟩ :=
    exists_reinsertion_mixed_inner_bounds d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₃, hg₃, _, hsmall₃, h8₃, _⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  let K := contractionBlockK K1 Creg cH
  let γ₀ := min g₃ (min g₁ g₂)
  let C := B * (Cs + 2 * Cm)
  have hCreg := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  have hsmall {γ : ℝ} (hγ : γ ≤ g₃) : Creg * Real.sqrt γ + γ ≤ 1 / 4 :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ)
      (zero_le_one.trans hCreg)) hγ).trans hsmall₃
  have h8 {γ : ℝ} (hγ : γ ≤ g₃) : 8 * γ ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_left hγ (by norm_num)).trans h8₃
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro c1 hc1 hcK
  refine ⟨γ₀, lt_min hg₃ (lt_min hg₁ hg₂), ?_, hsmall (min_le_left _ _), h8 (min_le_left _ _), ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans h32
  intro γ hg hγ P hP ν m h₀ hm h h₄ hh₀ hh₀'
  have hg₁' : γ ≤ g₁ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₂' : γ ≤ g₂ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg₃' : γ ≤ g₃ := hγ.trans (min_le_left _ _)
  have hr : IsContractionRegime γ Creg := ⟨hg, hCreg, hsmall hg₃', h8 hg₃'⟩
  have hh : 4 * h₀ ≤ h := by
    have H : 4 * (h₀ : ℝ) ≤ (h : ℝ) := by linarith only [hh₀']
    exact_mod_cast H
  have hblock : Energy.IsActiveEnergyBlock γ cstar ν K⁻¹ m c1 h₀ :=
    ⟨⟨hg, hcstar, hm⟩, hc1, hcK, h₄, hh₀, hh⟩
  have hh₀n : 0 ≤ h₀ := by omega
  have h₀h : h₀ ≤ h := by omega
  let e : Vec d := Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
  have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot, Pi.single_apply]
  have hen : ‖HilbertVec.ofVec e‖ = 1 := by
    have hs := HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec e)
    change ‖HilbertVec.ofVec e‖ ^ 2 = vecNormSq e at hs
    rw [he] at hs
    nlinarith only [hs, norm_nonneg (HilbertVec.ofVec e)]
  obtain ⟨F, Ft, hF, hFt⟩ := reinsertion_exists_stationary_block_family hP ν m h h₀ hh₀n h₀h e
  let χ (x : Vec d) := (1 / 2 : ℝ) * ζ (((3 : ℝ) ^ m)⁻¹ • x)
  obtain ⟨hc, hχc, _, hχs, hχm, hχB⟩ := Hχ m
  have hS := HS γ hg hg₁' hr P hP ν m c1 h₀ hblock e hen F Ft hF hFt χ hc hχc hχs hχm B hB.le hχB
  obtain ⟨hM₁, hM₂⟩ := HM γ hg hg₂' hr P hP ν m c1 h₀ hblock e hen F Ft hF hFt
    χ hc hχc hχs hχm B hB.le hχB
  let ρ := Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)
  let hk := reinsertion_block_skew_class hP m h h₀ hh₀n h₀h none
  refine ⟨ρ, hk, ?_⟩
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let x := γ * (h₀ : ℝ)
  let A := B * Cs * x * σ
  let B' := B * Cm * x * σ
  have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast hh₀n)
  have hσ := (effectiveDiffusivity P hP m ν).2
  let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP (m + h) ⟨v, hv⟩ : ℝ) else 0
  change ENNReal.ofReal |ν.1 * derivWithin S (Set.Ioi 0) ν.1 -
    Interfaces.Omit.omittedStationaryPairing hP hk ν e| ≤ _
  rw [reinsertion_pairing_difference_eq_inner hP ν m h h₀ hh₀n h₀h e he F Ft hF hFt hk]
  refine (reinsertion_pairing_sum (A := A) (B := B')
    (by dsimp only [A]; positivity) (by dsimp only [B']; positivity) (hS false) (hS true) hM₁ hM₂).trans_eq ?_
  congr 2
  dsimp only [A, B', C, x]
  ring

end SpontaneousStochasticity.Reinsert
