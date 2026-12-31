module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
import QuenchedIntermittency.Ext.UpdB.Strain.AxialSpec
import Mathlib.Probability.Moments.Basic

/-! # Uniform perturbation of the profile argument

The convex secant to twice the order controls a small relative perturbation.
The exponential-square bound makes this control uniform over the laws.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Set

namespace QuenchedIntermittency.OrderActive

variable {d : ℕ} [NeZero d]

/-- On a compact positive interval of orders, the profile has a positive
floor and tolerates a uniformly small increase of its argument. -/
theorem exists_activeProfile_orderSlack (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε : ℝ}
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε : 0 < ε) :
    ∃ U₀ τ : ℝ, 0 < U₀ ∧ 0 < τ ∧ τ ≤ 1 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
        ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
          let ρ := ShellField.zeroShellLaw M.P
          have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
          ∀ lam ∈ Set.Icc Λ₀ Λ₁,
            U₀ ≤ strainProfile cstar ρ hρ lam ∧
            ∀ t ∈ Set.Icc 0 ((1 + τ) * lam),
              strainProfile cstar ρ hρ t ≤ (1 + ε) * strainProfile cstar ρ hρ lam := by
  obtain ⟨C, hC, hprop⟩ := axialStrain_properties d hd cstar hcstar
  let a := Real.log 3 / (2 * (d + 2))
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let U₀ := Real.logb 3 (1 + a * Λ₀ ^ 2)
  have hU₀ : 0 < U₀ := Real.logb_pos (by norm_num)
    (lt_add_of_pos_right _ (mul_pos ha (sq_pos_of_pos hΛ₀)))
  let B := Real.logb 3 (2 * Real.exp (C * Λ₁ ^ 2))
  have hΛ₁ := hΛ₀.trans_le hΛ
  have hB : 0 < B := by
    refine Real.logb_pos (by norm_num) ?_
    have h := Real.one_le_exp (by positivity : 0 ≤ C * Λ₁ ^ 2)
    linarith only [h]
  let τ := min 1 (ε * U₀ / B)
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτB : τ * B ≤ ε * U₀ := (le_div_iff₀ hB).1 (min_le_right _ _)
  refine ⟨U₀, τ, hU₀, hτ, hτ₁, fun γ hγ hγ₁ M hM hRot lam hlam ↦ ?_⟩
  let ρ := ShellField.zeroShellLaw M.P
  let hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
  let Υ := strainProfile cstar ρ hρ
  let X := axialStrain (d := d) cstar hcstar.1
  obtain ⟨-, hExp, hpos, -, -, hSq, hSqBound, -, -, -, -, hConv, hLower, -, -⟩ :=
    hprop γ hγ hγ₁ M hM hRot
  change U₀ ≤ Υ lam ∧ ∀ t ∈ Icc 0 ((1 + τ) * lam), Υ t ≤ (1 + ε) * Υ lam
  have hnonneg (t : ℝ) : 0 ≤ Υ t :=
    (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity : 0 ≤ a * t ^ 2))).trans
      (hLower t)
  have hlam₀ := hΛ₀.trans_le hlam.1
  have hfloor : U₀ ≤ Υ lam := by
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity : 0 < 1 + a * Λ₀ ^ 2)
      (by gcongr; exact hlam.1)).trans (hLower lam)
  have hupper : Υ (2 * lam) ≤ B := by
    change Real.logb 3 (∫ j, Real.exp ((2 * lam) * X j) ∂ρ.toMeasure) ≤ B
    refine Real.logb_le_logb_of_le (by norm_num) (hpos _) ?_
    have hpoint (j : ShellField d) :
        (2 * lam) * X j ≤ X j ^ 2 / C + C * Λ₁ ^ 2 := by
      have h := sq_nonneg (X j - C * lam)
      have hk := mul_nonneg hC.le (sub_nonneg.mpr (pow_le_pow_left₀ hlam₀.le hlam.2 2))
      have hk' := mul_nonneg hC.le hk
      have hx : (2 * lam) * X j - C * Λ₁ ^ 2 ≤ X j ^ 2 / C :=
        (le_div_iff₀ hC).2 (by nlinarith only [h, hk'])
      linarith only [hx]
    calc
      _ ≤ ∫ j, Real.exp (C * Λ₁ ^ 2) * Real.exp (X j ^ 2 / C) ∂ρ.toMeasure := by
        refine integral_mono (hExp _) (hSq.const_mul _) fun j ↦ ?_
        rw [← Real.exp_add, add_comm]
        exact Real.exp_le_exp.mpr (hpoint j)
      _ ≤ _ := by
        rw [integral_const_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hSqBound (Real.exp_pos _).le
  have hzero : Υ 0 = 0 := by
    simp [Υ, strainProfile]
  have hmono : MonotoneOn Υ (Ici 0) := by
    intro x hx y _ hxy
    by_cases hy : y = 0
    · have h : x = 0 := le_antisymm (hy ▸ hxy) hx
      rw [h, hy]
    have hy₀ : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy)
    let w := x / y
    have hw₀ : 0 ≤ w := div_nonneg hx hy₀.le
    have hw₁ : w ≤ 1 := (div_le_one hy₀).2 hxy
    have h := hConv.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ y)
      (sub_nonneg.mpr hw₁) hw₀ (sub_add_cancel 1 w)
    change Υ ((1 - w) * 0 + w * y) ≤ (1 - w) * Υ 0 + w * Υ y at h
    simp only [mul_zero, zero_add, hzero] at h
    rw [show w * y = x from div_mul_cancel₀ _ hy] at h
    exact h.trans (mul_le_of_le_one_left (hnonneg y) hw₁)
  refine ⟨hfloor, fun t ht ↦ (hmono ht.1 (by show 0 ≤ (1 + τ) * lam; positivity) ht.2).trans ?_⟩
  have h := hConv.convexOn.2 (mem_univ lam) (mem_univ (2 * lam))
    (sub_nonneg.mpr hτ₁) hτ.le (sub_add_cancel 1 τ)
  simp only [smul_eq_mul] at h
  rw [show (1 - τ) * lam + τ * (2 * lam) = (1 + τ) * lam by ring] at h
  calc
    _ ≤ (1 - τ) * Υ lam + τ * Υ (2 * lam) := h
    _ ≤ Υ lam + τ * B := add_le_add (mul_le_of_le_one_left (hnonneg lam) (by linarith))
      (mul_le_mul_of_nonneg_left hupper hτ.le)
    _ ≤ (1 + ε) * Υ lam := by
      have h := hτB.trans (mul_le_mul_of_nonneg_left hfloor hε.le)
      linarith only [h]

end QuenchedIntermittency.OrderActive
