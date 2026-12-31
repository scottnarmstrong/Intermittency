module

public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs

/-! # The thresholds of Step 9

`sections/12-order.tex:527-531` and `538-539` (Steps 9a and 9b of the proof of Theorem 3.19): the orders
`λγ^{-1/2}` lie in `[2, γ^{-3/4}]` for small `γ`, and there the exponents are within a factor `1 ± η` of the
profile, by Step 6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- For small `γ` the orders `aγ^{-1/2}` and `bγ^{-1/2}` lie strictly between `2` and `γ^{-3/4}`. -/
theorem exists_order_range_threshold {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      2 < a * γ ^ (-(1 / 2 : ℝ)) ∧ b * γ ^ (-(1 / 2 : ℝ)) < γ ^ (-(3 / 4 : ℝ)) := by
  have key (K : ℝ) {s : ℝ} (hs : 0 < s) :
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → K < γ ^ (-s) := by
    have hK : 0 < |K| + 1 := by positivity
    refine ⟨(|K| + 1) ^ (-s)⁻¹, by positivity, fun γ hγ hle ↦ ?_⟩
    have h := Real.rpow_le_rpow_of_nonpos hγ hle (neg_nonpos.2 hs.le)
    rw [← Real.rpow_mul hK.le, inv_mul_cancel₀ (neg_ne_zero.2 hs.ne'), Real.rpow_one] at h
    exact ((le_abs_self K).trans_lt (lt_add_one _)).trans_le h
  obtain ⟨γ₁, hγ₁, h₁⟩ := key (2 / a) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨γ₂, hγ₂, h₂⟩ := key b (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ⟨?_, ?_⟩⟩
  · exact (div_lt_iff₀' ha).1 (h₁ γ hγ (hle.trans (min_le_left _ _)))
  · rw [show (-(3 / 4 : ℝ)) = -(1 / 4) + -(1 / 2) by norm_num, Real.rpow_add hγ]
    exact mul_lt_mul_of_pos_right (h₂ γ hγ (hle.trans (min_le_right _ _)))
      (Real.rpow_pos_of_pos hγ _)

/-- (e.ord9.prof) with its threshold `γ_{I,η}`, `I = [Λ₀, Λ₁]`: one threshold serves every law. For
`γ ≤ γ_{I,η}` and `λ ∈ I` the order `λγ^{-1/2}` lies in `[2, γ^{-3/4}]`, and the exponent there lies in
`[(1 - η)Υ(λ), (1 + η)Υ(λ)]`. -/
theorem exponent_profile_bounds_of_lower_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ < Λ₁ → ∀ η : ℝ, 0 < η → η < 1 / 2 →
    ∃ γI : ℝ, 0 < γI ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γI →
      (∀ t ∈ Set.Icc Λ₀ Λ₁, t * γ ^ (-(1 / 2 : ℝ)) ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ)))) ∧
      ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ)
        (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ → ∀ t ∈ Set.Icc Λ₀ Λ₁,
        (∃ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x) ∧
        ∀ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x →
          (1 - η) * strainProfile cstar ρ hρ t ≤ x ∧ x ≤ (1 + η) * strainProfile cstar ρ hρ t := by
  have : NeZero d := ⟨by omega⟩
  intro Λ₀ Λ₁ hΛ₀ hΛ η hη hη₁
  obtain ⟨_, -, -, γ₁, hγ₁, -, -, H⟩ := hlow Λ₀ Λ₁ hΛ₀ hΛ η hη hη₁
  obtain ⟨γ₂, hγ₂, hrange⟩ := exists_order_range_threshold hΛ₀ Λ₁
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := hrange γ hγ (hle.trans (min_le_right _ _))
    have hc : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ.le _
    exact ⟨h₁.le.trans (mul_le_mul_of_nonneg_right ht.1 hc),
      (mul_le_mul_of_nonneg_right ht.2 hc).trans h₂.le⟩
  · rintro ρ hρ M hM hrot rfl t ht
    exact ((H γ hγ (hle.trans (min_le_left _ _)) M hM hrot).2 t ht).2

end QuenchedIntermittency
