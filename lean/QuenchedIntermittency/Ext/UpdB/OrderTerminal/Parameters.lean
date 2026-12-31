module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The parameters of the terminal order

`sections/12-order.tex:559-563` (Step A1 of the proof of Corollary 3.20), as real analysis on a
profile `Υ`: the relative errors `η₁`, `η₂` and the two coefficients `λ₁ < λ₂` just below `Λ_c`.
-/

public section

open Filter Topology Set

namespace QuenchedIntermittency

/-- A strict inequality leaves room for a small relative error on both sides. -/
private theorem eventually_relative_error_lt {x y : ℝ} (h : x < y) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, (1 + η) * x < (1 - η) * y := by
  have hc : Continuous fun η : ℝ ↦ (1 - η) * y - (1 + η) * x := by fun_prop
  have h₀ : 0 < (1 - (0 : ℝ)) * y - (1 + 0) * x := by linarith only [h]
  exact ((hc.tendsto 0).eventually_const_lt h₀ |>.filter_mono nhdsWithin_le_nhds).mono
    fun η hη ↦ sub_pos.1 hη

/-- Step A1 (`12-order.tex:559-563`): `η₁ ≤ ε` separates the slope `δ = Υ′(Λ_c)` from the chords
`x₋ < δ < x₊` (at `t₋` and `t₊`), and for some `Λ₋ ≤ λ₁ < λ₂ < Λ_c` and `η₂ ≤ η₁` the secant slope
of any values within a relative error `η₂` of `Υ(λ₁)`, `Υ(λ₂)` is at least `(1 - η₁)δ`. -/
theorem exists_terminal_parameters {Υ : ℝ → ℝ} {Λ Λm δ ε xm xp : ℝ} (hΛ : Λm < Λ)
    (hΥ : HasDerivAt Υ δ Λ) (hδ : 0 < δ) (hε : 0 < ε) (hxm : xm < δ) (hxp : δ < xp) :
    ∃ η₁ η₂ a b : ℝ, 0 < η₁ ∧ η₁ ≤ ε ∧ (1 + η₁) * xm < (1 - η₁) * δ ∧
      (1 + η₁) * δ < (1 - η₁) * xp ∧ 0 < η₂ ∧ η₂ ≤ η₁ ∧ Λm ≤ a ∧ a < b ∧ b < Λ ∧
      ∀ x y : ℝ, (1 - η₂) * Υ b ≤ x → y ≤ (1 + η₂) * Υ a →
        (1 - η₁) * δ ≤ (x - y) / (b - a) := by
  obtain ⟨η₁, ⟨h₁, h₂⟩, hη₁, hη₁ε⟩ := ((eventually_relative_error_lt hxm).and
    (eventually_relative_error_lt hxp) |>.and (Ioc_mem_nhdsGT hε)).exists
  have hlt : (1 - η₁) * δ < δ := by linarith only [mul_pos hη₁ hδ]
  -- first `a` close to `Λ`, then `b` close to `Λ`
  have hs : Tendsto (slope Υ Λ) (𝓝[<] Λ) (𝓝 δ) :=
    (hasDerivAt_iff_tendsto_slope.1 hΥ).mono_left (nhdsWithin_mono Λ fun _ h ↦ ne_of_lt h)
  obtain ⟨a, haδ, hma, haΛ⟩ := ((hs.eventually_const_lt hlt).and (Ioo_mem_nhdsLT hΛ)).exists
  have hb : Tendsto (fun b ↦ (Υ b - Υ a) / (b - a)) (𝓝[<] Λ) (𝓝 (slope Υ Λ a)) := by
    rw [slope_comm, slope_def_field]
    exact ((hΥ.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_pos.2 haΛ).ne').tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨b, hbδ, hab, hbΛ⟩ := ((hb.eventually_const_lt haδ).and (Ioo_mem_nhdsLT haΛ)).exists
  have hba : 0 < b - a := sub_pos.2 hab
  have hG : Continuous fun η : ℝ ↦ ((1 - η) * Υ b - (1 + η) * Υ a) / (b - a) := by fun_prop
  have hG₀ : (1 - η₁) * δ < ((1 - (0 : ℝ)) * Υ b - (1 + 0) * Υ a) / (b - a) := by
    simpa only [sub_zero, add_zero, one_mul] using hbδ
  obtain ⟨η₂, hη₂, h₂₀, h₂₁⟩ := (((hG.tendsto 0).eventually_const_lt hG₀).filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT hη₁)).exists
  exact ⟨η₁, η₂, a, b, hη₁, hη₁ε, h₁, h₂, h₂₀, h₂₁, hma.le, hab, hbΛ, fun x y hx hy ↦
    hη₂.le.trans (div_le_div_of_nonneg_right (sub_le_sub hx hy) hba.le)⟩

end QuenchedIntermittency
