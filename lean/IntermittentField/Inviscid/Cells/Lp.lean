module

public import IntermittentField.Inviscid.Limit.Bounds
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-!
# `L^p` convergence of the oscillation (07:116-125)

For every `p > 0`, `E ‖osc_ν‖_{L^∞(□_0)}^p → 0` as `ν ↓ 0`, where `osc_ν` is the oscillation of `ν ↦ u^ν_0[ξ]`
(`ivlim_osc`). For `p ≥ 1` this is (e.A.osc) (`ivlim_osc_all`); for `p < 1` it follows by Hölder from `p = 1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- For every `p > 0` and slope `ξ`, `∫⁻ osc^p → 0` as `ν ↓ 0`. -/
theorem ivcells_tendsto_lintegral_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d) (p : ℝ), 0 < p →
        Tendsto (fun ν : ℝ ↦ ∫⁻ ω, ivlim_osc 0 ξ ω ν ^ p ∂M.P.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γ1, hγ1, hosc⟩ := ivlim_osc_all d hd cstar hc.1
  obtain ⟨γ2, hγ2, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hc
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle M hM hrot ξ ↦ ?_⟩
  obtain ⟨κ', C, hκ, hb⟩ := hosc γ hγ (hle.trans (min_le_left _ _))
  have hs : ∀ m : ℤ, ∃ s : ℝ, 0 < s ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 s) :=
    fun m ↦ (hsig γ hγ (hle.trans (min_le_right _ _)) M hM hrot m).exists
  choose s₀ hs₀ hs₁ using hs
  have h1 : ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun ν : ℝ ↦ ∫⁻ ω, ivlim_osc 0 ξ ω ν ^ p ∂M.P.toMeasure) (𝓝[>] 0) (𝓝 0) := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hκp : 0 < κ' / p := div_pos hκ.1 hp0
    have hB : Tendsto (fun ν : ℝ ↦ ENNReal.ofReal (C * (3 : ℝ) ^ (0 : ℤ) * vecNorm ξ * (ν / s₀ 0) ^ (κ' / p)))
        (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ ↦ C * (3 : ℝ) ^ (0 : ℤ) * vecNorm ξ * (x / s₀ 0) ^ (κ' / p)) 0 :=
        continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const (Or.inr hκp.le))
      have := ENNReal.tendsto_ofReal (hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      simpa [Real.zero_rpow hκp.ne'] using this
    have hY : Tendsto (fun ν : ℝ ↦ (∫⁻ ω, ivlim_osc 0 ξ ω ν ^ p ∂M.P.toMeasure) ^ (1 / p))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [Ioc_mem_nhdsGT (hs₀ 0)] with ν hν
      exact hb M hM hrot s₀ hs₁ 0 ξ ⟨ν, hν.1⟩ hν.2 p hp
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp hY
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    refine h2.congr fun ν ↦ ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  intro p hp
  rcases le_or_gt 1 p with h | h
  · exact h1 p h
  · have h2 := h1 1 le_rfl
    have h3 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h2
    rw [ENNReal.zero_rpow_of_pos hp] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hm := ivlim_measurable_osc ξ ν
    have := ENNReal.lintegral_mul_norm_pow_le (μ := M.P.toMeasure) (f := fun ω ↦ ivlim_osc 0 ξ ω ν)
      (g := fun _ ↦ 1) hm.aemeasurable aemeasurable_const hp.le (sub_nonneg.2 h.le) (by ring)
    simpa [ENNReal.rpow_one] using this

end IntermittentField
