module

public import IntermittentField.Inviscid.MeasureProps.Props.Conv
public import IntermittentField.Inviscid.Measure.FacesMom.Main
import IntermittentField.Inviscid.Limit.Dict

/-!
# The cube clause of Theorem 3.1(d)

For `γ ≤ γ_A`, an energy measure `μ` of `M` and every sup-ball `Q = B(c, r) ⊆ D̄`: the second
convergence of (e.A.measure), `(ν/σ̄_0(ν)) ∫_Q JᵗJ → μ(Q)` in `L^p(ℙ)` for every `p > 0`, and
`μ_ω(∂Q) = 0` almost surely (`ivprop_cube_clause`). The inputs are `ivmeasA_faces_moments`
(`‖τ^ν(N_δ(∂Q))‖_{L^p} ≤ C_p (δ^{2α-1} + δ^{c_p})`) and the `L^p` transfer of `Props.Mu`/`Props.Conv`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **The cube clause of Theorem 3.1(d)** (the second convergence of (e.A.measure) on balls, and
`μ(∂Q) = 0`), for every energy measure and `γ ≤ γ_A`. -/
theorem ivprop_cube_clause (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ (c : Vec d) (r : ℝ), 0 < r → ball c r ⊆ closure (cube (0 : Vec d) 0) →
        (∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
          (matrixOperatorNorm ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) •
            (Matrix.of fun a b ↦ ∫ x in ball c r,
              ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
            μ ω (ball c r)) ^ p) ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (ball c r)) = 0 := by
  have := ivlim_neBot
  obtain ⟨C1, Ctail, hC1, hCt, h⟩ := ivmeasA_faces_moments d cstar hc
  obtain ⟨γA, hγA, h⟩ := h Ctail le_rfl
  refine ⟨γA, hγA, fun γ hγ hγ' M hM hrot μ hμ c r hr hQ ↦ ?_⟩
  obtain ⟨hα, hmom⟩ := h γ hγ hγ'
  have hα' : (3 : ℝ) / 4 ≤ ivpre_alpha Ctail γ := by unfold ivpre_alpha; linarith
  -- the face moments, with the error function `ε_p(δ)`
  have key (p : ℝ) (hp : 1 ≤ p) : ∃ ε : ℝ → ℝ≥0∞, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ν : {v : ℝ // 0 < v}) (δ : ℝ), 0 < δ → ivprop_lp M.P.toMeasure p
        (fun ω ↦ ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ)) ≤ ε δ := by
    obtain ⟨Cp, hCp, hb⟩ := hmom p hp
    have hp0 : 0 < p := by linarith
    refine ⟨fun δ ↦ ENNReal.ofReal (Cp * (δ ^ (2 * ivpre_alpha Ctail γ - 1) +
      δ ^ (1 / (2 * p * Real.log 3)))), ?_, fun ν δ hδ ↦ hb M hM hrot ν c r hr δ hδ⟩
    have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (2 * ivpre_alpha Ctail γ - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (2 * ivpre_alpha Ctail γ - 1)
        (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ δ ^ (1 / (2 * p * Real.log 3))) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (1 / (2 * p * Real.log 3))
        (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := (h1.add h2).const_mul Cp
    rw [add_zero, mul_zero] at h3
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h3
    rwa [ENNReal.ofReal_zero] at this
  have hmeasQ : ∀ p : ℝ, 1 ≤ p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
      (ivprop_S (ivprop_AQ M ν (ball c r) ω - μ ω (ball c r))) ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := fun p hp ↦ by
    obtain ⟨ε, hε0, hε⟩ := key p hp
    have hp0 : 0 < p := by linarith
    have := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp (ivprop_ball_lp M hμ hQ hp hε0 hε)
    rw [ENNReal.zero_rpow_of_pos hp0] at this
    refine this.congr fun ν ↦ ?_
    simp only [Function.comp, ivprop_lp]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · -- reduce to the entrywise size, and to `p = 1` for `p < 1`
    have hle (ν : {v : ℝ // 0 < v}) : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm ((ν.1 /
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • (Matrix.of fun a b ↦ ∫ x in ball c r,
          ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) - μ ω (ball c r)) ^ p)
        ∂M.P.toMeasure ≤ ∫⁻ ω, ENNReal.ofReal (ivprop_S (ivprop_AQ M ν (ball c r) ω -
          μ ω (ball c r))) ^ p ∂M.P.toMeasure := by
      refine lintegral_mono fun ω ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (ivprop_opNorm_le_S _)) hp.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hle
    rcases le_or_gt 1 p with h1 | h1
    · exact hmeasQ p h1
    · -- Jensen for `p < 1`
      have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp (by
        simpa only [ENNReal.rpow_one] using hmeasQ 1 le_rfl)
      rw [ENNReal.zero_rpow_of_pos hp] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le) fun ν ↦ ?_
      have hμQ : Measurable fun ω ↦ μ ω (ball c r) := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hμ.2.1 _ measurableSet_ball))
      have := ivprop_lintegral_rpow_le (P := M.P.toMeasure) (f := fun ω ↦ ENNReal.ofReal
        (ivprop_S (ivprop_AQ M ν (ball c r) ω - μ ω (ball c r)))) ((ivprop_continuous_S.measurable.comp
        ((ivprop_measurable_AQ M ν hQ).sub hμQ)).ennreal_ofReal.aemeasurable) hp h1.le
      exact this
  · obtain ⟨ε, hε0, hε⟩ := key 1 le_rfl
    exact ivprop_frontier_null M hμ hr hε0 hε

end IntermittentField
