module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Flat.Every.NoFlat
public import QuenchedIntermittency.Flat.Every.Osc

/-! # Corollary 3.8(c) from Theorem 3.7 (`07-flat.tex:112`, `01-statements.tex:209–215`)

Conditional on the conclusion `hT37` of `no_flat_zones`: `ξ·M_γ(Q)ξ > 0` and `u⁰_0[ξ]` non-constant
on `Q` for every unit `ξ`, almost surely; the infima over `ξ` are minima over the compact sphere, so
the events of (e.every.tail) decrease to null events. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

/-- **Corollary 3.8(c) given Theorem 3.7**: the statement of `tendsto_prob_degenerate`, with the
conclusion `hT37` of `no_flat_zones` as hypothesis. -/
theorem qievery_tendsto_prob_degenerate_of (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hT37 : haveI : NeZero d := ⟨by omega⟩
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) < ε}) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := qievery_noflat_zero d hd cstar hcstar hT37
  obtain ⟨γ₂, hγ₂, h₂⟩ := Flat.qievery_tendsto_prob_oscillation d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot hAN μ hμ c r hr hB ↦ ?_⟩
  let V : TopologicalSpace.Opens (Vec d) := ⟨Metric.ball c r, Metric.isOpen_ball⟩
  have hae := h₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot hAN μ hμ
  have hne : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      (¬ ∃ a : ℝ, ∀ x ∈ Metric.ball c r, inviscidSolution 0 ξ ω x = a) ∧
        0 < vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) := by
    filter_upwards [hae] with ω hω ξ hξ
    exact hω ξ hξ V ⟨c, Metric.mem_ball_self hr⟩ hB
  refine ⟨?_, h₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot c r hr hB
    (hne.mono fun ω hω ξ hξ ↦ (hω ξ hξ).1)⟩
  have hmeas : ∀ ξ : Vec d, Measurable fun ω ↦ vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ) :=
    fun ξ ↦ by
      have hc : Continuous fun A : Mat d ↦ vecDot ξ (matVecMul A ξ) := by
        unfold vecDot matVecMul; fun_prop
      exact hc.measurable.comp (hμ.2.1 _ Metric.isOpen_ball.measurableSet)
  refine Flat.qievery_tendsto_measure_inf_lt (P := M.P.toMeasure)
    (S := {ξ : Vec d | Book.Ch02.vecNorm ξ = 1}) Flat.qievery_isCompact_sphere
    (G := {ω | ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      (¬ ∃ a : ℝ, ∀ x ∈ Metric.ball c r, inviscidSolution 0 ξ ω x = a) ∧
        0 < vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ)})
    (ae_iff.1 hne)
    (q := fun ω ξ ↦ vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ))
    (qk := fun _ ω ξ ↦ vecDot ξ (matVecMul (μ ω (Metric.ball c r)) ξ))
    (fun _ ξ ↦ hmeas ξ) (fun _ _ _ ↦ tendsto_const_nhds) ?_ ?_
  · intro ω _
    unfold vecDot matVecMul; fun_prop
  · intro ω hω ξ hξ
    exact (hω ξ hξ).2

end

end QuenchedIntermittency
