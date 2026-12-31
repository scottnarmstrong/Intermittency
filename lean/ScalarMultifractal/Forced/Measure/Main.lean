module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Inviscid.Bridge.Diffusivity
import ScalarMultifractal.Forced.Measure.Exists
import ScalarMultifractal.Forced.Measure.Mass
import ScalarMultifractal.Forced.Measure.Positive

/-!
# Lemma 13.1(b), (c), (d)

`sections/14-forced.tex:34-42`, in one statement for the shell model: the dissipation measure `μ_θ`
of the forced scalar, its deterministic sequence of viscosities, its mass and its positivity. The
resolvents are those of the reversed shells `-ω`. For a measure given only by its characterization
see `ae_dissipationMeasure_unique`, `exists_seq_ae_tendsto_dissipation`,
`aemeasurable_dissipationMeasure`, `ae_dissipationMeasure_univ` and
`ae_integral_dissipationMeasure_pos`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Topology

namespace ScalarMultifractal.Forced

/-- **Lemma 13.1(b), (c), (d).** `μ_θ` is the limit in probability of the measures `ν|∇θ^ν|² dx`,
and by `ae_dissipationMeasure_unique` it is the only one up to a null event. For `γ ≤ γ₀(d, c_*)`,
`λ > 0` and `f ∈ C₀ ∩ L²` there are viscous resolvents `g^ν` at the reversed shells, a finite random
measure `μ_θ` and a deterministic sequence `ν_j ↓ 0` such that `∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in
probability as `ν ↓ 0` for `χ ∈ C_c^∞`; `μ_θ(B)` is measurable for the completed law, for every
Borel set `B`; and almost surely (b) `∫ χ ν_j|∇θ^{ν_j}|² → ∫ χ dμ_θ` for all `χ ∈ C_c`, (c)
`μ_θ(ℝ^d) = ⟨f, θ⟩ - λ ‖θ‖₂² ≤ λ⁻¹ ‖f‖₂²`, (d) `∫ χ dμ_θ > 0` for every `χ ≥ 0` in `C_c^∞` such that
`f` is not constant on a connected component of `{χ > 0}`. -/
theorem forcedScalar_dissipationMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∃ (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (μ : (ℤ → ShellField d) →
          Measure (Vec d))
      (νs : ℕ → {v : ℝ // 0 < v}),
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) ∧
      (∀ ω, IsFiniteMeasure (μ ω)) ∧
        (∀ B, MeasurableSet B → AEMeasurable (fun ω ↦ μ ω B) M.P.toMeasure) ∧
      StrictAnti νs ∧ Tendsto (fun j ↦ (νs j).1) atTop (𝓝 0) ∧
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) fun ω ↦ ∫ x, χ x ∂μ ω) ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
          Tendsto (fun j ↦ ∫ x, χ x * ((νs j).1 * ‖(g (νs j) ω).2 x‖ ^ 2)) atTop
            (𝓝 (∫ x, χ x ∂μ ω))) ∧
        (let θ : Vec d → ℝ :=
          inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
            (MemLp.toLp f (hf.restrict _));
        (μ ω).real univ = (∫ x, f x * θ x) - lam * ∫ x, θ x ^ 2) ∧
        (μ ω).real univ ≤ lam⁻¹ * ∫ x, f x ^ 2 ∧
        ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → (∀ x, 0 ≤ χ x) →
          ∀ x₀, 0 < χ x₀ →
          (¬∃ c : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {y | 0 < χ y} x₀), f y = c) →
          0 < ∫ x, χ x ∂μ ω := by
  obtain ⟨γ1, h1, h1', H1⟩ := exists_dissipationMeasure d hd cstar hcstar
  obtain ⟨γ2, h2, -, H2⟩ := ae_dissipationMeasure_univ d hd cstar hcstar
  obtain ⟨γ3, h3, -, H3⟩ := ae_integral_dissipationMeasure_pos d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1', ?_⟩
  intro γ hγ hle M hM lam hlam f hfc hf0 hf
  simp only [le_min_iff] at hle
  have hP := IntermittentField.ivbridge_shellLaw M hM hcstar
  obtain ⟨g, hg⟩ := exists_viscousResolvent_family hd hγ hP hlam
    (MemLp.toLp f (hf.restrict (univ : Set (Vec d))))
  obtain ⟨μ, νs, hfin, hm, hanti, hν, H1⟩ := H1 γ hγ hle.1 M.P hP lam hlam f hfc hf0 hf
  obtain ⟨hlim, hseq⟩ := H1 g hg
  refine ⟨g, μ, νs, hg, hfin, hm, hanti, hν, hlim, ?_⟩
  filter_upwards [hseq, H2 γ hγ hle.2.1 M.P hP lam hlam f hfc hf0 hf g μ hg (.of_forall hfin) hlim,
    H3 γ hγ hle.2.2 M.P hP lam hlam f hfc hf0 hf g μ hg (.of_forall hfin) hlim] with ω h4 h5 h6
  exact ⟨h4, h5.1, h5.2.2, h6⟩

end ScalarMultifractal.Forced
