module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Inviscid.Bridge.Diffusivity
import ScalarMultifractal.Forced.Joint.Family
import ScalarMultifractal.Forced.Joint.Functions
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Measure.Converge
import ScalarMultifractal.Forced.Measure.Exists
import ScalarMultifractal.Forced.Measure.Main
import ScalarMultifractal.Forced.Measure.Mass
import ScalarMultifractal.Forced.Rates.Event
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.UpperRate.Version
import SpontaneousStochasticity.Shell.Actions

/-!
# The forced scalar, the viscous scalars and the dissipation measure: existence and uniqueness

`sections/14-forced.tex:9-15` and parts of Lemma 13.1(a), (b), (c) (`:34-42`): existence,
uniqueness, measurability and bounds, without the locally uniform convergence and the formula for
the mass. The forced scalar `θ`, the viscous scalars `θ^ν = u ν`, their gradients `g ν` and the
dissipation measure `μ_θ` are described by their properties, written out for functions: `θ` is the
continuous version of the inviscid resolvent at the reversed shells `-ω`; for all `ν > 0`, `u ν` and
`g ν` solve `λ u - ∇·(ν Id + k̂) g = f`, `g = ∇u`, with the stream `k̂` of `-ω`; and
`∫ χ ν|g ν|² → ∫ χ dμ_θ` in probability as `ν ↓ 0` for every `χ ∈ C_c^∞`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

/-- For every law there is a family of continuous versions of the inviscid resolvent at the reversed
shells. -/
private theorem exists_forcedScalar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∃ θ : ShellSequence d → Vec d → ℝ, ∀ᵐ ω ∂P.toMeasure, Continuous (θ ω) ∧
      θ ω =ᵐ[volume] (inviscidResolvent hd hγ
      (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) := by
  obtain ⟨γ0, h0, h1, H⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  refine ⟨γ0, h0, h1, fun γ hγ hle P hP lam hlam f hfc hf0 hf ↦ ⟨fun ω ↦ Classical.epsilon fun θ ↦
    Continuous θ ∧
    θ =ᵐ[volume]
      (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) :
      Vec d → ℝ), ?_⟩⟩
  filter_upwards [(Shell.measurePreserving_negate hP).quasiMeasurePreserving.ae (H γ hγ hle P hP)]
    with ω ⟨_, h⟩
  obtain ⟨θ, _, h1, h2, -⟩ := h lam hlam f hfc hf0 hf
  exact Classical.epsilon_spec (p := fun θ : Vec d → ℝ ↦ Continuous θ ∧
    θ =ᵐ[volume] (inviscidResolvent hd hγ
    (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) ⟨θ, h1, h2⟩

/-- **The objects of the forced scalar exist and are unique**
(`sections/14-forced.tex:9-15, 34-42`). For `γ ≤ γ₀(d, c_*)`, every law, `λ > 0` and
`f ∈ C₀(ℝ^d) ∩ L²(ℝ^d)` there are `θ`, `θ^ν = u ν`, `∇θ^ν = g ν` and finite measures `μ_θ` with the
properties of the module docstring. For every such family:
* another one has almost surely the same `θ`, the same `μ_θ` and, for all `ν > 0` at once, the same
  `u ν` and `g ν` almost everywhere;
* almost surely `|θ| ≤ λ⁻¹ sup |f|` and `μ_θ(ℝ^d) ≤ λ⁻¹ ‖f‖₂²`;
* `∫ χ dμ_θ` and `∫ χ ν|∇θ^ν|²` are measurable for the completed law. -/
theorem forcedScalar_objects (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    (∃ (θ : (ℤ → ShellField d) → Vec d → ℝ) (u : ℝ → (ℤ → ShellField d) → Vec d → ℝ)
      (g : ℝ → (ℤ → ShellField d) → Vec d → Vec d) (μθ : (ℤ → ShellField d) → Measure (Vec d)),
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, Continuous (θ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
          (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
        ∀ ν : ℝ, 0 < ν → MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
          ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
            lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
              (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) = ∫ x, f x * φ x) ∧
      (∀ ω, IsFiniteMeasure (μθ ω)) ∧
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0)
          (fun ω ↦ ∫ x, χ x ∂μθ ω)) ∧
    ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ) (u : ℝ → (ℤ → ShellField d) → Vec d → ℝ)
      (g : ℝ → (ℤ → ShellField d) → Vec d → Vec d) (μθ : (ℤ → ShellField d) → Measure (Vec d)),
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, Continuous (θ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
          (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
        ∀ ν : ℝ, 0 < ν → MemLp (u ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g ν ω x i) 2 volume) ∧
          ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∀ i, ∫ x, u ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g ν ω x i * φ x) ∧
            lam * (∫ x, u ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
              (ν • g ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g ν ω x)) = ∫ x, f x * φ x) →
      (∀ ω, IsFiniteMeasure (μθ ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0)
          (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      (∀ (θ' : (ℤ → ShellField d) → Vec d → ℝ) (u' : ℝ → (ℤ → ShellField d) → Vec d → ℝ)
        (g' : ℝ → (ℤ → ShellField d) → Vec d → Vec d) (μθ' : (ℤ → ShellField d) → Measure (Vec d)),
        (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, Continuous (θ' ω) ∧
          θ' ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
            (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
          ∀ ν : ℝ, 0 < ν → MemLp (u' ν ω) 2 volume ∧ (∀ i, MemLp (fun x ↦ g' ν ω x i) 2 volume) ∧
            ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
              (∀ i, ∫ x, u' ν ω x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g' ν ω x i * φ x) ∧
              lam * (∫ x, u' ν ω x * φ x) + ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
                (ν • g' ν ω x + matVecMul (anchoredStream hγ ⟨_, hω⟩ x) (g' ν ω x)) =
                  ∫ x, f x * φ x) →
        (∀ ω, IsFiniteMeasure (μθ' ω)) →
        (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g' ν ω x i ^ 2)) (𝓝[>] 0)
            (fun ω ↦ ∫ x, χ x ∂μθ' ω)) →
        ∀ᵐ ω ∂M.P.toMeasure, θ' ω = θ ω ∧ μθ' ω = μθ ω ∧
          ∀ ν : ℝ, 0 < ν → u' ν ω =ᵐ[volume] u ν ω ∧ g' ν ω =ᵐ[volume] g ν ω) ∧
      (∀ᵐ ω ∂M.P.toMeasure, (∀ x, |θ ω x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧
        μθ ω Set.univ ≤ ENNReal.ofReal (lam⁻¹ * ∫ x, f x ^ 2)) ∧
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        AEMeasurable (fun ω ↦ ∫ x, χ x ∂μθ ω) M.P.toMeasure ∧
        ∀ ν : ℝ, 0 < ν → AEMeasurable (fun ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2))
          M.P.toMeasure := by
  obtain ⟨γ1, h1, h1', H1⟩ := exists_forcedScalar d hd cstar hcstar
  obtain ⟨γ2, h2, -, H2⟩ := forcedScalar_dissipationMeasure d hd cstar hcstar
  obtain ⟨γ3, h3, -, H3⟩ := ae_dissipationMeasure_univ d hd cstar hcstar
  obtain ⟨γ4, h4, -, H4⟩ := exists_measurable_forcedScalar d hd cstar hcstar
  refine ⟨min γ1 (min γ2 (min γ3 γ4)), by positivity, (min_le_left _ _).trans h1', ?_⟩
  intro γ hγ hle M hM lam hlam f hfc hf0 hf
  simp only [le_min_iff] at hle
  have hP := IntermittentField.ivbridge_shellLaw M hM hcstar
  refine ⟨?_, fun θ u g μθ hθ hfin hlim ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := H1 γ hγ hle.1 M.P hP lam hlam f hfc hf0 hf
    obtain ⟨G, μ, -, hG, hfin, -, -, -, hlim, -⟩ := H2 γ hγ hle.2.1 M hM lam hlam f hfc hf0 hf
    obtain ⟨u, g, hg, hug⟩ := exists_viscousResolvent_functions hf hG
    refine ⟨θ, u, g, μ, ?_, hfin, fun χ hχ hχc ↦
      (tendstoInMeasure_dissipation_iff (.of_forall fun ω ν ↦ hg ν ω) χ _).2 (hlim χ hχ hχc)⟩
    filter_upwards [hθ, hug] with ω h ⟨hω, h'⟩
    exact ⟨hω, h.1, h.2, h'⟩
  obtain ⟨G, hG, hGu⟩ := exists_viscousResolvent_classes hf (hθ.mono fun ω ⟨hω, h⟩ ↦ ⟨hω, h.2.2⟩)
  have hGg := hGu.mono fun ω h ν ↦ (h ν).2
  have hlimG χ hχ hχc := (tendstoInMeasure_dissipation_iff hGg χ _).1 (hlim χ hχ hχc)
  refine ⟨fun θ' u' g' μθ' hθ' hfin' hlim' ↦ ?_, ?_, fun χ hχ hχc ↦
    ⟨aemeasurable_integral_dissipationMeasure hd hγ hlam hG hχ hχc (hlimG χ hχ hχc), fun ν hν ↦ ?_⟩⟩
  · obtain ⟨G', hG', hGu'⟩ := exists_viscousResolvent_classes hf (hθ'.mono fun ω ⟨hω, h⟩ ↦
      ⟨hω, h.2.2⟩)
    have e : ∀ᵐ ω ∂M.P.toMeasure, ∀ ν, G' ν ω = G ν ω := by
      filter_upwards [hG, hG'] with ω ⟨hω, h⟩ ⟨_, h'⟩ ν
      exact (existsUnique_viscousResolvent hd hγ ⟨_, hω⟩ ν hlam _).unique (h' ν) (h ν)
    have hGg' : ∀ᵐ ω ∂M.P.toMeasure, ∀ ν : {v : ℝ // 0 < v},
        (fun x ↦ WithLp.ofLp ((G ν ω).2 x)) =ᵐ[volume] g' ν ω := by
      filter_upwards [e, hGu'] with ω h h' ν
      exact h ν ▸ (h' ν).2
    filter_upwards [hθ, hθ', e, hGu, hGu', ae_dissipationMeasure_unique hd hγ hP hlam hG
      (.of_forall hfin')
      (.of_forall hfin)
        (fun χ hχ hχc ↦ (tendstoInMeasure_dissipation_iff hGg' χ _).1 (hlim' χ hχ hχc)) hlimG]
      with ω ⟨_, hc, h, _⟩ ⟨_, hc', h', _⟩ he hu hu' hμ
    refine ⟨(Continuous.ae_eq_iff_eq volume hc' hc).1 (h'.trans h.symm), hμ, fun ν hν ↦ ?_⟩
    have hu' := hu' ⟨ν, hν⟩
    rw [he] at hu'
    exact ⟨hu'.1.symm.trans (hu ⟨ν, hν⟩).1, hu'.2.symm.trans (hu ⟨ν, hν⟩).2⟩
  · obtain ⟨θ', -, -, hb, he⟩ := H4 γ hγ hle.2.2.2 M hM lam hlam f hfc hf0 hf θ
      (hθ.mono fun ω ⟨_, h⟩ ↦ ⟨h.1, h.2.1⟩)
    filter_upwards [he, H3 γ hγ hle.2.2.1 M.P hP lam hlam f hfc hf0 hf G μθ hG (.of_forall hfin)
      hlimG] with ω h h'
    have := hfin ω
    exact ⟨h ▸ hb ω, (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (mul_nonneg (inv_pos.2 hlam).le (integral_nonneg fun x ↦ sq_nonneg _))).2 h'.2.2⟩
  · exact (aemeasurable_dissipation hd hγ hlam hG hχ hχc ⟨ν, hν⟩).congr
      (hGg.mono fun ω h ↦ (integral_dissipation_eq_of_ae ν χ (h ⟨ν, hν⟩)).symm)

end ScalarMultifractal.Forced
