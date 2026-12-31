module

public import IntermittentField.Frozen.Defs.inviscidSolution
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Flat.Banach.Measurable
public import QuenchedIntermittency.Flat.Holder.Little
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Inviscid.Balance.Flux.Admiss
import IntermittentField.Inviscid.Bridge.Measurability
import IntermittentField.Inviscid.Limit.Linear
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Second.Frac.Energy
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Measurable inviscid profiles on the unit cube

The fibre argument following Proposition 9.2 uses Borel versions of the inviscid
profiles in (L^2(D)). The positive-viscosity corrections are measurably
parametrized by the shells, and their essential uniform convergence implies
convergence in (L^2(D)).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal BoundedContinuousFunction

namespace QuenchedIntermittency.Flat


/-- The inviscid profile on the open unit cube has a strongly measurable
representative in (L^2(D)), for every fixed affine datum. -/
theorem qiflatC_exists_measurable_inviscid_profile (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, ∃ f : (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (cube (0 : Vec d) 0)),
        StronglyMeasurable f ∧
        ∀ᵐ ω ∂M.P.toMeasure, (f ω : Vec d → ℝ) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
          inviscidSolution 0 ξ ω := by
  obtain ⟨γA, hγA, H⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hsmall M hM hrot ξ
  let D := cube (0 : Vec d) 0
  let μ := volume.restrict D
  have hμ : μ Set.univ = 1 := (Measure.restrict_apply_univ _).trans IntermittentField.sofrac_volume_cube
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  let ν (k : ℕ) : {v : ℝ // 0 < v} := ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := tendsto_comap_iff.2
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k ↦ (ν k).2⟩)
  let ell : Vec d → ℝ := vecDot ξ
  have hell : Continuous ell := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hcpt : IsCompact (closure D) := by
    change IsCompact (closure (cube (0 : Vec d) 0))
    rw [qiflatS1_closure_cube]
    exact isCompact_closedBall _ _
  have memLp_continuous (v : Vec d → ℝ) (hv : Continuous v) : MemLp v 2 μ := by
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hv.continuousOn
    exact MemLp.of_bound hv.aestronglyMeasurable C
      ((ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet).mono
        fun x hx ↦ hC x (subset_closure hx))
  let ellL2 := (memLp_continuous ell hell).toLp ell
  let v (k : ℕ) (ω : ℤ → ShellField d) :=
    ZeroTraceSobolev.toL2 (solutionZeroTrace D (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
      (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) ξ 0) + ellL2
  have hvm (k : ℕ) : StronglyMeasurable (v k) := by
    have hm := (ivbridge_measurable_solution 0 ξ).comp_measurable (measurable_const.prodMk measurable_id
      (f := fun _ : ℤ → ShellField d ↦ ν k))
    exact (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hm).add stronglyMeasurable_const
  have hv (k : ℕ) (ω : ℤ → ShellField d) : (v k ω : Vec d → ℝ) =ᵐ[μ] ivlim_sol 0 ξ ω (ν k) := by
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [(memLp_continuous ell hell).coeFn_toLp] with x hx
    dsimp only [v, ivlim_sol, TwoLevel.solutionFun] at *
    rw [Pi.add_apply, hx, add_comm]
  have hlimit : ∀ᵐ ω ∂M.P.toMeasure, ∃ l : Lp ℝ 2 μ, (l : Vec d → ℝ) =ᵐ[μ] inviscidSolution 0 ξ ω ∧
      Tendsto (fun k ↦ v k ω) atTop (𝓝 l) := by
    filter_upwards [H γ hγ hsmall M hM hrot] with ω hω
    let u := inviscidSolution 0 ξ ω
    obtain ⟨huc, _, hu⟩ := ivlim_isInviscidLimit_iff.1 (ivbal_inviscidSolution_spec (hω 0 ξ))
    have hum := memLp_continuous u huc
    refine ⟨hum.toLp u, hum.coeFn_toLp, (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun k ↦ v k ω) u hum).2 ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hu.comp hν) (fun _ ↦ zero_le) fun k ↦ ?_
    rw [eLpNorm_congr_ae ((hv k ω).sub EventuallyEq.rfl)]
    have hm := ((Lp.memLp (v k ω)).aestronglyMeasurable.congr (hv k ω)).sub hum.aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (q := ⊤) (p := 2) le_top hm
    rw [hμ, ENNReal.one_rpow, mul_one] at h
    exact h
  obtain ⟨f, hfm, hf⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun k ↦ (hvm k).aestronglyMeasurable) (hlimit.mono fun _ ⟨l, _, hl⟩ ↦ ⟨l, hl⟩)
  refine ⟨f, hfm, ?_⟩
  filter_upwards [hf, hlimit] with ω hω ⟨l, hle, hlt⟩
  exact tendsto_nhds_unique hω hlt ▸ hle

end QuenchedIntermittency.Flat
