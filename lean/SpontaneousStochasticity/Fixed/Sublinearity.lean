module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
import SpontaneousStochasticity.Grad.RellichCompact
import SpontaneousStochasticity.Grad.GlobalPotential
import SpontaneousStochasticity.Grad.Mixing
import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Sublinearity by the stationary test with zero flux -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology Pointwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem fixed_shell_unit_test :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ openCube 0 1 ∧ (∫ x in openCube 0 1, χ x) = 1 := by
  let b : ContDiffBump (0 : Vec d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let χ := b.normed (volume : Measure (Vec d))
  have hs : tsupport χ ⊆ openCube 0 1 := by
    rw [b.tsupport_normed_eq, Classical.openCube_eq_supBall _ zero_lt_one]
    exact Metric.closedBall_subset_ball (by norm_num : b.rOut < (1 : ℝ) / 2)
  refine ⟨χ, b.contDiff_normed, b.hasCompactSupport_normed, hs, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact b.integral_normed
  · intro x hx
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))

/-- The stationary flux test with zero flux gives sublinearity on one full
event for all potentials representing the centered stationary gradient. -/
theorem ae_fixed_stationary_potential_sublinear (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {V : Lp (HilbertVec d) 2 P.toMeasure} (hV : V ∈ Grad.shellPotentialSpace P m) :
    ∀ᵐ ω ∂P.toMeasure,
      ∀ w : Vec d → ℝ, (∀ M : ℕ+,
        MemScalarL2 (triadicCube d M) w ∧
        GradMemL2On (triadicCube d M) (fun x => (Grad.shellRealization V ω x).toVec) ∧
        HasWeakGradientOn (triadicCube d M) w (fun x => (Grad.shellRealization V ω x).toVec)) →
        Tendsto (fun R : ℝ => eLpNorm
          (fun x => R⁻¹ * (w (R • x) - integralAverage (R • openCube (0 : Vec d) 1) w))
          2 (volumeMeasureOn (openCube (0 : Vec d) 1))) atTop (𝓝 0) := by
  have hd : 2 ≤ d := by
    obtain ⟨hp, _, _, _, _, _⟩ := hP
    exact hp.dimension
  obtain ⟨q, hq₁, hq₂, _, hcompact⟩ := Grad.exists_stationaryFlux_compact_embedding hd
  obtain ⟨χ, hχ, hc, hsub, hint⟩ := fixed_shell_unit_test (d := d)
  let Q : Set (Vec d) := openCube 0 1
  let v (ω : ShellSequence d) := (V ω).toVec
  let L := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  let : IsFiniteMeasure (volumeMeasureOn Q) := Flux.flux_finite_unitCube
  have hv : Measurable v := L.continuous.measurable.comp (Lp.stronglyMeasurable V).measurable
  have hV₁ : Integrable (fun ω => V ω) P.toMeasure := (Lp.memLp V).integrable (by norm_num)
  have hmean : Ergodic.stationaryMean P.toMeasure (Grad.shellRealization v) = 0 := by
    rw [Grad.stationaryMean_shellRealization hP hv (L.integrable_comp hV₁)]
    change (∫ ω, L (V ω) ∂P.toMeasure) = 0
    rw [L.integral_comp_comm hV₁, Grad.integral_eq_zero_of_mem_shellPotentialSpace hP hV, map_zero]
  have hlocalZero : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemVectorL2 (triadicCube d M) (fun _ => (0 : Vec d)) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (0 : Vec d) (fun i => fderiv ℝ ψ x (basisVec i)) = 0 :=
    Eventually.of_forall fun _ M => ⟨by
      change MemLp (0 : Vec d → Vec d) 2 _
      exact MemLp.zero, fun _ _ _ _ => by simp only [vecDot_zero_left, integral_zero]⟩
  have hm := Grad.memLp_shellRealization (Lp.memLp V) hP (volumeMeasureOn Q)
  have hz : MemLp (fun _ : ShellSequence d × Vec d => HilbertVec.ofVec (0 : Vec d))
      (ENNReal.ofReal q) (P.toMeasure.prod (volume.restrict Q)) := by
    change MemLp (0 : ShellSequence d × Vec d → HilbertVec d) _ _
    exact MemLp.zero
  have ht := Flux.stationary_flux_test hP (Grad.shell_lattice_ergodic hP) hq₁ hq₂ hcompact
    (F := fun _ _ => 0) measurable_const (Grad.measurable_shellRealization hv)
    (fun _ _ _ => rfl) (Grad.shellRealization_latticeStationary v) hz
    (by simp only [Grad.shellRealization, v, HilbertVec.ofVec_toVec]; exact hm) hmean
    hlocalZero (Grad.ae_global_potential_of_mem_shellPotentialSpace hP hV) hχ hc hsub hint
  exact ht.1.mono fun _ h => h.1

end SpontaneousStochasticity.Fixed
