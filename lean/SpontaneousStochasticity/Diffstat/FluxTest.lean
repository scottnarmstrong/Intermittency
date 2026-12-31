module

public import SpontaneousStochasticity.Grad.StationaryExistence
public import SpontaneousStochasticity.Grad.Realization
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.Grad.RellichCompact
import SpontaneousStochasticity.Grad.Mixing
import SpontaneousStochasticity.Grad.GlobalPotential
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-! # Testing two stationary gradients with a common spatial weight -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter
open scoped ENNReal InnerProductSpace Pointwise Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- There is a smooth, compactly supported weight of integral one in the open unit cube. -/
theorem exists_viscosity_test_weight :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ openCube (0 : Vec d) 1 ∧ (∫ x in openCube (0 : Vec d) 1, χ x) = 1 := by
  let b : ContDiffBump (0 : Vec d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let χ := b.normed (volume : Measure (Vec d))
  have hs : tsupport χ ⊆ openCube (0 : Vec d) 1 := by
    rw [b.tsupport_normed_eq, Classical.openCube_eq_supBall _ zero_lt_one]
    exact Metric.closedBall_subset_ball (by norm_num : b.rOut < (1 : ℝ) / 2)
  refine ⟨χ, b.contDiff_normed, b.hasCompactSupport_normed, hs, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact b.integral_normed
  · intro x hx
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))

/-- A stationary gradient's flux can be tested against a stationary potential with
any specified admissible weight. On the same event, each spatial pairing is integrable. -/
theorem ae_cutoff_flux_test_with_weight (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (V : ShellGradientL2 P) (hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ openCube (0 : Vec d) 1)
    (hint : (∫ x in openCube (0 : Vec d) 1, χ x) = 1) :
    let Q := openCube (0 : Vec d) 1
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let f (ω : ShellSequence d) := ⟪Φ ω, V ω⟫_ℝ
    ∀ᵐ ω ∂P.toMeasure,
      (∀ R : ℝ, 0 < R →
        IntegrableOn (fun x => χ x * shellRealization f ω (R • x)) Q) ∧
      Tendsto (fun R : ℝ => ∫ x in Q, χ x * shellRealization f ω (R • x)) atTop (𝓝 0) := by
  intro Q Φ f
  let : IsFiniteMeasure (volumeMeasureOn Q) := Flux.flux_finite_unitCube
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  obtain ⟨q, hq₁, hq₂, _, hcompact⟩ := exists_stationaryFlux_compact_embedding hd
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hG : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hG₂ : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hΦ : StronglyMeasurable Φ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν (stronglyMeasurable_shellSkewOperator hκ) hG
  let L := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  let φ (ω : ShellSequence d) := L (Φ ω)
  let v (ω : ShellSequence d) := L (V ω)
  have hφ : Measurable φ := L.continuous.measurable.comp hΦ.measurable
  have hv : Measurable v := L.continuous.measurable.comp (Lp.stronglyMeasurable V).measurable
  have hmean : Ergodic.stationaryMean P.toMeasure (shellRealization v) = 0 := by
    have hi := (Lp.memLp V).integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [stationaryMean_shellRealization hP hv (L.integrable_comp hi)]
    change (∫ ω, L (V ω) ∂P.toMeasure) = 0
    rw [L.integral_comp_comm hi, integral_eq_zero_of_mem_shellPotentialSpace hP hV, map_zero]
  have hloc : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemVectorL2 (triadicCube d M) (shellRealization φ ω) ∧
        ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ triadicCube d M →
          ∫ x in (triadicCube d M : Set (Vec d)),
            vecDot (shellRealization φ ω x) (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
    filter_upwards [ae_memLp_two_shellSkewFlux hP hκ ν hG.measurable hG₂,
      ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF] with ω h₂ hdiv
    exact fun M => ⟨L.comp_memLp' (h₂ M), hdiv M⟩
  have hΦq := memLp_shellRealization (memLp_shellSkewFlux hκ ν hG₂ hq₁.le hq₂)
    hP (volumeMeasureOn Q)
  have hV₂ := memLp_shellRealization (Lp.memLp V) hP (volumeMeasureOn Q)
  have hvloc := ae_global_potential_of_mem_shellPotentialSpace hP hV
  have hp := Flux.stationary_flux_test hP (shell_lattice_ergodic hP) hq₁ hq₂ hcompact
    (measurable_shellRealization hφ) (measurable_shellRealization hv)
    (shellRealization_latticeStationary φ) (shellRealization_latticeStationary v)
    (by
      change MemLp (fun p : ShellSequence d × Vec d =>
        HilbertVec.ofVec (shellRealization Φ p.1 p.2).toVec) _ _
      simp only [HilbertVec.ofVec_toVec]
      exact hΦq)
    (by
      change MemLp (fun p : ShellSequence d × Vec d =>
        HilbertVec.ofVec (shellRealization V p.1 p.2).toVec) _ _
      simp only [HilbertVec.ofVec_toVec]
      exact hV₂)
    hmean hloc hvloc hχ hc hs hint
  filter_upwards [hp.1, hloc, hvloc] with ω hω hφω ⟨w, hw⟩
  have he (x : Vec d) : vecDot (shellRealization φ ω x) (shellRealization v ω x) =
      shellRealization f ω x := by
    change vecDot (shellRealization Φ ω x).toVec (shellRealization V ω x).toVec =
      ⟪shellRealization Φ ω x, shellRealization V ω x⟫_ℝ
    exact (HilbertVec.inner_def _ _).symm
  refine ⟨fun R hR => ?_, ?_⟩
  · have hφR := (Flux.flux_local_mem_and_solenoidal_rescale hφω hR).1
    have hvD : MemVectorL2 (R • Q) (shellRealization v ω) :=
      memLp_pi_iff.mpr (Flux.fluxPotentialOnDilate hw hR).gradMemL2
    have hvR := (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap.comp_memLp' hvD
    have hvMap : MemLp (shellRealization V ω) 2
        (Measure.map (fun x : Vec d => R • x) (volumeMeasureOn Q)) := by
      rw [map_smul_volume_restrict hR]
      exact hvR.smul_measure ENNReal.ofReal_ne_top
    have hVunit := hvMap.comp_of_map (continuous_const_smul R).measurable.aemeasurable
    have hΦunit := (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap.comp_memLp' hφR
    have hi := memLp_one_iff_integrable.mp
      ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hΦunit hVunit)
    have hχtop : MemLp χ ⊤ (volumeMeasureOn Q) :=
      (hχ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
    exact memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hχtop (memLp_one_iff_integrable.mpr hi))
  · exact hω.2.congr' (Eventually.of_forall fun R => integral_congr_ae
      (Eventually.of_forall fun x => congrArg (χ x * ·) (he (R • x))))

end SpontaneousStochasticity.Diffstat
