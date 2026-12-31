module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Grad.SkewFieldFlux
import SpontaneousStochasticity.Grad.RellichCompact
import SpontaneousStochasticity.Grad.Mixing
import SpontaneousStochasticity.Grad.GlobalPotential
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Mean pairing of a stationary flux and a potential gradient -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q₀" => openCube (0 : Vec d) 1

private theorem exists_shell_unitCube_test :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Q₀ ∧ (∫ x in Q₀, χ x) = 1 := by
  let b : ContDiffBump (0 : Vec d) :=
    ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let χ := b.normed (volume : Measure (Vec d))
  have hsub : tsupport χ ⊆ Q₀ := by
    rw [b.tsupport_normed_eq, Classical.openCube_eq_supBall _ zero_lt_one]
    exact Metric.closedBall_subset_ball (by norm_num : b.rOut < (1 : ℝ) / 2)
  refine ⟨χ, b.contDiff_normed, b.hasCompactSupport_normed, hsub, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact b.integral_normed
  · intro x hx
    by_contra hn
    exact hx (hsub (subset_tsupport _ hn))

/-- The spatial pairing limit for a stationary flux and a potential
gradient, and the zero mean when their product is integrable. The
flux input also admits differences of fluxes from distinct coefficients. -/
theorem shell_stationary_flux_admission (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : StronglyMeasurable Φ)
    (hΦq : ∀ q : ℝ, 1 < q → q < 2 → MemLp Φ (ENNReal.ofReal q) P.toMeasure)
    (hΦ₂ : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemLp (shellRealization Φ ω) 2 (volumeMeasureOn (triadicCube d M)))
    (V : Lp (HilbertVec d) 2 P.toMeasure)
    (hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hdiv : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization Φ ω x).toVec (fun i => fderiv ℝ ψ x (basisVec i)) = 0) :
    let f (ω : ShellSequence d) := ⟪Φ ω, V ω⟫_ℝ
    (∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Q₀ ∧
      (∫ x in Q₀, χ x) = 1 ∧ ∀ᵐ ω ∂P.toMeasure,
        Tendsto (fun R : ℝ => ∫ x in Q₀, χ x * shellRealization f ω (R • x)) atTop (nhds 0)) ∧
    (Integrable f P.toMeasure → (∫ ω, f ω ∂P.toMeasure) = 0) := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : IsFiniteMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := Flux.flux_finite_unitCube
  obtain ⟨q, hq₁, hq₂, _, hcompact⟩ := exists_stationaryFlux_compact_embedding hd
  obtain ⟨χ, hχ, hc, hsub, hint⟩ := exists_shell_unitCube_test (d := d)
  let v (ω : ShellSequence d) := (V ω).toVec
  let φ (ω : ShellSequence d) := (Φ ω).toVec
  let f (ω : ShellSequence d) := ⟪Φ ω, V ω⟫_ℝ
  have hv : Measurable v := (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (Lp.stronglyMeasurable V).measurable
  have hφ : Measurable φ := (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp hΦ.measurable
  have hf : Measurable f := (hΦ.inner (Lp.stronglyMeasurable V)).measurable
  have hmΦ := memLp_shellRealization (hΦq q hq₁ hq₂) hP
    (volumeMeasureOn Q₀)
  have hmV := memLp_shellRealization (Lp.memLp V) hP (volumeMeasureOn Q₀)
  have hmean : Ergodic.stationaryMean P.toMeasure (shellRealization v) = 0 := by
    have hiv : Integrable v P.toMeasure :=
      (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.integrable_comp
        ((Lp.memLp V).integrable (by norm_num))
    rw [stationaryMean_shellRealization hP hv hiv]
    let L := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
    change (∫ ω, L (V ω) ∂P.toMeasure) = 0
    calc
      _ = L (∫ ω, V ω ∂P.toMeasure) := L.integral_comp_comm ((Lp.memLp V).integrable (by norm_num))
      _ = _ := by rw [integral_eq_zero_of_mem_shellPotentialSpace hP hV, map_zero]
  have hlocalΦ : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+, MemVectorL2 (triadicCube d M) (shellRealization φ ω) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization φ ω x) (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
    filter_upwards [hdiv, hΦ₂] with ω hω hL
    exact fun M => ⟨(HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
      (hL M), hω M⟩
  have hlocalV := ae_global_potential_of_mem_shellPotentialSpace hP hV
  have hp := Flux.stationary_flux_test hP (shell_lattice_ergodic hP) hq₁ hq₂ hcompact
    (measurable_shellRealization hφ) (measurable_shellRealization hv)
    (shellRealization_latticeStationary φ) (shellRealization_latticeStationary v)
    (by simp only [shellRealization, φ, HilbertVec.ofVec_toVec]; exact hmΦ)
    (by simp only [shellRealization, v, HilbertVec.ofVec_toVec]; exact hmV)
    hmean hlocalΦ hlocalV hχ hc hsub hint
  have he : (fun ω x => vecDot (shellRealization φ ω x) (shellRealization v ω x)) =
      shellRealization f := by
    funext ω x
    exact (HilbertVec.inner_def _ _).symm
  refine ⟨⟨χ, hχ, hc, hsub, hint, ?_⟩, fun hi => ?_⟩
  · filter_upwards [hp.1] with ω hω
    refine hω.2.congr' (Eventually.of_forall fun R => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      congrArg (fun y : ℝ => χ x * y) (congrFun (congrFun he ω) (R • x))
  have hi' : Integrable (Function.uncurry (shellRealization f))
      (P.toMeasure.prod (volume.restrict Q₀)) :=
    memLp_one_iff_integrable.mp
      (memLp_shellRealization (memLp_one_iff_integrable.mpr hi) hP (volumeMeasureOn Q₀))
  have hi'' : Integrable (fun p : ShellSequence d × Vec d =>
      vecDot (shellRealization φ p.1 p.2) (shellRealization v p.1 p.2))
      (P.toMeasure.prod (volume.restrict Q₀)) := by
    change Integrable (Function.uncurry (fun ω x =>
      vecDot (shellRealization φ ω x) (shellRealization v ω x))) _
    rw [he]
    exact hi'
  have hz := hp.2 hi''
  rw [he] at hz
  exact (stationaryMean_shellRealization hP hf hi).symm.trans hz

/-- The probability-space flux pairing vanishes when the product is
integrable and the spatial realizations of the flux are solenoidal. -/
theorem integral_inner_eq_zero_of_stationary_flux (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : StronglyMeasurable G)
    (hG₂ : MemLp G 2 P.toMeasure) (V : Lp (HilbertVec d) 2 P.toMeasure)
    (hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hdiv : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization (shellSkewFlux ν κ G) ω x).toVec
            (fun i => fderiv ℝ ψ x (basisVec i)) = 0)
    (hi : Integrable (fun ω => ⟪shellSkewFlux ν κ G ω, V ω⟫_ℝ) P.toMeasure) :
    (∫ ω, ⟪shellSkewFlux ν κ G ω, V ω⟫_ℝ ∂P.toMeasure) = 0 := by
  have hΦ := stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν
    (stronglyMeasurable_shellSkewOperator hκ) hG
  exact (shell_stationary_flux_admission hP hΦ
    (fun q hq₁ hq₂ => memLp_shellSkewFlux hκ ν hG₂ hq₁.le hq₂)
    (ae_memLp_two_shellSkewFlux hP hκ ν hG.measurable hG₂) V hV hdiv).2 hi

end SpontaneousStochasticity.Grad
