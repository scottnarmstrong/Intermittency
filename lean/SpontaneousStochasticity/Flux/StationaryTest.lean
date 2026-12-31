module

public import SpontaneousStochasticity.Flux.CenteredLimit
public import SpontaneousStochasticity.Flux.LocalFields
public import SpontaneousStochasticity.Flux.Mean
public import SpontaneousStochasticity.Flux.PairingLimit
public import SpontaneousStochasticity.Flux.StationaryAverages

/-!
# Appendix A stationary flux test

The asserted limits use one event for the given stationary fields. A
potential is needed only on a fixed realization, so no measurability of
the choice of potential is required.
-/

public section

namespace SpontaneousStochasticity.Flux

open Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity.Ergodic Filter
open Homogenization MeasureTheory
open scoped ENNReal Pointwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q₀" => openCube (0 : Vec d) 1
local notation "τ" => fun z => ShellField.translateSequence (latticeCast z)

private theorem flux_conjugate_two_le {q : ℝ} (h₁ : 1 < q) (h₂ : q < 2) :
    2 ≤ q / (q - 1) :=
  (le_div_iff₀ (sub_pos.mpr h₁)).mpr (by linarith)

/-- The Hölder conjugate gives a normed Lebesgue space. -/
theorem flux_conjugate_fact {q : ℝ} (h₁ : 1 < q) (h₂ : q < 2) :
    Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) :=
  ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans (flux_conjugate_two_le h₁ h₂))⟩

/-- Restricted Lebesgue measure on the unit cube is finite. -/
theorem flux_finite_unitCube : IsFiniteMeasure (volumeMeasureOn Q₀) :=
  (Trace.trace_openCube_domain (0 : Vec d) 1).isFiniteMeasure_restrict_volume

private theorem flux_realization_limit [IsFiniteMeasure (volumeMeasureOn Q₀)]
    {q p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hqp : q.HolderConjugate p) (hq : q < 2) (hp : 2 ≤ p)
    (T : H1CoerciveHilbertSpace (U := Q₀) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volumeMeasureOn Q₀))
    (hT : IsCompactOperator T)
    (hrep : ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z)
    {F G : Vec d → Vec d} {w : Vec d → ℝ}
    (hu : ∀ M : ℕ+, MemScalarL2 (triadicCube d M) w ∧
      GradMemL2On (triadicCube d M) G ∧ HasWeakGradientOn (triadicCube d M) w G)
    (hF : ∀ (R : ℝ), 0 < R → MemVectorL2 Q₀ (fun x => F (R • x)) ∧
      IsSolenoidalOn Q₀ (fun x => F (R • x)))
    {m : ℝ} (hm : Tendsto (fun R : ℝ => ∫ x in Q₀, euclideanNorm (F (R • x)) ^ q)
      atTop (nhds m))
    (hGlim : ∀ (g : ℝ → Vec d → Vec d) (hg : ∀ R, MemVectorL2 Q₀ (g R)),
      (∀ R > 0, g R = fun x => G (R • x)) →
      (∃ M : ℝ, ∀ᶠ R in atTop, ‖toHilbertVectorL2OfVecField (hg R)‖ ≤ M) ∧
      ∀ L : HilbertVectorL2 Q₀ →L[ℝ] ℝ,
        Tendsto (fun R => L (toHilbertVectorL2OfVecField (hg R))) atTop (nhds 0))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ Q₀) :
    Tendsto (fun R : ℝ => eLpNorm
      (fun x => R⁻¹ * (w (R • x) - integralAverage (R • Q₀) w))
      2 (volumeMeasureOn Q₀)) atTop (nhds 0) ∧
    Tendsto (fun R : ℝ => ∫ x in Q₀, χ x * vecDot (F (R • x)) (G (R • x))) atTop (nhds 0) := by
  let u (R : ℝ) : H1MeanZeroFunction Q₀ :=
    if hR : 0 < R then fluxCenteredPotential hR (fluxPotentialOnDilate hu hR) else 0
  have huv (R : ℝ) (hR : 0 < R) :
      (u R).toH1Function.toFun = fun x => R⁻¹ * (w (R • x) - integralAverage (R • Q₀) w) := by
    funext x
    simp only [u, dite_eq_left hR, fluxCenteredPotential_apply, fluxPotentialOnDilate_toFun]
  have hug (R : ℝ) (hR : 0 < R) : (u R).toH1Function.grad = fun x => G (R • x) := by
    funext x
    simp only [u, dite_eq_left hR, fluxCenteredPotential_grad, fluxPotentialOnDilate_grad]
  obtain ⟨hb, hw⟩ := hGlim (fun R => (u R).toH1Function.grad)
    (fun R => (u R).toH1Function.grad_memVectorL2) hug
  have hstrong := tendsto_flux_centeredLp hp T hT hrep u hb hw
  have hup (R : ℝ) : MemLp (u R).toH1Function.toFun (ENNReal.ofReal p) (volumeMeasureOn Q₀) := by
    let z := (u R).toH1CoerciveHilbertSpace
    have hh := hrep z
    rw [show H1CoerciveHilbert.value z = (u R).toScalarL2 from
      H1MeanZeroFunction.H1CoerciveHilbert_value_toH1CoerciveHilbertSpace _] at hh
    exact (Lp.memLp (T z)).ae_eq (hh.trans (MemLp.coeFn_toLp (u R).toH1Function.memL2))
  have hflux := tendsto_flux_pairing_of_centeredLp hqp hq (fun R => (u R).toH1Function)
    (fun R hR => (hF R hR).1) (fun R hR => (hF R hR).2) hm hup hstrong.1 hχ hc hsub
  constructor
  · apply hstrong.2.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [huv R hR]
  · apply hflux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [hug R hR]

/-- Stationary fluxes against gradients, Appendix A, lines 149–157.
The compact embedding is expressed on the mean-zero (H¹) graph, where
its representatives are the value components of the graph. -/
theorem stationary_flux_test (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (τ z) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    (hcompact :
      let _ : IsFiniteMeasure (volumeMeasureOn Q₀) := flux_finite_unitCube
      let _ : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) := flux_conjugate_fact hq₁ hq₂
      ∃ T : H1CoerciveHilbertSpace (U := Q₀) →L[ℝ]
        Lp ℝ (ENNReal.ofReal (q / (q - 1))) (volumeMeasureOn Q₀),
        IsCompactOperator T ∧
        ∀ z, (T z : Vec d → ℝ) =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z)
    {F G : ShellSequence d → Vec d → Vec d}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hsF : IsLatticeStationary τ F) (hsG : IsLatticeStationary τ G)
    (hmF : MemLp (fun p : ShellSequence d × Vec d => HilbertVec.ofVec (F p.1 p.2))
      (ENNReal.ofReal q) (P.toMeasure.prod (volume.restrict Q₀)))
    (hmG : MemLp (fun p : ShellSequence d × Vec d => HilbertVec.ofVec (G p.1 p.2))
      2 (P.toMeasure.prod (volume.restrict Q₀)))
    (hmean : stationaryMean P.toMeasure G = 0)
    (hlocalF : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+, MemVectorL2 (triadicCube d M) (F ω) ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (F ω x) (fun i => fderiv ℝ ψ x (basisVec i)) = 0)
    (hlocalG : ∀ᵐ ω ∂P.toMeasure, ∃ w : Vec d → ℝ, ∀ M : ℕ+,
      MemScalarL2 (triadicCube d M) w ∧ GradMemL2On (triadicCube d M) (G ω) ∧
      HasWeakGradientOn (triadicCube d M) w (G ω))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ Q₀) (hχint : (∫ x in Q₀, χ x) = 1) :
    (∀ᵐ ω ∂P.toMeasure,
      (∀ w : Vec d → ℝ, (∀ M : ℕ+,
        MemScalarL2 (triadicCube d M) w ∧ GradMemL2On (triadicCube d M) (G ω) ∧
        HasWeakGradientOn (triadicCube d M) w (G ω)) →
        Tendsto (fun R : ℝ => eLpNorm
          (fun x => R⁻¹ * (w (R • x) - integralAverage (R • Q₀) w))
          2 (volumeMeasureOn Q₀)) atTop (nhds 0)) ∧
      Tendsto (fun R : ℝ => ∫ x in Q₀, χ x * vecDot (F ω (R • x)) (G ω (R • x))) atTop (nhds 0)) ∧
    (Integrable (fun p : ShellSequence d × Vec d => vecDot (F p.1 p.2) (G p.1 p.2))
      (P.toMeasure.prod (volume.restrict Q₀)) →
      stationaryMean P.toMeasure (fun ω x => vecDot (F ω x) (G ω x)) = 0) := by
  let : IsFiniteMeasure (volumeMeasureOn Q₀) := flux_finite_unitCube
  let : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) := flux_conjugate_fact hq₁ hq₂
  obtain ⟨T, hT, hrep⟩ := hcompact
  have hqp : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq₁).mpr rfl
  have hp := flux_conjugate_two_le hq₁ hq₂
  have hm := ae_tendsto_flux_moment hP herg hF hsF (lt_trans zero_lt_one hq₁) hmF
  have hw := ae_flux_weakGradient hP herg hG hsG hmG hmean
  have main := hlocalF.and (hlocalG.and (hm.and hw))
  have he : ∀ᵐ ω ∂P.toMeasure,
      (∀ w : Vec d → ℝ, (∀ M : ℕ+,
        MemScalarL2 (triadicCube d M) w ∧ GradMemL2On (triadicCube d M) (G ω) ∧
        HasWeakGradientOn (triadicCube d M) w (G ω)) →
        Tendsto (fun R : ℝ => eLpNorm
          (fun x => R⁻¹ * (w (R • x) - integralAverage (R • Q₀) w))
          2 (volumeMeasureOn Q₀)) atTop (nhds 0)) ∧
      Tendsto (fun R : ℝ => ∫ x in Q₀, χ x * vecDot (F ω (R • x)) (G ω (R • x))) atTop (nhds 0) :=
    main.mono fun ω ⟨hFω, ⟨w, hwω⟩, hmω, hGω⟩ => by
      have hR (R : ℝ) (hR : 0 < R) := flux_local_mem_and_solenoidal_rescale hFω hR
      have h (w : Vec d → ℝ) (hu : ∀ M : ℕ+, MemScalarL2 (triadicCube d M) w ∧
          GradMemL2On (triadicCube d M) (G ω) ∧ HasWeakGradientOn (triadicCube d M) w (G ω)) :=
        flux_realization_limit hqp hq₂ hp T hT hrep hu hR hmω hGω hχ hc hsub
      exact ⟨fun v hv => (h v hv).1, (h w hwω).2⟩
  exact ⟨he, fun hi => stationary_flux_mean_eq_zero hP herg hF hG hsF hsG hi hχ.continuous
    hc hsub hχint (he.mono fun _ h => h.2)⟩

end SpontaneousStochasticity.Flux
