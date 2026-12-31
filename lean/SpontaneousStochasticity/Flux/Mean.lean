module

public import SpontaneousStochasticity.Ergodic.ShellLimits

/-!
# Identification of the stationary flux mean

When the product is integrable, the weighted ergodic limit identifies the
same limit as the solenoidal pairing argument.
-/

public section

namespace SpontaneousStochasticity.Flux

open Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity.Ergodic Filter Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q₀" => openCube (0 : Vec d) 1

/-- An integrable stationary flux-gradient product with vanishing cutoff
average has zero stationary mean. -/
theorem stationary_flux_mean_eq_zero (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (ShellField.translateSequence (latticeCast z)) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    {F G : ShellSequence d → Vec d → Vec d}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hsF : IsLatticeStationary (fun z => ShellField.translateSequence (latticeCast z)) F)
    (hsG : IsLatticeStationary (fun z => ShellField.translateSequence (latticeCast z)) G)
    (hi : Integrable (fun p : ShellSequence d × Vec d => vecDot (F p.1 p.2) (G p.1 p.2))
      (P.toMeasure.prod (volume.restrict Q₀)))
    {χ : Vec d → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ Q₀) (hχint : (∫ x in Q₀, χ x) = 1)
    (hlim : ∀ᵐ ω ∂P.toMeasure, Tendsto
      (fun R : ℝ => ∫ x in Q₀, χ x * vecDot (F ω (R • x)) (G ω (R • x)))
      atTop (nhds 0)) :
    stationaryMean P.toMeasure (fun ω x => vecDot (F ω x) (G ω x)) = 0 := by
  let f : ShellSequence d → Vec d → ℝ := fun ω x => vecDot (F ω x) (G ω x)
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ShellSequence d × Vec d => ∑ i, F p.1 p.2 i * G p.1 p.2 i)
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hF).mul ((measurable_pi_apply i).comp hG)
  have hs : IsLatticeStationary (fun z => ShellField.translateSequence (latticeCast z)) f := by
    intro ω x z
    dsimp only [f]
    rw [hsF ω x z, hsG ω x z]
  have hw := ae_tendsto_stationary_weighted
    (fun z => shellLaw_measurePreserving_translate hP (latticeCast z))
    shellLattice_translate_add herg hf.stronglyMeasurable hs hi
  have heq : ∀ᵐ _ ∂P.toMeasure, stationaryMean P.toMeasure f = 0 := by
    filter_upwards [hw, hlim] with ω hwω hlimω
    have h := hwω χ hχ hc hsub
    rw [hχint, one_smul] at h
    exact tendsto_nhds_unique h hlimω
  obtain ⟨_, hm⟩ := heq.exists
  exact hm

end SpontaneousStochasticity.Flux
