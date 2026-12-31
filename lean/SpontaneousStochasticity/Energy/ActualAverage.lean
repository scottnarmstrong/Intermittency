module

public import SpontaneousStochasticity.Energy.AverageRealization
public import SpontaneousStochasticity.Energy.FluxSquare
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInteriorGrad

/-! # The mollified affine gradient and the actual flux -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Radial MeasureTheory Grad Interfaces.Energy
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Provider.ExcessDecay.Schauder

/-- At scale m the reflected Euclidean kernel has mass one and gives the
physical cut-off-scale convolution on the stationary gradient and flux carriers. -/
theorem block_mollified_actual_average {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (e : Vec d) (F : ShellGradientL2 P) (m n : ℤ)
    (hD : MemLp (fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
      (blockGradientRealization e F ω)) 64 P.toMeasure)
    {ζ : Vec d → ℝ} (hζ : Continuous ζ) (hcs : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hmass : ∫ x, ζ x = 1) :
    let k (x : EuclideanSpace ℝ (Fin d)) := radialMollifier ζ m (-x.ofLp)
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let hΦ := block_true_flux_memLp_two hP hκ ν σ hν hσ e F n hD
    let J := blockStationaryAverage hP k (hΦ.toLp Φ)
    let G := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e) + blockStationaryAverage hP k F
    let A ω x := ν • (1 : Mat d) + κ ω x
    let g ω x := blockGradientRealization e F ω x
    Integrable k ∧
      (∀ᵐ ω ∂P.toMeasure,
        G ω = ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (g ω y)) ∧
      (∀ᵐ ω ∂P.toMeasure,
        J ω = ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (matVecMul (A ω y) (g ω y))) ∧
      (∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
        shellRealization (⇑G) ω x = ∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (g ω y)) := by
  intro k Φ hΦ J G A g
  let ψ := radialMollifier ζ m
  have hzero (x : Vec d) (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra hf
    exact (not_lt_of_ge hx) (hs (subset_tsupport (f := ζ) hf))
  obtain ⟨hc, hcomp, _, _, _, hInt⟩ := radial_mollifier_spec ζ m hζ hcs hnn hrad hzero hmass
  have hi : Integrable (ψ ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)) :=
    hc.integrable_of_hasCompactSupport hcomp
  have hk : Integrable k := by
    have H := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
    change Integrable (fun x : EuclideanSpace ℝ (Fin d) => ψ (toEuc.symm (-x))) at H
    simpa only [k, ψ, map_neg, show (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d) =
      fun x => x.ofLp from rfl] using H
  have hψ : Integrable ψ := by
    have H := (measurePreserving_toEuc d).integrable_comp_of_integrable hi
    have he : (ψ ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d)) ∘ toEuc = ψ := by
      funext x
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact he ▸ H
  have hk₁ : ∫ x, k x = 1 := by
    have H := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (ψ ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
    change (∫ x, ψ (toEuc.symm (-x))) = _ at H
    simp only [map_neg] at H
    exact H.trans hInt
  let E := HilbertVec.ofVec e
  let f (ω : ShellSequence d) := E + F ω
  let F₀ := Lp.const (p := 2) P.toMeasure E + F
  have hF₀ : (⇑F₀ : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] f := by
    filter_upwards [Lp.coeFn_add (Lp.const (p := 2) P.toMeasure E) F,
      Lp.coeFn_const 2 P.toMeasure E] with ω h₁ h₂
    rw [show F₀ = Lp.const (p := 2) P.toMeasure E + F from rfl, h₁, Pi.add_apply, h₂]
    rfl
  have hG : blockStationaryAverage hP k F₀ = G := block_stationaryAverage_affine hP hk hk₁ E F
  have hg (ω : ShellSequence d) (x : Vec d) :
      shellRealization f ω x = HilbertVec.ofVec (g ω x) := by
    change E + (shellRealization (⇑F) ω x) =
      HilbertVec.ofVec (e + (shellRealization (⇑F) ω x).toVec)
    change _ = (HilbertVec.ofVecL d) _
    rw [map_add]
    change _ = E + HilbertVec.ofVec (shellRealization (⇑F) ω x).toVec
    rw [HilbertVec.ofVec_toVec]
  have hflux (ω : ShellSequence d) (x : Vec d) :
      shellRealization Φ ω x = HilbertVec.ofVec (matVecMul (A ω x) (g ω x)) := by
    rw [← HilbertVec.ofVec_toVec (shellRealization Φ ω x)]
    unfold shellRealization
    rw [shellSkewFlux_toVec, hκ.2.2.2.1, zero_add]
    change HilbertVec.ofVec (matVecMul (A ω x) (f (ShellField.translateSequence x ω)).toVec) = _
    change HilbertVec.ofVec (matVecMul (A ω x) (shellRealization f ω x).toVec) = _
    rw [hg, HilbertVec.toVec_ofVec]
  obtain ⟨hGo, hGs⟩ := ae_block_average_physical hP hψ F₀ hF₀
  obtain ⟨hJo, _⟩ := ae_block_average_physical hP hψ (hΦ.toLp Φ) hΦ.coeFn_toLp
  change ⇑(blockStationaryAverage hP k F₀) =ᵐ[P.toMeasure] _ at hGo
  change ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume,
    shellRealization (⇑(blockStationaryAverage hP k F₀)) ω x = _ at hGs
  rw [hG] at hGo hGs
  refine ⟨hk, ?_, ?_, ?_⟩
  · exact hGo.mono fun ω hω => by
      change G ω = ∫ y, ψ (-y) • shellRealization f ω y at hω
      simpa only [ψ, hg] using hω
  · exact hJo.mono fun ω hω => by
      change J ω = ∫ y, ψ (-y) • shellRealization Φ ω y at hω
      simpa only [ψ, hflux] using hω
  · simpa only [ψ, hg] using hGs

end SpontaneousStochasticity.Energy
