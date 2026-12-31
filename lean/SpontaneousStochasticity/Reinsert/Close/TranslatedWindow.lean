module

public import SpontaneousStochasticity.Reinsert.Close.MollifiedWindow
import SpontaneousStochasticity.Radial.ReadoutTransport
import SpontaneousStochasticity.Ergodic.ShellStationarity

/-! # The translated radial window for the mollified correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Radial FractionalNecas
open ZeroTraceNegativeNorm Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Convolution

/-- Translating the observation cube into the centered frame leaves
the spatial norm of the mollified derivative unchanged. -/
theorem reinsertion_translated_mollified_window_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → ShellSequence d) (hT : MeasurePreserving T μ P.toMeasure)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (m : ℤ)
    (z : Vec d) (F F₀ : ShellGradientL2 P) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let θ := necasCubeMeasure z ((3 : ℝ) ^ (m + 2))
    let W (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization F ω y - shellRealization F₀ ω y)
    MemLp W p P.toMeasure →
    ∀ w : Ω → H1Function Q,
      (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volume.restrict Q] fun y =>
        (shellRealization F (T ω) y).toVec - (shellRealization F₀ (T ω) y).toVec) →
    let M ω := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator (w ω).toFun
    let N (ω : Ω) := eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ (M ω) x) (basisVec i))) 2 θ
    MemLp N p μ ∧ eLpNorm N p μ ≤ eLpNorm W p P.toMeasure := by
  intro Q θ W hW w hw M N
  let Q₀ := openCubeSet (originCube d (m + 3))
  let w₀ (ω : Ω) := ((w ω).castDomain (openCube_eq_translateSet_originCube z (m + 3))).untranslate z
  let T₀ := ShellField.translateSequence z ∘ T
  have hT₀ := (Ergodic.shellLaw_measurePreserving_translate hP z).comp hT
  have hmap := measurePreserving_addRight_restrict_translateSet z Q₀
  rw [← openCube_eq_translateSet_originCube z (m + 3)] at hmap
  have hW₀ : ∀ᵐ ω ∂μ, (w₀ ω).grad =ᵐ[volume.restrict Q₀] fun y =>
      (shellRealization F (T₀ ω) y).toVec - (shellRealization F₀ (T₀ ω) y).toVec := by
    filter_upwards [hw] with ω hω
    filter_upwards [hmap.quasiMeasurePreserving.ae_eq_comp hω] with x hx
    have H : ShellField.translateSequence x (ShellField.translateSequence z (T ω)) =
        ShellField.translateSequence (x + z) (T ω) := by
      funext j
      apply ShellField.ext
      intro y
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
    simpa only [w₀, H1Function.untranslate_grad, H1Function.grad_castDomain,
      T₀, Function.comp_apply, shellRealization, H] using hx
  let N₀ (ω : Ω) := eLpNorm (fun x => HilbertVec.ofVec (fun i =>
    (fderiv ℝ (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q₀.indicator (w₀ ω).toFun) x)
      (basisVec i))) 2 (normalizedCubeMeasure (originCube d (m + 2)))
  have he : N₀ = N := funext fun ω => (radial_translate_oscillation_readout z m (m + 3) ζ (w ω)).2.2
  have hQe : Q₀ = openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)) := by
    have H := openCube_eq_translateSet_originCube (0 : Vec d) (m + 3)
    rw [translateSet_zero] at H
    exact H.symm
  let w' (ω : Ω) := (w₀ ω).castDomain hQe
  have hw' : ∀ᵐ ω ∂μ, (w' ω).grad =ᵐ[volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))]
      fun y => (shellRealization F (T₀ ω) y).toVec - (shellRealization F₀ (T₀ ω) y).toVec := by
    simp only [w', H1Function.grad_castDomain, ← hQe]
    exact hW₀
  obtain ⟨h₀, h₀n⟩ := reinsertion_mollified_window_moment hP T₀ hT₀ ζ hζ hζc hζs m F F₀ hp hpt
    hW w' hw'
  have hη : normalizedCubeMeasure (originCube d (m + 2)) =
      necasCubeMeasure (0 : Vec d) ((3 : ℝ) ^ (m + 2)) := by
    have H := (measurePreserving_add_openCube (0 : Vec d) (m + 2)).map_eq
    rw [show (MeasurableEquiv.addRight (0 : Vec d) : Vec d → Vec d) = id by
      funext x; exact add_zero x, Measure.map_id] at H
    exact H
  have h₀' : MemLp N₀ p μ ∧ eLpNorm N₀ p μ ≤ eLpNorm W p P.toMeasure := by
    dsimp only [N₀]
    rw [hη, hQe]
    simpa only [w', H1Function.toFun_castDomain] using And.intro h₀ h₀n
  rwa [he] at h₀'

end SpontaneousStochasticity.Reinsert
