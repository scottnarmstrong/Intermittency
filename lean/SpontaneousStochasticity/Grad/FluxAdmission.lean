module

public import SpontaneousStochasticity.Grad.StationaryPairing
public import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.FluxRealization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.Holder

/-! # Realization and admission of stationary flux differences -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Distributional divergence freedom from the stationary tests, for
any square-integrable stationary input to the skew flux. -/
theorem ae_skewFlux_divergence_free_of_stationary_tests (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : StronglyMeasurable G)
    (hG₂ : MemLp G 2 P.toMeasure)
    (htest : ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ ω, ⟪shellSkewFlux ν κ G ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0) :
    ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization (shellSkewFlux ν κ G) ω x).toVec
            (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
  have hΦ := stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν
    (stronglyMeasurable_shellSkewOperator hκ) hG
  have hI : Integrable (shellSkewFlux ν κ G) P.toMeasure := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      memLp_shellSkewFlux hκ ν hG₂ (q := 1) le_rfl one_lt_two
  exact ae_shell_flux_divergence_free hP hΦ.measurable hI htest
    (ae_memLp_two_shellSkewFlux hP hκ ν hG.measurable hG₂)

private theorem local_flux_test_integrable {U : Set (Vec d)}
    {Φ : Vec d → HilbertVec d} (hΦ : MemLp Φ 2 (volumeMeasureOn U))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => vecDot (Φ x).toVec (fun i => fderiv ℝ ψ x (basisVec i))) (volumeMeasureOn U) := by
  have hD : MemLp (shellKernelGradient ψ) 2 (volumeMeasureOn U) :=
    ((continuous_shellKernelGradient hψ).memLp_of_hasCompactSupport
      (μ := volume) (p := 2) (hasCompactSupport_shellKernelGradient hc)).mono_measure Measure.restrict_le_self
  have hI := memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hΦ hD)
  apply hI.congr
  exact Eventually.of_forall fun x => by
    change ⟪Φ x, shellKernelGradient ψ x⟫_ℝ = _
    rw [HilbertVec.inner_def]
    rfl

/-- Two gradients may come from different coefficients and viscosities.
The difference of their fluxes still admits the spatial pairing limit,
and the mean-pairing clause for each integrable product. -/
theorem shell_stationary_gradient_flux_difference_admitted (hP : ShellLaw d gamma cstar P)
    {κ₁ κ₂ : ShellSequence d → Vec d → Mat d} {ρ₁ ρ₂ : ℝ}
    (hκ₁ : Blocks.IsStationarySkewField P κ₁ ρ₁) (hκ₂ : Blocks.IsStationarySkewField P κ₂ ρ₂)
    (ν₁ ν₂ : ℝ) (e₁ e₂ : Vec d) (F₁ F₂ : ShellGradientL2 P)
    (hF₁ : IsShellStationaryGradient P (fun ω => ν₁ • (1 : Mat d) + κ₁ ω 0) e₁ F₁)
    (hF₂ : IsShellStationaryGradient P (fun ω => ν₂ • (1 : Mat d) + κ₂ ω 0) e₂ F₂)
    (V : ShellGradientL2 P) (hV : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    let Φ (ω : ShellSequence d) :=
      shellSkewFlux ν₁ κ₁ (fun ω => HilbertVec.ofVec e₁ + F₁ ω) ω -
      shellSkewFlux ν₂ κ₂ (fun ω => HilbertVec.ofVec e₂ + F₂ ω) ω
    let f (ω : ShellSequence d) := ⟪Φ ω, V ω⟫_ℝ
    let Q₀ : Set (Vec d) := openCube 0 1
    (∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Q₀ ∧
      (∫ x in Q₀, χ x) = 1 ∧ ∀ᵐ ω ∂P.toMeasure,
        Tendsto (fun R : ℝ => ∫ x in Q₀, χ x * shellRealization f ω (R • x)) atTop (𝓝 0)) ∧
    (Integrable f P.toMeasure → (∫ ω, f ω ∂P.toMeasure) = 0) := by
  let G₁ (ω : ShellSequence d) := HilbertVec.ofVec e₁ + F₁ ω
  let G₂ (ω : ShellSequence d) := HilbertVec.ofVec e₂ + F₂ ω
  let Φ₁ := shellSkewFlux ν₁ κ₁ G₁
  let Φ₂ := shellSkewFlux ν₂ κ₂ G₂
  let Φ (ω : ShellSequence d) := Φ₁ ω - Φ₂ ω
  have hG₁ : StronglyMeasurable G₁ := stronglyMeasurable_const.add (Lp.stronglyMeasurable F₁)
  have hG₂ : StronglyMeasurable G₂ := stronglyMeasurable_const.add (Lp.stronglyMeasurable F₂)
  have hG₁₂ : MemLp G₁ 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e₁)).add (Lp.memLp F₁)
  have hG₂₂ : MemLp G₂ 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e₂)).add (Lp.memLp F₂)
  have hΦ₁ : StronglyMeasurable Φ₁ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₁ (stronglyMeasurable_shellSkewOperator hκ₁) hG₁
  have hΦ₂ : StronglyMeasurable Φ₂ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₂ (stronglyMeasurable_shellSkewOperator hκ₂) hG₂
  have hL₁ := ae_memLp_two_shellSkewFlux hP hκ₁ ν₁ hG₁.measurable hG₁₂
  have hL₂ := ae_memLp_two_shellSkewFlux hP hκ₂ ν₂ hG₂.measurable hG₂₂
  refine shell_stationary_flux_admission hP (Φ := Φ) (hΦ₁.sub hΦ₂) ?_ ?_ V hV ?_
  · intro q hq₁ hq₂
    exact (memLp_shellSkewFlux hκ₁ ν₁ hG₁₂ hq₁.le hq₂).sub
      (memLp_shellSkewFlux hκ₂ ν₂ hG₂₂ hq₁.le hq₂)
  · filter_upwards [hL₁, hL₂] with ω hl₁ hl₂
    exact fun M => (hl₁ M).sub (hl₂ M)
  · filter_upwards [hL₁, hL₂, ae_stationary_gradient_flux_divergence_free hP hκ₁ ν₁ e₁ F₁ hF₁,
      ae_stationary_gradient_flux_divergence_free hP hκ₂ ν₂ e₂ F₂ hF₂] with ω hl₁ hl₂ hd₁ hd₂
    intro M ψ hψ hc hs
    let D (x : Vec d) := fun i => fderiv ℝ ψ x (basisVec i)
    let L₁ (x : Vec d) := vecDot (shellRealization Φ₁ ω x).toVec (D x)
    let L₂ (x : Vec d) := vecDot (shellRealization Φ₂ ω x).toVec (D x)
    have hI₁ : Integrable L₁ (volumeMeasureOn (triadicCube d M)) :=
      local_flux_test_integrable (hl₁ M) (hψ.of_le (by simp)) hc
    have hI₂ : Integrable L₂ (volumeMeasureOn (triadicCube d M)) :=
      local_flux_test_integrable (hl₂ M) (hψ.of_le (by simp)) hc
    have he : (fun x => vecDot (shellRealization Φ ω x).toVec (D x)) = fun x => L₁ x - L₂ x := by
      funext x
      change vecDot ((shellRealization Φ₁ ω x).toVec - (shellRealization Φ₂ ω x).toVec) (D x) = _
      simp only [L₁, L₂, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
    change (∫ x in (triadicCube d M : Set (Vec d)), vecDot (shellRealization Φ ω x).toVec (D x)) = _
    rw [he, integral_sub hI₁ hI₂]
    exact sub_eq_zero.mpr ((hd₁ M ψ hψ hc hs).trans (hd₂ M ψ hψ hc hs).symm)

end SpontaneousStochasticity.Grad
