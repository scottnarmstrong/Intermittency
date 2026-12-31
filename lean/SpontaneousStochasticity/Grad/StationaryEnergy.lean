module

public import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Grad.StationaryPairing
import Mathlib.MeasureTheory.Function.L2Space

/-! # Uniqueness and the stationary energy identity

Skew symmetry makes the two flux–gradient products integrable. The
stationary pairing then gives coercivity of the difference and the mean
energy identity for a single gradient.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem integrable_shellSkewFlux
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : MemLp G 2 P.toMeasure) :
    Integrable (shellSkewFlux ν κ G) P.toMeasure := by
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
    memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two

private theorem shellSkewFlux_inner_self
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (G : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    ⟪shellSkewFlux ν κ G ω, G ω⟫_ℝ = ν * ‖G ω‖ ^ 2 := by
  rw [shellSkewFlux, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_shellSkewOperator_self_eq_zero hκ, add_zero]

private theorem stationarity_diff_test_integrable
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun ω => vecDot (matVecMul (ν • (1 : Mat d) + κ ω 0) (e + (F ω).toVec))
      (shellSmoothedGradient g ψ ω).toVec) P.toMeasure := by
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let V := shellSmoothedGradient g ψ
  have hK := continuous_shellKernelGradient hψ
  have hK' : Integrable (shellKernelGradient ψ) := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  have hV : MemLp V ∞ P.toMeasure := by
    refine memLp_top_of_bound
      ((measurable_shellKernelAverage hK.measurable hg).neg.stronglyMeasurable.aestronglyMeasurable)
      (B * ∫ y, ‖shellKernelGradient ψ y‖) (Eventually.of_forall fun ω => ?_)
    change ‖-shellKernelAverage (shellKernelGradient ψ) g ω‖ ≤ _
    rw [norm_neg]
    exact norm_shellKernelAverage_le hK' hB ω
  have hΦ := integrable_shellSkewFlux hκ ν
    (show MemLp G 2 P.toMeasure from (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F))
  have hi := memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1
    (memLp_one_iff_integrable.mpr hΦ) hV)
  apply hi.congr
  exact Eventually.of_forall fun ω => by
    change ⟪shellSkewFlux ν κ G ω, V ω⟫_ℝ = _
    rw [HilbertVec.inner_def, shellSkewFlux_toVec]
    rfl

private theorem isShellStationaryGradient_sub
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) {F₁ F₂ : ShellGradientL2 P}
    (h₁ : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F₁)
    (h₂ : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F₂) :
    IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) 0 (F₁ - F₂) := by
  refine ⟨Submodule.sub_mem _ h₁.1 h₂.1, ?_⟩
  intro g hg ⟨B, hB⟩ ψ hψ hc
  let a (ω : ShellSequence d) := ν • (1 : Mat d) + κ ω 0
  let V (ω : ShellSequence d) := (shellSmoothedGradient g ψ ω).toVec
  let H (F : ShellGradientL2 P) (ω : ShellSequence d) :=
    vecDot (matVecMul (a ω) (e + (F ω).toVec)) (V ω)
  have hI (F : ShellGradientL2 P) : Integrable (H F) P.toMeasure :=
    stationarity_diff_test_integrable hκ ν e F hg hB (hψ.of_le (by simp)) hc
  calc
    _ = ∫ ω, H F₁ ω - H F₂ ω ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub F₁ F₂] with ω hω
      change vecDot (matVecMul (a ω) (0 + ((F₁ - F₂) ω).toVec)) (V ω) = _
      rw [hω, zero_add]
      change vecDot (matVecMul (a ω) ((F₁ ω).toVec - (F₂ ω).toVec)) (V ω) = _
      have he : (e + (F₁ ω).toVec) - (e + (F₂ ω).toVec) =
          (F₁ ω).toVec - (F₂ ω).toVec := by abel
      rw [← he]
      simp only [H, sub_eq_add_neg, matVecMul_add, matVecMul_neg, vecDot_add_left, vecDot_neg_left]
    _ = _ := by
      rw [integral_sub (hI F₁) (hI F₂)]
      exact sub_eq_zero.mpr ((h₁.2 g hg ⟨B, hB⟩ ψ hψ hc).trans (h₂.2 g hg ⟨B, hB⟩ ψ hψ hc).symm)

/-- There is at most one stationary potential gradient for a given slope. -/
theorem shell_stationary_gradient_unique (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) {F₁ F₂ : ShellGradientL2 P}
    (h₁ : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F₁)
    (h₂ : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F₂) : F₁ = F₂ := by
  let F := F₁ - F₂
  have hF := isShellStationaryGradient_sub hκ ν e h₁ h₂
  have hdiv := ae_stationary_gradient_flux_divergence_free hP hκ ν 0 F hF
  have hdiv' : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ triadicCube d M →
        ∫ x in (triadicCube d M : Set (Vec d)),
          vecDot (shellRealization (shellSkewFlux ν κ F) ω x).toVec
            (fun i => fderiv ℝ ψ x (basisVec i)) = 0 := by
    simpa only [show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, zero_add] using hdiv
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  have he : (fun ω => ⟪shellSkewFlux ν κ F ω, F ω⟫_ℝ) =
      fun ω => ν * ‖F ω‖ ^ 2 := funext (shellSkewFlux_inner_self hκ ν F)
  have hi : Integrable (fun ω => ⟪shellSkewFlux ν κ F ω, F ω⟫_ℝ) P.toMeasure :=
    he.symm ▸ hsq.const_mul ν
  have hz := integral_inner_eq_zero_of_stationary_flux hP hκ ν (Lp.stronglyMeasurable F)
    (Lp.memLp F) F hF.1 hdiv' hi
  rw [he, integral_const_mul, mul_eq_zero] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1 (hz.resolve_left hν.ne')
  apply Lp.ext
  filter_upwards [hzero, Lp.coeFn_sub F₁ F₂] with ω hω hDiff
  have hFω : F ω = 0 := by
    apply norm_eq_zero.mp
    change ‖F ω‖ ^ 2 = 0 at hω
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using hω)
  exact sub_eq_zero.mp (hDiff.symm.trans hFω)

/-- The energy identity for the stationary gradient, in the sample
Hilbert space. -/
theorem shell_stationary_gradient_energy (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    ν * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure) =
      ⟪HilbertVec.ofVec e, ∫ ω, shellSkewFlux ν κ G ω ∂P.toMeasure⟫_ℝ := by
  let E := HilbertVec.ofVec e
  let G (ω : ShellSequence d) := E + F ω
  let Φ := shellSkewFlux ν κ G
  have hG : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hG₂ : MemLp G 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hΦ := integrable_shellSkewFlux hκ ν hG₂
  have hsq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG₂
  have he : (fun ω => ⟪Φ ω, F ω⟫_ℝ) =
      fun ω => ν * ‖G ω‖ ^ 2 - ⟪Φ ω, E⟫_ℝ := by
    funext ω
    have hh := shellSkewFlux_inner_self hκ ν G ω
    change ⟪Φ ω, E + F ω⟫_ℝ = _ at hh
    rw [inner_add_right] at hh
    linarith only [hh]
  have hi : Integrable (fun ω => ⟪Φ ω, F ω⟫_ℝ) P.toMeasure :=
    he.symm ▸ (hsq.const_mul ν).sub (hΦ.inner_const E)
  have hz := integral_inner_eq_zero_of_stationary_flux hP hκ ν hG hG₂ F hF.1
    (ae_stationary_gradient_flux_divergence_free hP hκ ν e F hF) hi
  change (∫ ω, ⟪Φ ω, F ω⟫_ℝ ∂P.toMeasure) = 0 at hz
  rw [he, integral_sub (hsq.const_mul ν) (hΦ.inner_const E), integral_const_mul] at hz
  change _ = ⟪E, ∫ ω, Φ ω ∂P.toMeasure⟫_ℝ
  rw [← integral_inner hΦ E]
  exact (sub_eq_zero.mp hz).trans (integral_congr_ae (Eventually.of_forall fun ω => real_inner_comm _ _))

end SpontaneousStochasticity.Grad
