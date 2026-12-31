module

public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Diffstat.FluxTest
import SpontaneousStochasticity.Grad.Mixing
import SpontaneousStochasticity.Flux.StationaryTest
import SpontaneousStochasticity.Ergodic.WeightedLimit
import Mathlib.MeasureTheory.Function.Holder

/-! # The two-viscosity pairing for the retained cutoff

The weighted spatial averages of the two cross products vanish separately.
Skew cancellation gives integrability on the sample space for their difference.
-/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem neg_shellSkewOperator_apply
    (κ : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) (u : HilbertVec d) :
    shellSkewOperator (fun ω x => -κ ω x) ω u = -shellSkewOperator κ ω u := by
  change matToHilbertOperator d (-κ ω 0) u = -matToHilbertOperator d (κ ω 0) u
  rw [map_neg, neg_apply]

private theorem inner_shellSkewOperator_swap
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ω : ShellSequence d) (u v : HilbertVec d) :
    ⟪shellSkewOperator κ ω u, v⟫_ℝ = ⟪shellSkewOperator (fun ω x => -κ ω x) ω v, u⟫_ℝ := by
  have hh := inner_shellSkewOperator_self_eq_zero hκ ω (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_shellSkewOperator_self_eq_zero hκ ω u,
    inner_shellSkewOperator_self_eq_zero hκ ω v, zero_add, add_zero] at hh
  rw [neg_shellSkewOperator_apply, inner_neg_left]
  exact eq_neg_of_add_eq_zero_left hh

private theorem skewFlux_cross_sub
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : ℝ) (e : Vec d) (F H : ShellGradientL2 P) (ω : ShellSequence d) :
    let E := HilbertVec.ofVec e
    let G (ω : ShellSequence d) := E + F ω
    let K (ω : ShellSequence d) := E + H ω
    let Φ := shellSkewFlux ν₂ κ G
    let Ψ := shellSkewFlux ν₁ (fun ω x => -κ ω x) K
    ⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ =
      (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ - ⟪Φ ω, E⟫_ℝ + ⟪Ψ ω, E⟫_ℝ := by
  intro E G K Φ Ψ
  have h₁ : ⟪Φ ω, K ω⟫_ℝ = ⟪Φ ω, E⟫_ℝ + ⟪Φ ω, H ω⟫_ℝ := inner_add_right ..
  have h₂ : ⟪Ψ ω, G ω⟫_ℝ = ⟪Ψ ω, E⟫_ℝ + ⟪Ψ ω, F ω⟫_ℝ := inner_add_right ..
  have h₃ : ⟪Φ ω, K ω⟫_ℝ - ⟪Ψ ω, G ω⟫_ℝ = (ν₂ - ν₁) * ⟪G ω, K ω⟫_ℝ := by
    change ⟪shellSkewFlux ν₂ κ G ω, K ω⟫_ℝ -
      ⟪shellSkewFlux ν₁ (fun ω x => -κ ω x) K ω, G ω⟫_ℝ = _
    rw [shellSkewFlux, shellSkewFlux, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left,
      inner_shellSkewOperator_swap hκ ω (G ω) (K ω), real_inner_comm (K ω) (G ω)]
    ring
  linarith only [h₁, h₂, h₃]

private theorem integrable_skewFlux_of_memLp_two
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : MemLp G 2 P.toMeasure) :
    Integrable (shellSkewFlux ν κ G) P.toMeasure := by
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
    memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two

/-- Cross-testing an actual forward and adjoint gradient needs only local spatial
integrability of the individual pairings. Their pointwise difference is in sample L¹. -/
theorem stationary_cross_flux_test (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : {v : ℝ // 0 < v}) (e : Vec d) :
    let E := HilbertVec.ofVec e
    let F := stationaryCorrection hP hκ ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν₁ e
    let Φ := shellSkewFlux ν₂.1 κ (fun ω => E + F ω)
    let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) (fun ω => E + H ω)
    let f (ω : ShellSequence d) := ⟪Φ ω, H ω⟫_ℝ
    let g (ω : ShellSequence d) := ⟪Ψ ω, F ω⟫_ℝ
    let Q := openCube (0 : Vec d) 1
    Integrable (fun ω => f ω - g ω) P.toMeasure ∧
      ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Q ∧ (∫ x in Q, χ x) = 1 ∧ ∀ᵐ ω ∂P.toMeasure,
          (∀ R : ℝ, 0 < R →
            IntegrableOn (fun x => χ x * shellRealization f ω (R • x)) Q ∧
            IntegrableOn (fun x => χ x * shellRealization g ω (R • x)) Q) ∧
          Tendsto (fun R : ℝ => ∫ x in Q, χ x * shellRealization f ω (R • x)) atTop (𝓝 0) ∧
          Tendsto (fun R : ℝ => ∫ x in Q, χ x * shellRealization g ω (R • x)) atTop (𝓝 0) := by
  intro E F H Φ Ψ f g Q
  have hG : MemLp (fun ω => E + F ω) 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hK : MemLp (fun ω => E + H ω) 2 P.toMeasure := (memLp_const E).add (Lp.memLp H)
  have hIΦ := integrable_skewFlux_of_memLp_two hκ ν₂.1 hG
  have hIΨ := integrable_skewFlux_of_memLp_two (stationarySkewField_neg hκ) ν₁.1 hK
  have hI := memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG hK)
  refine ⟨?_, ?_⟩
  · have he := funext (skewFlux_cross_sub hκ ν₁.1 ν₂.1 e F H)
    rw [show (fun ω => f ω - g ω) = _ from he]
    exact (((hI.const_mul (ν₂.1 - ν₁.1)).sub (hIΦ.inner_const E)).add (hIΨ.inner_const E))
  · obtain ⟨χ, hχ, hc, hs, hnorm⟩ := exists_viscosity_test_weight (d := d)
    refine ⟨χ, hχ, hc, hs, hnorm, ?_⟩
    have hF := stationaryCorrection_spec hP hκ ν₂ e
    have hH := stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν₁ e
    filter_upwards [ae_cutoff_flux_test_with_weight hP hκ ν₂.1 e F hF H hH.1 hχ hc hs hnorm,
      ae_cutoff_flux_test_with_weight hP (stationarySkewField_neg hκ) ν₁.1 e H hH F hF.1
        hχ hc hs hnorm] with ω hf hg
    exact ⟨fun R hR => ⟨hf.1 R hR, hg.1 R hR⟩, hf.2, hg.2⟩

private theorem integral_cross_flux_sub_eq_zero (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : {v : ℝ // 0 < v}) (e : Vec d) :
    let E := HilbertVec.ofVec e
    let F := stationaryCorrection hP hκ ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν₁ e
    let Φ := shellSkewFlux ν₂.1 κ (fun ω => E + F ω)
    let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) (fun ω => E + H ω)
    (∫ ω, (⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ) ∂P.toMeasure) = 0 := by
  intro E F H Φ Ψ
  let f (ω : ShellSequence d) := ⟪Φ ω, H ω⟫_ℝ
  let g (ω : ShellSequence d) := ⟪Ψ ω, F ω⟫_ℝ
  let k (ω : ShellSequence d) := f ω - g ω
  let Q := openCube (0 : Vec d) 1
  let : IsFiniteMeasure (volumeMeasureOn Q) := Flux.flux_finite_unitCube
  obtain ⟨hi, χ, hχ, hc, hs, hnorm, hlim⟩ := stationary_cross_flux_test hP hκ ν₁ ν₂ e
  -- The original combined field is measurable, so the ergodic limit uses the same representatives.
  have hΦ : StronglyMeasurable Φ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₂.1 (stronglyMeasurable_shellSkewOperator hκ)
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable F))
  have hΨ : StronglyMeasurable Ψ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₁.1
    (stronglyMeasurable_shellSkewOperator (stationarySkewField_neg hκ))
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable H))
  have hk : Measurable k := ((hΦ.inner (Lp.stronglyMeasurable H)).sub
    (hΨ.inner (Lp.stronglyMeasurable F))).measurable
  have hi' := memLp_one_iff_integrable.mp
    (memLp_shellRealization (memLp_one_iff_integrable.mpr hi) hP (volumeMeasureOn Q))
  have hw := Ergodic.ae_tendsto_stationary_weighted
    (fun z => Ergodic.shellLaw_measurePreserving_translate hP (Ergodic.latticeCast z))
    Ergodic.shellLattice_translate_add (shell_lattice_ergodic hP)
    (measurable_shellRealization hk).stronglyMeasurable (shellRealization_latticeStationary k) hi'
  have he : ∀ᵐ ω ∂P.toMeasure, (∫ ω, k ω ∂P.toMeasure) = 0 := by
    filter_upwards [hw, hlim] with ω hwω ⟨hI, hf, hg⟩
    have h := hwω χ hχ.continuous hc hs
    rw [hnorm, one_smul, stationaryMean_shellRealization hP hk hi] at h
    have hzero := hf.sub hg
    rw [sub_zero] at hzero
    refine tendsto_nhds_unique h (hzero.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← integral_sub (hI R hR).1 (hI R hR).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (mul_sub (χ x) _ _).symm
  exact he.exists.choose_spec

/-- The finite difference of the effective diffusivity is the viscosity increment times the
stationary forward-adjoint pairing. -/
theorem effectiveDiffusivity_sub_eq (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (e : Vec d) (he : vecNormSq e = 1) (ν₁ ν₂ : {v : ℝ // 0 < v}) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν₁ e
    (effectiveDiffusivity P hP m ν₂ : ℝ) - (effectiveDiffusivity P hP m ν₁ : ℝ) =
      (ν₂.1 - ν₁.1) * ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ := by
  intro hκ F H
  let κ (ω : ShellSequence d) (x : Vec d) := Blocks.retainedShellSum m ∅ ∅ ω x
  let E := HilbertVec.ofVec e
  let G (ω : ShellSequence d) := E + F ω
  let K (ω : ShellSequence d) := E + H ω
  let Φ := shellSkewFlux ν₂.1 κ G
  let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) K
  let s₁ := (effectiveDiffusivity P hP m ν₁ : ℝ)
  let s₂ := (effectiveDiffusivity P hP m ν₂ : ℝ)
  have hG : MemLp G 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hK : MemLp K 2 P.toMeasure := (memLp_const E).add (Lp.memLp H)
  have hIΦ : Integrable Φ P.toMeasure := integrable_skewFlux_of_memLp_two hκ ν₂.1 hG
  have hIΨ : Integrable Ψ P.toMeasure :=
    integrable_skewFlux_of_memLp_two (stationarySkewField_neg hκ) ν₁.1 hK
  have hI := memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG hK)
  have hj₂ : (∫ ω, Φ ω ∂P.toMeasure) = s₂ • E :=
    (cutoff_stationary_flux_energy hP m ν₂ e he).1
  have hj₁ : (∫ ω, Ψ ω ∂P.toMeasure) = s₁ • E :=
    (cutoff_stationary_flux_energy hP m ν₁ e he).2.1
  have hunit : ⟪E, E⟫_ℝ = 1 := by
    simpa only [E, HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecNormSq] using he
  have hflux₂ : (∫ ω, ⟪Φ ω, E⟫_ℝ ∂P.toMeasure) = s₂ := by
    have hswap : (fun ω => ⟪Φ ω, E⟫_ℝ) = fun ω => ⟪E, Φ ω⟫_ℝ :=
      funext fun ω => real_inner_comm _ _
    rw [hswap, integral_inner hIΦ, hj₂, real_inner_smul_right, hunit, mul_one]
  have hflux₁ : (∫ ω, ⟪Ψ ω, E⟫_ℝ ∂P.toMeasure) = s₁ := by
    have hswap : (fun ω => ⟪Ψ ω, E⟫_ℝ) = fun ω => ⟪E, Ψ ω⟫_ℝ :=
      funext fun ω => real_inner_comm _ _
    rw [hswap, integral_inner hIΨ, hj₁, real_inner_smul_right, hunit, mul_one]
  have hpair : ⟪stationaryFullGradient P e F, stationaryFullGradient P e H⟫_ℝ =
      ∫ ω, ⟪G ω, K ω⟫_ℝ ∂P.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e H]
      with ω hF hH
    exact congrArg₂ (inner ℝ) hF hH
  have hz := integral_cross_flux_sub_eq_zero hP hκ ν₁ ν₂ e
  change (∫ ω, (⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ) ∂P.toMeasure) = 0 at hz
  have hc : (fun ω => ⟪Φ ω, H ω⟫_ℝ - ⟪Ψ ω, F ω⟫_ℝ) =
      fun ω => (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ - ⟪Φ ω, E⟫_ℝ + ⟪Ψ ω, E⟫_ℝ :=
    funext (skewFlux_cross_sub hκ ν₁.1 ν₂.1 e F H)
  have hI' : Integrable (fun ω => ⟪G ω, K ω⟫_ℝ) P.toMeasure := hI
  let a (ω : ShellSequence d) := (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ
  let b (ω : ShellSequence d) := ⟪Φ ω, E⟫_ℝ
  let c (ω : ShellSequence d) := ⟪Ψ ω, E⟫_ℝ
  have ha : Integrable a P.toMeasure := hI'.const_mul _
  have hb : Integrable b P.toMeasure := hIΦ.inner_const E
  have hci : Integrable c P.toMeasure := hIΨ.inner_const E
  rw [hc] at hz
  change (∫ ω, ((a - b) + c) ω ∂P.toMeasure) = 0 at hz
  rw [integral_add' (ha.sub hb) hci, integral_sub' ha hb] at hz
  change (∫ ω, (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ ∂P.toMeasure) -
    (∫ ω, ⟪Φ ω, E⟫_ℝ ∂P.toMeasure) + (∫ ω, ⟪Ψ ω, E⟫_ℝ ∂P.toMeasure) = 0 at hz
  rw [integral_const_mul, hflux₁, hflux₂, ← hpair] at hz
  change s₂ - s₁ = _
  linarith only [hz]

end SpontaneousStochasticity.Diffstat
