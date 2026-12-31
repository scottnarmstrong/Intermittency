module

public import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.Diffstat.Continuity
import SpontaneousStochasticity.Diffstat.FluxTest
import SpontaneousStochasticity.Grad.Mixing
import SpontaneousStochasticity.Flux.StationaryTest
import SpontaneousStochasticity.Ergodic.WeightedLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Holder

/-! # The mixed stationary pairing and the effective viscosity derivative -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Diffstat Filter Set
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem dirichlet_skew_inner_swap
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ω : ShellSequence d) (u v : HilbertVec d) :
    ⟪shellSkewOperator κ ω u, v⟫_ℝ = ⟪shellSkewOperator (fun ω x => -κ ω x) ω v, u⟫_ℝ := by
  have hh := inner_shellSkewOperator_self_eq_zero hκ ω (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_shellSkewOperator_self_eq_zero hκ ω u,
    inner_shellSkewOperator_self_eq_zero hκ ω v, zero_add, add_zero] at hh
  have he : shellSkewOperator (fun ω x => -κ ω x) ω v = -shellSkewOperator κ ω v := by
    change matToHilbertOperator d (-κ ω 0) v = -matToHilbertOperator d (κ ω 0) v
    rw [map_neg, neg_apply]
  rw [he, inner_neg_left]
  exact eq_neg_of_add_eq_zero_left hh

private theorem dirichlet_mixed_flux_cancellation (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : Set.Ioi (0 : ℝ)) (e e' : Vec d) :
    let F := stationaryCorrection hP hκ ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν₁ e'
    let G := fun ω => HilbertVec.ofVec e + F ω
    let K := fun ω => HilbertVec.ofVec e' + H ω
    let Φ := shellSkewFlux ν₂.1 κ G
    let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) K
    let a := fun ω => (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ
    let b := fun ω => ⟪Φ ω, HilbertVec.ofVec e'⟫_ℝ
    let c := fun ω => ⟪Ψ ω, HilbertVec.ofVec e⟫_ℝ
    (∫ ω, (a ω - b ω + c ω) ∂P.toMeasure) = 0 := by
  intro F H G K Φ Ψ a b c
  let f := fun ω => ⟪Φ ω, H ω⟫_ℝ
  let g := fun ω => ⟪Ψ ω, F ω⟫_ℝ
  let t := fun ω => f ω - g ω
  have he (ω : ShellSequence d) : t ω = a ω - b ω + c ω := by
    have h₁ : ⟪Φ ω, K ω⟫_ℝ = b ω + f ω := inner_add_right ..
    have h₂ : ⟪Ψ ω, G ω⟫_ℝ = c ω + g ω := inner_add_right ..
    have h₃ : ⟪Φ ω, K ω⟫_ℝ - ⟪Ψ ω, G ω⟫_ℝ = a ω := by
      change ⟪shellSkewFlux ν₂.1 κ G ω, K ω⟫_ℝ -
        ⟪shellSkewFlux ν₁.1 (fun ω x => -κ ω x) K ω, G ω⟫_ℝ = _
      rw [shellSkewFlux, shellSkewFlux, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left,
        dirichlet_skew_inner_swap hκ ω (G ω) (K ω), real_inner_comm (K ω) (G ω)]
      dsimp only [a]
      rw [real_inner_comm (K ω) (G ω)]
      ring
    change f ω - g ω = _
    linarith only [h₁, h₂, h₃]
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hK : MemLp K 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e')).add (Lp.memLp H)
  have hΦ : Integrable Φ P.toMeasure :=
    memLp_one_iff_integrable.mp (by
      simpa only [ENNReal.ofReal_one] using (memLp_shellSkewFlux hκ ν₂.1 hG le_rfl one_lt_two))
  have hΨ : Integrable Ψ P.toMeasure :=
    memLp_one_iff_integrable.mp (by
      simpa only [ENNReal.ofReal_one] using
        (memLp_shellSkewFlux (stationarySkewField_neg hκ) ν₁.1 hK le_rfl one_lt_two))
  have ha := (memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG hK)).const_mul
    (ν₂.1 - ν₁.1)
  have ht : Integrable t P.toMeasure := (ha.sub (hΦ.inner_const _)).add (hΨ.inner_const _) |>.congr
    (Eventually.of_forall fun ω => (he ω).symm)
  have hmΦ : StronglyMeasurable Φ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₂.1 (stronglyMeasurable_shellSkewOperator hκ)
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable F))
  have hmΨ : StronglyMeasurable Ψ := stronglyMeasurable_shellSkewFlux
    (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν₁.1 (stronglyMeasurable_shellSkewOperator (stationarySkewField_neg hκ))
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable H))
  have hmt : Measurable t := ((hmΦ.inner (Lp.stronglyMeasurable H)).sub
    (hmΨ.inner (Lp.stronglyMeasurable F))).measurable
  let Q := openCube (0 : Vec d) 1
  let : IsFiniteMeasure (volumeMeasureOn Q) := Flux.flux_finite_unitCube
  obtain ⟨χ, hχ, hcompact, hsupport, hnorm⟩ := exists_viscosity_test_weight (d := d)
  have hF := stationaryCorrection_spec hP hκ ν₂ e
  have hH := stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν₁ e'
  have hti := memLp_one_iff_integrable.mp
    (memLp_shellRealization (memLp_one_iff_integrable.mpr ht) hP (volumeMeasureOn Q))
  have hw := Ergodic.ae_tendsto_stationary_weighted
    (fun z => Ergodic.shellLaw_measurePreserving_translate hP (Ergodic.latticeCast z))
    Ergodic.shellLattice_translate_add (shell_lattice_ergodic hP)
    (measurable_shellRealization hmt).stronglyMeasurable (shellRealization_latticeStationary t) hti
  have hh : ∀ᵐ ω ∂P.toMeasure, (∫ ω, t ω ∂P.toMeasure) = 0 := by
    filter_upwards [hw, ae_cutoff_flux_test_with_weight hP hκ ν₂.1 e F hF H hH.1 hχ hcompact hsupport hnorm,
      ae_cutoff_flux_test_with_weight hP (stationarySkewField_neg hκ) ν₁.1 e' H hH F hF.1
        hχ hcompact hsupport hnorm] with ω hwω hf hg
    have hmean := hwω χ hχ.continuous hcompact hsupport
    rw [hnorm, one_smul, stationaryMean_shellRealization hP hmt ht] at hmean
    have hzero := hf.2.sub hg.2
    rw [sub_zero] at hzero
    refine tendsto_nhds_unique hmean (hzero.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← integral_sub (hf.1 R hR) (hg.1 R hR)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (mul_sub (χ x) _ _).symm
  exact (integral_congr_ae (Eventually.of_forall he)).symm.trans hh.exists.choose_spec

private theorem dirichlet_mixed_viscosity_difference (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν₁ ν₂ : Set.Ioi (0 : ℝ)) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν₂ e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν₁ e'
    ((effectiveDiffusivity P hP m ν₂ : ℝ) - effectiveDiffusivity P hP m ν₁) * vecDot e e' =
      (ν₂.1 - ν₁.1) * ⟪stationaryFullGradient P e F, stationaryFullGradient P e' H⟫_ℝ := by
  intro hκ F H
  let κ (ω : ShellSequence d) (x : Vec d) := Blocks.retainedShellSum m ∅ ∅ ω x
  let E := HilbertVec.ofVec e
  let E' := HilbertVec.ofVec e'
  let G := fun ω => E + F ω
  let K := fun ω => E' + H ω
  let Φ := shellSkewFlux ν₂.1 κ G
  let Ψ := shellSkewFlux ν₁.1 (fun ω x => -κ ω x) K
  let s₁ := (effectiveDiffusivity P hP m ν₁ : ℝ)
  let s₂ := (effectiveDiffusivity P hP m ν₂ : ℝ)
  have hG : MemLp G 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hK : MemLp K 2 P.toMeasure := (memLp_const E').add (Lp.memLp H)
  have hΦ : Integrable Φ P.toMeasure :=
    memLp_one_iff_integrable.mp (by
      simpa only [ENNReal.ofReal_one] using (memLp_shellSkewFlux hκ ν₂.1 hG le_rfl one_lt_two))
  have hΨ : Integrable Ψ P.toMeasure :=
    memLp_one_iff_integrable.mp (by
      simpa only [ENNReal.ofReal_one] using
        (memLp_shellSkewFlux (stationarySkewField_neg hκ) ν₁.1 hK le_rfl one_lt_two))
  have hI : Integrable (fun ω => ⟪G ω, K ω⟫_ℝ) P.toMeasure :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hG hK)
  have hf₂ : (∫ ω, ⟪Φ ω, E'⟫_ℝ ∂P.toMeasure) = s₂ * vecDot e e' := by
    have hswap : (fun ω => ⟪Φ ω, E'⟫_ℝ) = fun ω => ⟪E', Φ ω⟫_ℝ :=
      funext fun ω => real_inner_comm _ _
    have hmean : (∫ ω, Φ ω ∂P.toMeasure) = s₂ • E :=
      (cutoff_stationary_flux_energy hP m ν₂ e he).1
    rw [hswap, integral_inner hΦ, hmean, real_inner_smul_right]
    simp only [E, E', HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecDot_comm e' e]
  have hf₁ : (∫ ω, ⟪Ψ ω, E⟫_ℝ ∂P.toMeasure) = s₁ * vecDot e e' := by
    have hswap : (fun ω => ⟪Ψ ω, E⟫_ℝ) = fun ω => ⟪E, Ψ ω⟫_ℝ :=
      funext fun ω => real_inner_comm _ _
    have hmean : (∫ ω, Ψ ω ∂P.toMeasure) = s₁ • E' :=
      (cutoff_stationary_flux_energy hP m ν₁ e' he').2.1
    rw [hswap, integral_inner hΨ, hmean, real_inner_smul_right]
    simp only [E, E', HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  have hh : ⟪stationaryFullGradient P e F, stationaryFullGradient P e' H⟫_ℝ =
      ∫ ω, ⟪G ω, K ω⟫_ℝ ∂P.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e' H]
      with ω hF hH
    exact congrArg₂ (inner ℝ) hF hH
  have hz := dirichlet_mixed_flux_cancellation hP hκ ν₁ ν₂ e e'
  change (∫ ω, (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ - ⟪Φ ω, E'⟫_ℝ + ⟪Ψ ω, E⟫_ℝ ∂P.toMeasure) = 0 at hz
  let a (ω : ShellSequence d) := (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ
  let b (ω : ShellSequence d) := ⟪Φ ω, E'⟫_ℝ
  let c (ω : ShellSequence d) := ⟪Ψ ω, E⟫_ℝ
  have ha : Integrable a P.toMeasure := hI.const_mul _
  have hb : Integrable b P.toMeasure := hΦ.inner_const E'
  have hc : Integrable c P.toMeasure := hΨ.inner_const E
  change (∫ ω, ((a - b) + c) ω ∂P.toMeasure) = 0 at hz
  rw [integral_add' (ha.sub hb) hc, integral_sub' ha hb] at hz
  change (∫ ω, (ν₂.1 - ν₁.1) * ⟪G ω, K ω⟫_ℝ ∂P.toMeasure) -
    (∫ ω, ⟪Φ ω, E'⟫_ℝ ∂P.toMeasure) + (∫ ω, ⟪Ψ ω, E⟫_ℝ ∂P.toMeasure) = 0 at hz
  rw [integral_const_mul, hf₂, hf₁, ← hh] at hz
  change (s₂ - s₁) * vecDot e e' = _
  rw [sub_mul]
  linarith only [hz]

/-- At one viscosity the stationary pairing between two unit slopes is
their dot product times the effective viscosity derivative. -/
theorem dirichlet_stationary_mixed_mean (hP : ShellLaw d γ cstar P)
    (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (e e' : Vec d) (he : vecNormSq e = 1) (he' : vecNormSq e' = 1) :
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e'
    let He := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    (∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e' + H ω⟫_ℝ ∂P.toMeasure) =
      vecDot e e' * ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + He ω⟫_ℝ ∂P.toMeasure := by
  intro hκ F H He
  let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
  let D (v : Set.Ioi (0 : ℝ)) := ⟪stationaryFullGradient P e (stationaryCorrection hP hκ v e),
    stationaryFullGradient P e' H⟫_ℝ
  let D₀ (v : ℝ) := if hv : 0 < v then D ⟨v, hv⟩ else 0
  have hc : Continuous D := (stationaryFullGradient_viscosity_continuous hP hκ e).inner continuous_const
  have hcont : ContinuousOn D₀ (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Ioi (0 : ℝ)).domRestrict D₀ = D := funext fun v => dite_eq_left v.2
    rwa [heq]
  have hv : D₀ ν = D ν := dite_eq_left ν.2
  have hder : HasDerivAt (fun v => S v * vecDot e e') (D ν) ν := by
    apply hasDerivAt_iff_tendsto_slope.2
    have ht := (hcont ν ν.2).continuousAt (isOpen_Ioi.mem_nhds ν.2)
    rw [ContinuousAt, hv] at ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ν.2), self_mem_nhdsWithin]
      with v hv hne
    have hne' : v - (ν : ℝ) ≠ 0 := sub_ne_zero.mpr (fun hh => hne (Set.mem_singleton_iff.mpr hh))
    dsimp only [D₀]
    rw [dite_eq_left hv, slope_def_field, ← sub_mul]
    dsimp only [S]
    rw [dite_eq_left hv, dite_eq_left (show 0 < (ν : ℝ) from ν.2)]
    let v' : Set.Ioi (0 : ℝ) := ⟨v, hv⟩
    change D v' = ((effectiveDiffusivity P hP m v' : ℝ) - effectiveDiffusivity P hP m ν) *
      vecDot e e' / (v' - (ν : ℝ))
    rw [dirichlet_mixed_viscosity_difference hP m ν v' e e' he he',
      mul_div_cancel_left₀ _ hne']
  have href := (effectiveDiffusivity_hasDerivAt_energy hP m ν e he).1.mul_const (vecDot e e')
  have hD := hder.unique href
  have hD' : D ν = ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e' + H ω⟫_ℝ ∂P.toMeasure := by
    dsimp only [D]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e' H]
      with ω hF hH
    exact congrArg₂ (inner ℝ) hF hH
  rw [← hD', hD, mul_comm]

end SpontaneousStochasticity.Dirmean
