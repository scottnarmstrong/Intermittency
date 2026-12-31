module

public import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The uniform pairing envelope obtained by integrating the viscosity derivative -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Filter
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Topology

/-- The nonnegative integrand in the uniform pairing estimate at unit discount.
The extension at nonpositive viscosity is used only for integration. -/
@[expose] noncomputable def operatorPairingDensity {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (j : ShellSequence d) (f g : ScalarL2 (openCube z r)) (t : ℝ) : ℝ :=
  if ht : 0 < t then
    |inner ℝ
      (gradient (killedResolventOnSamples hg (ShellField.negateSequence j) z r ht zero_le_one g))
      (gradient (killedResolventOnSamples hg j z r ht zero_le_one f))|
  else 0

theorem operatorPairingDensity_nonneg {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (j : ShellSequence d) (f g : ScalarL2 (openCube z r)) (t : ℝ) :
    0 ≤ operatorPairingDensity hg z r j f g t := by
  unfold operatorPairingDensity
  split
  · exact abs_nonneg _
  · exact le_rfl

/-- The integrand is jointly measurable in the sample and viscosity. -/
theorem operatorPairingDensity_measurable {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (f g : ScalarL2 (openCube z r)) :
    Measurable (fun p : ShellSequence d × ℝ => operatorPairingDensity hg z r p.1 f g p.2) := by
  classical
  let T := ShellSequence d × ℝ
  let U : Set T := Prod.snd ⁻¹' Ioi (0 : ℝ)
  have hU : MeasurableSet U := measurable_snd measurableSet_Ioi
  let t (p : U) : Ioi (0 : ℝ) := ⟨p.1.2, p.2⟩
  have ht : Measurable t := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hj : Measurable (fun p : U => p.1.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hf := (killedResolventOnSamples_measurable hg z r zero_le_one).comp
    (hj.prodMk (ht.prodMk (measurable_const (a := f))))
  have hG := (killedResolventOnSamples_measurable hg z r zero_le_one).comp
    ((ShellField.measurable_negateSequence.comp hj).prodMk (ht.prodMk (measurable_const (a := g))))
  unfold operatorPairingDensity
  exact Measurable.dite
    ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((gradient.continuous.measurable.comp hG).prodMk
        (gradient.continuous.measurable.comp hf))).abs measurable_const hU

private theorem operatorPairingDensity_on_regular {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (j : OmegaReg d gamma) (f g : ScalarL2 (openCube z r)) {t : ℝ} (ht : 0 < t) :
    operatorPairingDensity hg z r j.1 f g t =
      |inner ℝ (gradient (killedResolvent hg (killedNegateSample j) z r ht zero_le_one g))
        (gradient (killedResolvent hg j z r ht zero_le_one f))| := by
  classical
  have hj : ShellField.negateSequence j.1 ∈ OmegaReg d gamma := (killedNegateSample j).2
  simp only [operatorPairingDensity, dite_eq_left ht, killedResolventOnSamples,
    dite_eq_left j.2, dite_eq_left hj]
  rfl

/-- The bound at lines 575–578 as a nonnegative integral over the viscosity interval. -/
theorem operatorPairing_le_integral {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) :
    let r := (3 : ℝ) ^ (M : ℕ)
    let z : Vec d := 0
    ∀ (f g : ScalarL2 (openCube z r)) (mu nu : Ioi (0 : ℝ)), (mu : ℝ) ≤ nu →
      ENNReal.ofReal |inner ℝ g
        (toL2 (killedResolvent hg j z r nu.property zero_le_one f) -
          toL2 (killedResolvent hg j z r mu.property zero_le_one f))| ≤
        ∫⁻ t in Ioc (mu : ℝ) nu, ENNReal.ofReal (operatorPairingDensity hg z r j.1 f g t) := by
  intro r z f g mu nu hle
  let F (t : ℝ) := if ht : 0 < t then
    inner ℝ g (toL2 (killedResolvent hg j z r ht zero_le_one f)) else 0
  let D (t : ℝ) := if ht : 0 < t then
    -inner ℝ (gradient (killedResolvent hg (killedNegateSample j) z r ht zero_le_one g))
      (gradient (killedResolvent hg j z r ht zero_le_one f))
    else 0
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt F (D t) t := by
    simpa only [D, dite_eq_left ht] using
      ((Diffres.killedResolvent_viscosity hg j z r one_pos f g).2 t ht).1
  obtain ⟨hgrad, hgradAdj⟩ :=
    Diffres.killedResolvent_gradient_continuous hg j (M : ℕ) one_pos f g
  have hcont : ContinuousOn D (Ioi (0 : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := (hgradAdj.inner (𝕜 := ℝ) hgrad).neg
    convert hc using 1
    funext t
    exact dite_eq_left t.property
  have hsubset : Icc (mu : ℝ) nu ⊆ Ioi (0 : ℝ) :=
    fun _ ht => mu.property.trans_le ht.1
  have hint : IntervalIntegrable D volume mu nu := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact (hcont.mono hsubset).integrableOn_compact isCompact_Icc
  have hFTC : ∫ t in (mu : ℝ)..(nu : ℝ), D t = F nu - F mu :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      hderiv t (hsubset (by rwa [uIcc_of_le hle] at ht))) hint
  have hmono : ENNReal.ofReal |F nu - F mu| ≤
      ENNReal.ofReal (∫ t in (mu : ℝ)..(nu : ℝ), ‖D t‖) := by
    rw [← hFTC, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hle)
  have hEq : ENNReal.ofReal (∫ t in (mu : ℝ)..(nu : ℝ), ‖D t‖) =
      ∫⁻ t in Ioc (mu : ℝ) nu, ENNReal.ofReal (operatorPairingDensity hg z r j.1 f g t) := by
    rw [intervalIntegral.integral_of_le hle,
      ofReal_integral_eq_lintegral_ofReal hint.norm.1
        (Eventually.of_forall fun _ => norm_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hpos := mu.property.trans ht.1
    rw [operatorPairingDensity_on_regular hg z r j f g hpos]
    dsimp only [D]
    rw [dite_eq_left hpos,
      norm_neg, Real.norm_eq_abs]
  rw [inner_sub_right]
  have hmu : 0 < (mu : ℝ) := mu.property
  have hnu : 0 < (nu : ℝ) := nu.property
  simpa only [F, dite_eq_left hmu, dite_eq_left hnu] using hmono.trans_eq hEq

/-- The positive-viscosity filter approaching zero is nontrivial. -/
theorem operator_viscosity_filter_neBot :
    (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter (Ioi (0 : ℝ))).NeBot :=
  (nhdsGT_neBot (0 : ℝ)).comap_of_range_mem (by
    simpa only [Subtype.range_coe] using
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))

/-- The entire viscosity range up to `a` has the same pathwise envelope.
The strong operator limit identifies the endpoint pairing. -/
theorem operatorPairing_le_envelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) :
    let r := (3 : ℝ) ^ (M : ℕ)
    let z : Vec d := 0
    let Q := openCube z r
    ∀ (R : ScalarL2 Q →L[ℝ] ScalarL2 Q),
      Interfaces.Closed.isStrongKilledResolventLimit hg j z r ⟨1, zero_lt_one⟩ R →
      ∀ (f g : ScalarL2 Q) (nu : Ioi (0 : ℝ)) (a : ℝ), (nu : ℝ) ≤ a →
        ENNReal.ofReal |inner ℝ g
          (toL2 (killedResolvent hg j z r nu.property zero_le_one f) - R f)| ≤
          ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (operatorPairingDensity hg z r j.1 f g t) := by
  intro r z Q R hR f g nu a ha
  let L : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] (0 : ℝ))
  have : L.NeBot := operator_viscosity_filter_neBot
  have hconv : Tendsto (fun mu : Ioi (0 : ℝ) =>
      toL2 (killedResolvent hg j z r mu.property zero_le_one f)) L (𝓝 (R f)) := hR f
  have hdiff := (tendsto_const_nhds (x := toL2
    (killedResolvent hg j z r nu.property zero_le_one f))).sub hconv
  have hpair := tendsto_const_nhds.inner (𝕜 := ℝ) hdiff (x := g)
  apply le_of_tendsto (ENNReal.tendsto_ofReal hpair.abs)
  have he : ∀ᶠ mu in 𝓝[>] (0 : ℝ), mu < (nu : ℝ) :=
    (eventually_lt_nhds nu.property).filter_mono nhdsWithin_le_nhds
  filter_upwards [he.comap (f := (Subtype.val : Ioi (0 : ℝ) → ℝ))] with mu hmu
  exact (operatorPairing_le_integral hg j M f g mu nu hmu.le).trans
    (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc mu.property.le ha) le_rfl) le_rfl)

end SpontaneousStochasticity.Smoothrate
