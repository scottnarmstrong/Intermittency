module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.TestLimits
import MatrixChaos.Spectra.Tilt.LebesgueMean
import MatrixChaos.Spectra.Tilt.MeanMeasure
import MatrixChaos.Spectra.Tilt.BorelLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Identification of the Borel test limits with the tilted measure (`12-spectra.tex:76, 86`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

universe uLaw

private theorem tilt_test_integral_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hU : ∀ j, MemLp (U j) p P) (hL : MemLp L p P)
    (ht : Tendsto (fun j => eLpNorm (U j - L) p P) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, U j ω ∂P) atTop (𝓝 (∫ ω, L ω ∂P)) := by
  let : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have ht' : Tendsto (fun j => eLpNorm (U j - L) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hU' (j : ℕ) := memLp_one_iff_integrable.2 ((hU j).integrable hp)
  have hL' := memLp_one_iff_integrable.2 (hL.integrable hp)
  have htLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU' L hL').2 ht'
  have H := continuous_integral.continuousAt.tendsto.comp htLp
  have he : (∫ ω, hL'.toLp L ω ∂P) = ∫ ω, L ω ∂P := integral_congr_ae hL'.coeFn_toLp
  rw [he] at H
  exact H.congr fun j => integral_congr_ae (hU' j).coeFn_toLp

/-- Almost-sure and (L^s) convergence to the tilted measure for each bounded Borel test
with bounded support. -/
theorem tilt_measures_tests_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (_ : ∀ (hd : 2 ≤ d) (_hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
            {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (_hβ : β ≠ 0)
            (_hv : energyExponent d σS2 β < 2 * d)
            {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
            (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
            {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
            let v := energyExponent d σS2 β
            let S : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
            let G := fun t ω => detOneFlow σS2 σΩ2 β E' t ω x * Ξ
            have hG : ∀ t ω, (G t ω).det ≠ 0 := fun t ω =>
              detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
            let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => qrLog (G t ω) (hG t ω)
            IsDriftedBrownian L (qrDrift d hd v) S P ∧
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω ∈ sumZero d) ∧
            (∀ n : ℕ,
              (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
                let B := bandFlow σS2 σΩ2 β E' n (n + t) ω x (le_add_of_nonneg_right t.2)
                  (detOneFlow_det_ne_zero hE' n ω x)
                let O := qrFrame (G n ω) (hG n ω)
                have hBO : (B * O).det ≠ 0 := by
                  have hB : B.det ≠ 0 := by
                    dsimp [B, bandFlow]
                    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
                    exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
                      (inv_ne_zero (detOneFlow_det_ne_zero hE' n ω x))
                  rw [Matrix.det_mul]
                  exact mul_ne_zero hB ((Matrix.UnitaryGroup.det_isUnit
                    ⟨O, qrFrame_mem_orthogonalGroup (G n ω) (hG n ω)⟩).ne_zero)
                L (n + t) ω - L n ω = qrLog (B * O) hBO) ∧
              Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => L (n + t) ω - L n ω) inferInstance)
                (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) P ∧
              IsDriftedBrownian (fun t ω => L (n + t) ω - L n ω) (qrDrift d hd v) S P) ∧
            ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
              (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)⁻¹)⁻¹ ≤ Real.exp (L t ω i) ∧
              Real.exp (L t ω i) ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x) ∧
              |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x))),
      ∀ (θ : Fin d → ℝ) (hθmem : θ ∈ Θ)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        ∀ (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        let weights := fun E' (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) ω x =>
          tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
        ∀ (σ : Ω → Measure V), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ f : V → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
            Bornology.IsBounded (Function.support f) →
            ∀ E' (hE' : IsSmoothContVersion hX β E'),
              let w := weights E' hE'
              let U := fun (j : ℕ) ω => ∫ x, f x * w j ω x
              let L := fun ω => ∫ x, f x ∂σ ω
              (∀ j : ℕ, MemLp (U j) (ENNReal.ofReal s) P) ∧
              MemLp L (ENNReal.ofReal s) P ∧
              (∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) ∧
              Tendsto (fun j => eLpNorm (fun ω => U j ω - L ω) (ENNReal.ofReal s) P)
                atTop (𝓝 0) := by
  intro v hv0 hΘD φ hk Ω _ P _ X hX hQR θ hθmem Ξ hΞm hΞ hθ V weights σ hσ f hfm hfb hfs E' hE' w U L
  have hconv := tilt_test_tendsto_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
    φ hk P X hX hQR θ hθmem Ξ hΞm hΞ E' hE'
  have hLg (x : V) := (hQR hd hS hΩ hk hX hβ hv hE' x (hΞ x)).1
  obtain ⟨_, _, _, _, _, _, hσm, hσf, hσlim⟩ := hσ
  have hVague : ∀ᵐ ω ∂P, ∀ g : C_c(V, ℝ),
      Tendsto (fun j : ℕ => ∫ x, g x * w j ω x) atTop (𝓝 (∫ x, g x ∂σ ω)) :=
    (hσlim E' hE').2.mono fun ω hω g => hω g g.continuous g.hasCompactSupport
  have hW (j : ℕ) : Measurable (Function.uncurry (w j)) :=
    measurable_tiltWeight (hΞm := hΞm) (hΞ := hΞ) hE' j
  have hWi (j : ℕ) : ∀ᵐ ω ∂P, LocallyIntegrable (w j ω) volume := (hσlim E' hE').1 j
  have hp : 1 ≤ ENNReal.ofReal s := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs1.le
  have hb (g : C_c(V, ℝ)) (x : V) : |g x| ≤ ‖g.toBoundedContinuousFunction‖ := by
    simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
      using g.toBoundedContinuousFunction.norm_coe_le_norm x
  have hgs (g : C_c(V, ℝ)) : Bornology.IsBounded (Function.support (g : V → ℝ)) :=
    g.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
  have hExpect (j : ℕ) (g : V → ℝ) (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x)
      (hgb : ∃ c, ∀ x, g x ≤ c) (hgs : Bornology.IsBounded (Function.support g)) :
      (∫⁻ ω, ENNReal.ofReal (∫ x, g x * w j ω x) ∂P) = ∫⁻ x, ENNReal.ofReal (g x) := by
    obtain ⟨c, hc⟩ := hgb
    have hc' (x : V) : |g x| ≤ c := by rw [abs_of_nonneg (hgn x)]; exact hc x
    obtain ⟨hi, hI⟩ := integral_spatial_tiltWeight_eq (hθ := hθ) (hv0 := hv0) (hΞm := hΞm)
      (hΞ := hΞ) hE' hLg j hg hc' hgs
    let A := Function.support g
    have hgi : Integrable g volume := by
      have ha := volume.integrableOn_of_bounded (hgs.measure_lt_top (μ := volume)).ne
        hg.aestronglyMeasurable (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc' x)
      have hind : A.indicator g = g := Set.indicator_eq_self.mpr Subset.rfl
      rw [← hind]
      exact ha.integrable_indicator (measurableSet_support hg)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
      integral_nonneg fun x => mul_nonneg (hgn x) (Real.exp_nonneg _)), hI,
      ofReal_integral_eq_lintegral_ofReal hgi (.of_forall hgn)]
  have hmean : P.bind σ = volume := by
    apply bind_eq_of_tilt_test_means hσm
    intro g hg
    obtain ⟨hU, l, hl, hlae, hlt⟩ :=
      hconv g g.continuous.measurable ⟨_, hb g⟩ (hgs g)
    have hae : l =ᵐ[P] fun ω => ∫ x, g x ∂σ ω := by
      filter_upwards [hlae, hVague] with ω hl' hv'
      exact tendsto_nhds_unique hl' (hv' g)
    have hInt : (∫ ω, l ω ∂P) = ∫ x, g x := by
      refine tendsto_nhds_unique (tilt_test_integral_tendsto hp hU hl hlt) ?_
      refine tendsto_const_nhds.congr fun j => ?_
      exact (integral_spatial_tiltWeight_eq (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ)
        hE' hLg j g.continuous.measurable (hb g) (hgs g)).2.symm
    have hgg (ω : Ω) : Integrable g (σ ω) := by
      let := hσf ω
      exact g.integrable
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hgg _) (.of_forall hg)]
    rw [lintegral_congr_ae (hae.mono fun _ h => congrArg ENNReal.ofReal h.symm)]
    have hn : 0 ≤ᵐ[P] l := hae.mono fun ω hω => hω.symm ▸ integral_nonneg hg
    rw [← ofReal_integral_eq_lintegral_ofReal (hl.integrable hp) hn, hInt,
      ofReal_integral_eq_lintegral_ofReal g.integrable (.of_forall hg)]
  obtain ⟨b, hb'⟩ := hfb
  obtain ⟨hU, l, hl, hlae, hlt⟩ := hconv f hfm ⟨b, hb'⟩ hfs
  have he : l =ᵐ[P] L := ae_eq_tilt_borel_limit hσm hσf hmean hW
    (fun _ _ _ => Real.exp_nonneg _) hWi hExpect hVague hfm hb' hfs
      hl.aestronglyMeasurable.aemeasurable hlae
  refine ⟨hU, hl.ae_eq he, (hlae.and he).mono (fun ω ⟨htω, heω⟩ => heω ▸ htω), ?_⟩
  exact hlt.congr fun j => eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub he)

end MatrixChaos.Spectra
