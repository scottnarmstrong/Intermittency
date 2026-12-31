module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Tilt.Identification
import MatrixChaos.Spectra.Tilt.LebesgueMean
import MatrixChaos.Spectra.Tilt.MeanMeasure
import MatrixChaos.Spectra.Tilt.VersionTransfer
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The Lebesgue mean and locality clauses of the tilted-measure lemma (`12-spectra.tex:76`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

universe uLaw

/-- The tilted measure has Lebesgue mean on every Borel set. -/
theorem tilt_measures_mean_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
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
        ∀ (_hΞm : Measurable Ξ) (_hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have _hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        ∀ (σ : Ω → Measure V), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ A : Set V, MeasurableSet A →
            AEMeasurable (fun ω => σ ω A) P ∧ ∫⁻ ω, σ ω A ∂P = volume A := by
  intro v hv0 hΘD φ hk Ω _ P _ X hX hQR θ hθmem Ξ hΞm hΞ hθ V σ hσ
  have hdata := hσ
  obtain ⟨_, _, _, _, _, ⟨E', hE'⟩, hσm, hσf, _⟩ := hdata
  have hp : 1 ≤ ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs1.le
  have hmean : P.bind σ = volume := by
    apply bind_eq_of_tilt_test_means hσm
    intro g hg
    have hg₁ (x : V) : |g x| ≤ ‖g.toBoundedContinuousFunction‖ := by
      simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
        using g.toBoundedContinuousFunction.norm_coe_le_norm x
    have hg₂ : Bornology.IsBounded (Function.support (g : V → ℝ)) :=
      g.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
    obtain ⟨hU, hL, _, ht⟩ := tilt_measures_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2
      hΘ hΘD φ hk P X hX hQR θ hθmem Ξ hΞm hΞ σ hσ g g.continuous.measurable
      ⟨_, hg₁⟩ hg₂ E' hE'
    have h₁ := tendsto_integral_of_L1' _
      (Eventually.of_forall fun j => (hU j).integrable hp)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp))
    have h₂ := (tendsto_const_nhds (f := (atTop : Filter ℕ))).congr fun (j : ℕ) =>
      (integral_spatial_tiltWeight_eq (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ)
        hE' (fun x => (hQR hd hS hΩ hk hX hβ hv hE' x (hΞ x)).1)
        (j : ℝ≥0) g.continuous.measurable hg₁ hg₂).2.symm
    have he := tendsto_nhds_unique h₁ h₂
    have hgi (ω : Ω) : Integrable g (σ ω) := by
      let := hσf ω
      exact g.integrable
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hgi _) (.of_forall hg)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hL.integrable hp)
      (.of_forall fun _ => integral_nonneg hg), he]
    exact ofReal_integral_eq_lintegral_ofReal g.integrable (.of_forall hg)
  intro A hA
  exact ⟨(Measure.measurable_coe hA).comp_aemeasurable hσm,
    (Measure.bind_apply hA hσm).symm.trans (congrArg (fun μ : Measure V => μ A) hmean)⟩

/-- The restriction of a tilt limit to a Borel set depends only on the frame there. -/
theorem tilt_measures_locality_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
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
        ∀ (_hΞm : Measurable Ξ) (_hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have _hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        ∀ (σ : Ω → Measure V), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ Ξ' : V → Matrix (Fin d) (Fin d) ℝ, Measurable Ξ' →
            (∀ x, Ξ' x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
            ∀ A : Set V, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
              ∀ σ' : Ω → Measure V, IsTiltLimit hX β hd hv0 θ Ξ' σ' →
                ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A := by
  intro v hv0 hΘD φ hk Ω _ P _ X hX hQR θ hθmem Ξ hΞm hΞ hθ V σ hσ
    Ξ' hΞ'm hΞ' A hA hframe σ' hσ'
  have hdata := hσ
  obtain ⟨_, _, _, _, _, ⟨E', hE'⟩, _, hfin, _⟩ := hdata
  have hdata := hσ'
  obtain ⟨_, _, _, _, _, _, _, hfin', _⟩ := hdata
  obtain ⟨g, hg⟩ := exists_measure_separating_tests (0 : V)
  have he (n : ℕ ⊕ ℕ × ℕ) : ∀ᵐ ω ∂P, (∫ x, g n x ∂(σ ω).restrict A) =
      ∫ x, g n x ∂(σ' ω).restrict A := by
    let f : V → ℝ := A.indicator (g n)
    have hfm : Measurable f := (g n).continuous.measurable.indicator hA
    have hfb (x : V) : |f x| ≤ ‖(g n).toBoundedContinuousFunction‖ := by
      by_cases hx : x ∈ A
      · simpa only [f, indicator_of_mem hx, Real.norm_eq_abs,
          CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
          using (g n).toBoundedContinuousFunction.norm_coe_le_norm x
      · simp only [f, indicator_of_notMem hx, abs_zero, norm_nonneg]
    have hfs : Bornology.IsBounded (Function.support f) :=
      (g n).hasCompactSupport.isCompact.isBounded.subset
        (fun x hx => subset_tsupport _ (by
          by_contra hn
          exact hx (indicator_apply_eq_zero.mpr fun _ => Function.notMem_support.1 hn)))
    have ht := (tilt_measures_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2
      hΘ hΘD φ hk P X hX hQR θ hθmem Ξ hΞm hΞ σ hσ f hfm ⟨_, hfb⟩ hfs E' hE').2.2.1
    have ht' := (tilt_measures_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2
      hΘ hΘD φ hk P X hX hQR θ hθmem Ξ' hΞ'm hΞ' σ' hσ' f hfm ⟨_, hfb⟩ hfs E' hE').2.2.1
    filter_upwards [ht, ht'] with ω hω hω'
    have heq (j : ℕ) : (∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) =
        ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ' hΞ'm hΞ' j ω x
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ' j ω x) := by
      congr 1
      funext x
      by_cases hx : x ∈ A
      · simp only [tiltWeight]
        unfold qrLog
        rw [hframe x hx]
      · simp only [f, indicator_of_notMem hx, zero_mul]
    rw [← integral_indicator hA, ← integral_indicator hA]
    exact tendsto_nhds_unique hω (hω'.congr (fun j => (heq j).symm))
  filter_upwards [ae_all_iff.2 he] with ω hω
  let := hfin ω
  let := hfin' ω
  exact hg _ _ inferInstance inferInstance hω

end MatrixChaos.Spectra
