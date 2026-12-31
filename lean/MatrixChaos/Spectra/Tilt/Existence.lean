module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.TestLimits
import MatrixChaos.Spectra.Tilt.SpatialMoments
import MatrixChaos.Spectra.Tilt.VagueLimit
import MatrixChaos.Spectra.Tilt.VersionTransfer
import Mathlib.MeasureTheory.Integral.Prod

/-! Existence of the tilt measure in Lemma 12.5(ii) (`12-spectra.tex:76, 86`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace MatrixChaos.Spectra

universe uLaw

/-- The vague limit exists, using the smooth-version and QR Brownian theorems. -/
theorem tilt_measures_exists_of_smoothVersion_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (_hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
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
      ∀ (_ : ∀ (_hd : 2 ≤ d) (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
        (_hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ),
        ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
          IsSmoothContVersion hX β E'),
      ∀ (θ : Fin d → ℝ) (_hθmem : θ ∈ Θ)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        ∀ (_hΞm : Measurable Ξ) (_hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        ∃ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ := by
  classical
  intro v hv0 hΘD φ hk Ω _ P _ X hX hQR hsmooth θ hθmem Ξ hΞm hΞ
  have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
  let V := EuclideanSpace ℝ (Fin d)
  let weight := fun E' (hE' : IsSmoothContVersion hX β E') (j : ℕ) ω x =>
    tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ j ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)
  obtain ⟨E, hE⟩ := hsmooth hd hS.le hΩ (fun h => hS.ne' (congrArg Prod.fst h)) hk hX β
  have hL (x : V) := (hQR hd hS hΩ hk hX hβ hv hE x (hΞ x)).1
  have hwm (j : ℕ) : Measurable (Function.uncurry (weight E hE j)) :=
    measurable_tiltWeight (hΞm := hΞm) (hΞ := hΞ) hE j
  have hwi (j : ℕ) : ∀ᵐ ω ∂P, LocallyIntegrable (weight E hE j ω) volume := by
    let K (n : ℕ) := Metric.closedBall (0 : V) (n : ℝ)
    have hc (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
    have hi (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (weight E hE j ω) (K n) := by
      let : IsFiniteMeasure (volume.restrict (K n)) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using (hc n).measure_lt_top (μ := volume)⟩
      have H := memLp_weighted_tiltWeight (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ)
        hE hL j zero_lt_one (μ := volume.restrict (K n)) measurable_const
        (fun _ => show |(1 : ℝ)| ≤ 1 by simp)
      have Hi := (H.integrable (by simp)).prod_right_ae
      simpa only [one_mul, weight, IntegrableOn] using Hi
    filter_upwards [ae_all_iff.2 hi] with ω hω
    refine locallyIntegrable_iff.2 fun S hS => ?_
    obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : V)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (hω n).mono_set (hr.trans (Metric.closedBall_subset_closedBall hn))
  have ht (f : C_c(V, ℝ)) : ∀ᵐ ω ∂P, ∃ l : ℝ,
      Tendsto (fun j => ∫ x, f x * weight E hE j ω x) atTop (𝓝 l) := by
    have hb : ∃ c, ∀ x, |f x| ≤ c :=
      ⟨‖f.toBoundedContinuousFunction‖, fun x => by
        simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
          using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩
    obtain ⟨_, L, _, hLp, _⟩ :=
      tilt_test_tendsto_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk P X hX hQR
        θ hθmem Ξ hΞm hΞ E hE f f.continuous.measurable hb
        (f.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _))
    exact hLp.mono fun ω hω => ⟨L ω, hω⟩
  obtain ⟨σ, hσm, hσf, hσ⟩ := exists_randomMeasure_of_test_tendsto (0 : V)
    hwm (fun _ _ _ => Real.exp_nonneg _) hwi ht
  have hI : qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d := by
    have hsub := (hΘD θ hθmem).choose_spec
    by_contra! h
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hle := mul_le_mul_of_nonneg_right hs1.le (hd0.trans h)
    rw [one_mul] at hle
    exact (not_lt_of_ge (h.trans hle)) hsub
  exact ⟨σ, isTiltLimit_of_version hE hθ hΞm hΞ hv hI hσm.aemeasurable hσf hwi hσ⟩

end MatrixChaos.Spectra
