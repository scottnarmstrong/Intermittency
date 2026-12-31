module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.CubeMoments
import MatrixChaos.Spectra.Tilt.Identification
import MatrixChaos.Spectra.Tilt.Increments
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Version.SmoothCont

/-! The cube moments of Lemma 12.5(iii) (`12-spectra.tex:77, 88`), with a constant uniform in the
tilt and in the frame field. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

/-- On a compact set of tilts the gap `d - s I_θ` is bounded below. -/
private theorem exists_tilt_gap {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {s : ℝ}
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd v hv (tiltPoint d hd v θ hθ) < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      δ ≤ d - s * qrRate d hd v hv (tiltPoint d hd v θ hθ) := by
  let f (θ : Fin d → ℝ) : ℝ := d - s * (spectraK d hd v * (θ ⬝ᵥ θ) / 2)
  have hf (θ) (hθ : θ ∈ sumZero d) :
      f θ = d - s * qrRate d hd v hv (tiltPoint d hd v θ hθ) := by rw [tiltRate_eq hv hd θ hθ]
  have hc : Continuous f := by fun_prop
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun θ h => h.elim⟩
  obtain ⟨θ₀, hθ₀, hmin⟩ := hΘ.exists_isMinOn hne hc.continuousOn
  obtain ⟨h0, hlt⟩ := hΘD θ₀ hθ₀
  exact ⟨f θ₀, by rw [hf θ₀ h0]; linarith, fun θ hθ h => by rw [← hf θ h]; exact hmin hθ⟩

/-- Lemma 12.5(iii), cube moments, using the QR Brownian law. -/
theorem tilt_measures_cube_moment_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
    ∃ C : ℝ, 0 < C ∧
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
        have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        let Iθ := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
        ∀ (σ : Ω → Measure V), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ (a : V) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
            let M := fun ω => σ ω (closedCube a r hr) ^ s
            AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤
              ENNReal.ofReal (C * (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * Iθ)) := by
  intro v hv0 hΘD
  obtain ⟨C, hC, hinc⟩ :=
    tilt_measures_increments_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  obtain ⟨δ, hδ, hgap⟩ := exists_tilt_gap hd hv0 hΘ hΘD
  refine ⟨cubeMomentConst d s δ C, cubeMomentConst_pos hs1 hδ hC.le, ?_⟩
  intro φ hk Ω _ P _ X hX hQR θ hθmem Ξ hθ V Iθ σ hσ a r hr hr1
  obtain ⟨_, hΞm, hΞ, _, _, _, hσm, hσf, hlim⟩ := id hσ
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hk hX β
  let Q := closedCube a r hr
  have hQ : MeasurableSet Q := measurableSet_tiltCube a hr
  have hQb : Bornology.IsBounded Q := isBounded_tiltCube a hr
  let f : V → ℝ := Q.indicator 1
  have hfm : Measurable f := measurable_one.indicator hQ
  have hf1 (x : V) : |f x| ≤ Q.indicator 1 x := by by_cases hx : x ∈ Q <;> simp [f, hx]
  obtain ⟨hU, _, ht, _⟩ := tilt_measures_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2
    hΘ hΘD φ hk P X hX hQR θ hθmem Ξ hΞm hΞ σ hσ f hfm
    ⟨1, fun x => (hf1 x).trans (by by_cases hx : x ∈ Q <;> simp [hx])⟩
    (hQb.subset support_indicator_subset) E' hE'
  refine ⟨((Measure.measurable_coe hQ).comp_aemeasurable hσm).pow_const s, ?_⟩
  exact lintegral_tiltLimit_cube_rpow_le (hd := hd) (hv0 := hv0) (hθ := hθ) (hΞm := hΞm) (hΞ := hΞ)
    hE' (fun x => (hQR hd hS hΩ hk hX hβ hv hE' x (hΞ x)).1) hσf hs1 hC.le hδ a hr hr1
    (hgap θ hθmem hθ) (fun j => (hU j).aestronglyMeasurable) ht (hlim E' hE').1
    fun j => (hinc φ hk P X hX hQR θ hθmem Ξ hΞm hΞ E' hE' Q hQ hQb f hfm hf1 j).2.2

end MatrixChaos.Spectra
