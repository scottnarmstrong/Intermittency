module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Spectra.Tilt.CubeClause
import MatrixChaos.Spectra.Tilt.LocalDim
import MatrixChaos.Spectra.Tilt.Weight

/-! The local dimension of the tilt measures, Lemma 12.5(iii) (`12-spectra.tex:77, 88`): the cube
moments of the orders close to one. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

/-- Lemma 12.5(iii), local dimension, using the QR Brownian law. -/
theorem tilt_measures_localDim_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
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
      ∀ (θ : Fin d → ℝ) (hθ : θ ∈ sumZero d)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        let V := EuclideanSpace ℝ (Fin d)
        let Iθ := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
        ∀ (σ : Ω → Measure V), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω,
            (((d : ℝ) - Iθ : ℝ) : EReal) ≤ lowerLocalDim (σ ω) x := by
  intro v hv0 φ hk Ω _ P _ X hX hQR θ hθ Ξ V I σ hσ
  have hId : I < d := hσ.choose_spec.choose_spec.choose_spec.2.1
  have hI : 0 ≤ I := tiltRate_nonneg hv0 hd θ hθ
  let η (k : ℕ) : ℝ := (d - I) * (1 - 1 / (k + 2))
  have hfrac (k : ℕ) : 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  have hη (k : ℕ) : 0 < η k := mul_pos (by linarith) (by linarith [(hfrac k).2])
  have hηd (k : ℕ) : η k < d - I := mul_lt_of_lt_one_right (by linarith) (by linarith [(hfrac k).1])
  have hall (k : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, (η k : EReal) ≤ lowerLocalDim (σ ω) x := by
    -- The order `1 + q` leaves room for the exponent `η k`.
    let q : ℝ := min 1 ((d - I - η k) / (2 * (I + 1)))
    have hq : 0 < q := lt_min one_pos (div_pos (by linarith [hηd k]) (by linarith))
    have hqI : q * I < d - I - η k := by
      have h : q * (2 * (I + 1)) ≤ d - I - η k :=
        (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
      nlinarith
    let c : ℝ := q * (d - (1 + q) * I - η k)
    have hc : 0 < c := mul_pos hq (by linarith)
    obtain ⟨C, hC, h⟩ := tilt_measures_cube_moment_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv
      (s := 1 + q) (by linarith) (by linarith [min_le_left (1 : ℝ) ((d - I - η k) / (2 * (I + 1)))])
      (Θ := {θ}) isCompact_singleton (by
        rintro _ rfl
        exact ⟨hθ, by change (1 + q) * I < d; linarith [hη k]⟩)
    refine ae_le_lowerLocalDim_of_cube_moments (by omega) hq hc hC.le fun a r hr hr1 => ?_
    have h' := h φ hk P X hX hQR θ (mem_singleton θ) Ξ σ hσ a r hr hr1
    refine ⟨h'.1, h'.2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
    rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    change (d : ℝ) * (1 + q) + -((1 + q) ^ 2 - (1 + q)) * I = _
    dsimp only [c]
    ring
  filter_upwards [ae_all_iff.2 hall] with ω hω
  filter_upwards [ae_all_iff.2 hω] with x hx
  have hlim : Tendsto (fun k => ((η k : ℝ) : EReal)) atTop (𝓝 ((d - I : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, mul_one] using (h0.const_sub 1).const_mul (d - I)
  exact le_of_tendsto' hlim hx

end MatrixChaos.Spectra
