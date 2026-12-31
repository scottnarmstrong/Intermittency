module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Lengths.Law.Frames

/-! The tilt `w^{θ_e}_n` as the density `e^{-Bn} |Γ_n ξ|²` of a directional energy, its inverse
moments, and the choice of the direction `e_m` which maximizes it (`12-spectra.tex:109`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

theorem thetaE_mem_sumZero [NeZero d] : thetaE d ∈ sumZero d := by
  simpa using smul_thetaE_mem_sumZero (d := d) 1

/-- `I_{θ_e} = v / 2`. -/
theorem qrRate_thetaE [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    qrRate d hd v hv (tiltPoint d hd v (thetaE d) thetaE_mem_sumZero) = v / 2 := by
  simpa only [tiltPoint, one_smul, one_pow, mul_one] using tiltPoint_thetaE_rate hd hv 1

theorem exists_orthogonal_first_column [NeZero d] {ξ : Fin d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) :
    ∃ R ∈ orthogonalGroup (Fin d) ℝ, (fun i => R i 0) = ξ := by
  obtain ⟨R, hR, h⟩ := Lengths.exists_orthogonal_mulVec_frame (k := 1)
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) (e := fun _ => Pi.single 0 1) (v := fun _ => ξ)
    (by simp) (by simp [hξ])
  exact ⟨R, hR, (mulVec_single_one R 0).symm.trans (h 0)⟩

/-- The largest column controls the operator norm. -/
theorem matrixOpNorm_le_columns (A : Matrix (Fin d) (Fin d) ℝ) {M : ℝ}
    (hM : ∀ m, ‖WithLp.toLp 2 (A.col m)‖ ≤ M) (hM0 : 0 ≤ M) : matrixOpNorm A ≤ d * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h : Matrix.toEuclideanCLM (𝕜 := ℝ) A z = ∑ m, z m • WithLp.toLp 2 (A.col m) := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [mulVec, dotProduct, mul_comm]
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * ‖z‖) fun m _ => ?_).trans_eq ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (hM m) (PiLp.norm_apply_le z m) (norm_nonneg _) hM0
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- A measurable choice of an index with the largest value. -/
theorem exists_measurable_argmax [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {f : Fin d → Ω → ℝ}
    (hf : ∀ m, Measurable (f m)) : ∃ S : Ω → Fin d, Measurable S ∧ ∀ ω m, f m ω ≤ f (S ω) ω := by
  classical
  let B (ω : Ω) := Finset.univ.filter fun m => ∀ k, f k ω ≤ f m ω
  have hB (ω : Ω) : (B ω).Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (f · ω) ⟨(0 : Fin d), Finset.mem_univ 0⟩
    exact ⟨m, by simpa [B] using hm⟩
  refine ⟨fun ω => (B ω).min' (hB ω), measurable_to_countable' fun m => ?_, fun ω m => ?_⟩
  · have h : (fun ω => (B ω).min' (hB ω)) ⁻¹' {m} =
        {ω | ∀ k, f k ω ≤ f m ω} ∩ {ω | ∀ j, (∀ k, f k ω ≤ f j ω) → m ≤ j} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Finset.min'_eq_iff, B, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_inter_iff, mem_ofPred_eq]
    rw [h]
    have hmax (m : Fin d) : MeasurableSet {ω | ∀ k, f k ω ≤ f m ω} := by
      simp only [ofPred_forall]
      exact .iInter fun k => measurableSet_le (hf k) (hf m)
    refine (hmax m).inter ?_
    simp only [ofPred_forall]
    refine .iInter fun j => ?_
    by_cases hj : m ≤ j
    · simp [hj]
    · simpa [hj, compl_ofPred] using (hmax j).compl
  · have h := (B ω).min'_mem (hB ω)
    simp only [B, Finset.mem_filter] at h
    exact h.2 m

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit mΩ in
/-- `w^{θ_e}_t = e^{2 L_1 - Bt}` in terms of the first length. -/
theorem tiltWeight_thetaE_eq_exp [NeZero d] (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (hG : (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x).det ≠ 0)
    (hL : qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) hG ∈ sumZero d) :
    tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ t ω x hG =
      Real.exp (2 * qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) hG 0 -
        spectraB d (energyExponent d σS2 β) * t) := by
  have hB := tiltPoint_thetaE_level hd (energyExponent d σS2 β) 0
  simp only [qrLevel, tiltPoint, zero_smul, smul_zero, add_zero, mul_zero, sub_zero] at hB
  rw [tiltWeight, dotProduct_sub, dotProduct_smul, smul_eq_mul, thetaE_dotProduct_of_sumZero _ hL,
    thetaE_dotProduct_of_sumZero _ (qrDrift_mem_qrCone hd hv0).2, qrRate_thetaE hd hv0]
  congr 1
  linear_combination (t : ℝ) * hB

omit mΩ in
/-- `w^{θ_e}_t = e^{-Bt} |Γ_t ξ|²` for a frame with first column `ξ`. -/
theorem tiltWeight_thetaE_eq [NeZero d] (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (hG : (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x).det ≠ 0)
    (hL : qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) hG ∈ sumZero d) :
    tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ t ω x hG =
      Real.exp (-(spectraB d (energyExponent d σS2 β) * t)) *
        ‖WithLp.toLp 2 (detOneFlow σS2 σΩ2 β E' t ω x *ᵥ fun i => Ξ x i 0)‖ ^ 2 := by
  let G := detOneFlow σS2 σΩ2 β E' t ω x * Ξ x
  have hnorm : ‖WithLp.toLp 2 (G.col 0)‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 fun hz => hG (det_eq_zero_of_column_eq_zero 0 fun i => ?_)
    exact congrFun (congrArg (WithLp.ofLp (p := 2)) hz) i
  have hqr : qrLog G hG 0 = Real.log ‖WithLp.toLp 2 (G.col 0)‖ := by
    have hzero : Finset.Iio (0 : Fin d) = ∅ :=
      Finset.Iio_eq_empty.mpr fun i _ => Fin.zero_le i
    unfold qrLog
    rw [InnerProductSpace.gramSchmidt_def, hzero, Finset.sum_empty, sub_zero]
    rfl
  rw [tiltWeight_thetaE_eq_exp hd hv0 hΞm hΞ t ω x hG hL, hqr, sub_eq_neg_add, Real.exp_add,
    show Real.exp (2 * Real.log ‖WithLp.toLp 2 (G.col 0)‖) =
      Real.exp (Real.log ‖WithLp.toLp 2 (G.col 0)‖) ^ 2 from Real.exp_nat_mul _ 2,
    Real.exp_log ((norm_nonneg _).lt_of_ne' hnorm)]
  rfl

/-- `E |e^{-Bt} |Γ_t ξ|²|^{-r}` for the tilt weight. -/
theorem lintegral_tiltWeight_rpow_neg [NeZero d] (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E')
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hL : IsDriftedBrownian (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x)
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)) (qrDrift d hd (energyExponent d σS2 β))
      (Matrix.of fun i j => spectraK d hd (energyExponent d σS2 β) *
        projSumZero d (Pi.single j 1) i) P) (t : ℝ≥0) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)) ^ (-r) ∂P =
      ENNReal.ofReal (Real.exp (energyK (energyExponent d σS2 β) (-r) * t)) := by
  obtain ⟨hi, he⟩ := integral_rpow_tilt_exponential hv0 (hθ := thetaE_mem_sumZero) hL t (-r)
  dsimp only at hi he
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun ω => Real.rpow_nonneg (Real.exp_nonneg _) _)
  rw [he, qrRate_thetaE hd hv0] at h
  rw [show energyK (energyExponent d σS2 β) (-r) * t =
    ((-r) ^ 2 - -r) * (energyExponent d σS2 β / 2) * t by rw [energyK]; ring, h]
  refine lintegral_congr fun ω => ?_
  rw [tiltWeight]
  rw [qrRate_thetaE hd hv0, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]

end MatrixChaos.Spectra
