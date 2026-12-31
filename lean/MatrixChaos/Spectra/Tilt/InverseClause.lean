module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Moments.Ball
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.ClassTests
import MatrixChaos.Spectra.Tilt.CubeClause
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.InverseCube
import MatrixChaos.Spectra.Tilt.TailMoment
import MatrixChaos.Spectra.Tilt.WeightLower
import MatrixChaos.Spectra.Version.SmoothCont
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The inverse moments of the tilt measures, Lemma 12.5(iv) (`12-spectra.tex:78, 90`), with a
constant uniform in the tilt and in the frame field. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

private theorem exists_flowBallSup_moment {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (β : ℝ)
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {p R : ℝ} (hp : 0 < p)
    (hR : 1 ≤ R) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 ≤ Λ ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (E'), IsSmoothContVersion hX β E' →
        ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin d)),
          let S := flowBallSup σS2 σΩ2 β E' n p a (R * Real.exp (-(n : ℝ)))
          AEMeasurable S P ∧ ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (C * Real.exp (Λ * n)) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := energyLimit_ball_moments.{uLaw} (β := β) hd hS hΩ k₀ p hp R hR
  refine ⟨C, max (momentRate d hd (energyExponent d σS2 β) p) 0, hC, le_max_right _ _,
    fun φ hk Ω _ P _ X hX E' hE' n a => ?_⟩
  obtain ⟨hm, hb⟩ := h φ hk P X hX E' hE'.1.2.2 (fun t ω => continuous_matrix fun i j =>
    (hE'.2.1 t ω i j).continuous) n a
  refine ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  exact le_max_left _ _

private theorem exists_scale {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    ∃ n : ℕ, 1 ≤ Real.exp n * r ∧ Real.exp n * r ≤ 3 := by
  have hexp (x : ℝ) : Real.exp x * r = Real.exp (x + Real.log r) := by
    rw [Real.exp_add, Real.exp_log hr]
  refine ⟨⌈-Real.log r⌉₊, ?_, ?_⟩
  · rw [hexp]
    exact Real.one_le_exp (by linarith [Nat.le_ceil (-Real.log r)])
  · rcases le_total r 1 with h1 | h1
    · have h := Nat.ceil_lt_add_one (neg_nonneg.2 (Real.log_nonpos hr.le h1))
      rw [hexp]
      exact (Real.exp_le_exp.2 (by linarith : _ ≤ (1 : ℝ))).trans Real.exp_one_lt_three.le
    · rw [Nat.ceil_eq_zero.2 (neg_nonpos.2 (Real.log_nonneg h1))]
      simpa using hr3

private theorem scale_bound {r γ T : ℝ} (hr : 0 < r) (hγ : 0 ≤ γ) (hT : 0 ≤ T) {n : ℕ}
    (hn : Real.exp n * r ≤ 3) :
    T * Real.exp (γ * n) ≤ (T * 3 ^ γ + γ + 1) * (1 + r ^ (-(T * 3 ^ γ + γ + 1))) := by
  have h3 : (0 : ℝ) ≤ T * 3 ^ γ := by positivity
  have he : Real.exp (γ * n) ≤ 3 ^ γ * r ^ (-γ) := by
    rw [mul_comm γ, Real.exp_mul, Real.rpow_neg hr.le, ← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num) hr.le]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) ((le_div_iff₀ hr).2 hn) hγ
  have hrγ : r ^ (-γ) ≤ 1 + r ^ (-(T * 3 ^ γ + γ + 1)) := by
    rcases le_total r 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith : -(T * 3 ^ γ + γ + 1) ≤ -γ)
      linarith
    · have := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hγ)
      have := Real.rpow_nonneg hr.le (-(T * 3 ^ γ + γ + 1))
      linarith
  calc
    _ ≤ T * (3 ^ γ * r ^ (-γ)) := by gcongr
    _ = T * 3 ^ γ * r ^ (-γ) := by ring
    _ ≤ _ := mul_le_mul (by linarith) hrγ (by positivity) (by linarith)

/-- The inverse moments for unit cubes. -/
private theorem exists_unitCube_moment {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (_hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
    ∀ {B : ℝ}, 0 < B → (∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d →
      ∀ (Γ O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ hG : (Γ * O).det ≠ 0, Γ.det = 1 → ∀ t : ℝ, 0 ≤ t →
        1 ≤ matrixOpNorm Γ ∧ Real.exp (-(B * t)) * matrixOpNorm Γ ^ (-B) ≤
          Real.exp (θ ⬝ᵥ (qrLog (Γ * O) hG - t • qrDrift d hd v) -
            qrRate d hd v hv0 (tiltPoint d hd v θ hθ) * t)) →
    ∀ p : ℝ, 0 < p → ∃ M : ℝ, 0 < M ∧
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
      ∀ θ ∈ Θ, ∀ Ξ (σ : Ω → Measure (EuclideanSpace ℝ (Fin d))), IsTiltLimit hX β hd hv0 θ Ξ σ →
        ∀ a, ∫⁻ ω, σ ω (closedCube a 1 one_pos) ^ (-p) ∂P ≤ ENNReal.ofReal M := by
  intro v hv0 hΘD B hB hBw p hp
  obtain ⟨K, _, hK⟩ :=
    tilt_measures_cube_moment_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  have hR : 1 ≤ (√(d : ℝ) + 1) * Real.exp ((2 : ℕ) : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (d : ℝ)])
      (Real.one_le_exp (Nat.cast_nonneg _))
  have hball (q : ℝ) := fun hq : 0 < q =>
    exists_flowBallSup_moment.{uLaw} hd β hS hΩ k₀ (mul_pos hB hq) hR
  choose! C Λ hC _ hCb using hball
  let C' (q : ℝ) : ℝ := |C q| * Real.exp (Λ q * (2 : ℕ))
  obtain ⟨M, hM, h⟩ := exists_rpow_neg_bound_of_recursion.{uLaw, uLaw} (C := C')
    (fun q => by positivity) (2 * B + 2 * d) hs1 K hp
  refine ⟨M, hM, fun φ hk Ω _ P _ X hX hQR θ hθΘ Ξ σ hσ a => ?_⟩
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hk hX β
  let J := {j : (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) ×
    (Ω → Measure (EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) //
      IsTiltLimit hX β hd hv0 θ j.1 j.2.1}
  let Z (j : J) (ω : Ω) : ℝ≥0∞ := j.1.2.1 ω (closedCube j.1.2.2 1 one_pos)
  have H := exists_tiltLimit_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk
    P X hX hQR hE'
  refine h P Z (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j q hq m _ u => ?_) ⟨(Ξ, σ, a), hσ⟩
  · obtain ⟨_, _, _, _, _, _, hm, _⟩ := id j.2
    exact (Measure.measurable_coe (measurableSet_tiltCube _ _)).comp_aemeasurable hm
  · obtain ⟨hθ, hΞm, hΞ, _⟩ := id j.2
    refine ((tests_of_exists hE' (H θ hθΘ hθ _ hΞm hΞ) j.2).2 _ (measurableSet_tiltCube _ _)).trans ?_
    rw [energyLimit_closedCube_volume, one_pow, ENNReal.ofReal_one]
  · simpa only [one_pow, Real.one_rpow, mul_one] using
      (hK φ hk P X hX hQR θ hθΘ _ _ j.2 j.1.2.2 1 one_pos le_rfl).2
  · obtain ⟨hθ, _, _, _, hI, _⟩ := id j.2
    refine measure_unitCube_small_le hS hΩ hk hE' hv H hθΘ hθ hI hB (hBw θ hθΘ hθ hI) hq
      j.1.2.2 ?_ j.2 u fun Ξ' τ hτ b =>
        le_iSup (fun i : J => P {ω | Z i ω ≤ ENNReal.ofReal (Real.exp (-u))}) ⟨(Ξ', τ, b), hτ⟩
    have hb := hCb q hq φ hk P X hX E' hE' 2 j.1.2.2
    rw [mul_assoc (√(d : ℝ) + 1), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hb
    refine ⟨hb.1, hb.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)

/-- Lemma 12.5(iv), using the QR Brownian law. -/
theorem tilt_measures_inverse_moment_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (_hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
    ∀ p : ℝ, 0 < p → ∃ Cp : ℝ, 0 < Cp ∧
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
      ∀ θ ∈ Θ, ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        Measurable Ξ → (∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
        ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 3 →
            let M := fun ω => (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p)
            AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤ ENNReal.ofReal (Cp * (1 + r ^ (-Cp))) := by
  intro v hv0 hΘD p hp
  obtain ⟨B, hB, hBw⟩ := exists_tilt_exponential_lower_bound hd hv0 hΘ
  obtain ⟨M, hM, hunit⟩ := exists_unitCube_moment.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD hB hBw
    (2 * p) (by positivity)
  obtain ⟨C, Λ, hC, hΛ, hCb⟩ := exists_flowBallSup_moment.{uLaw} hd β hS hΩ k₀
    (by positivity : 0 < 2 * B * p) (by linarith [Real.sqrt_nonneg (d : ℝ)] : 1 ≤ 3 * √(d : ℝ) + 1)
  let γ : ℝ := B * p + Λ / 2
  let T : ℝ := C ^ (1 / 2 : ℝ) * ((3 ^ d) ^ (2 * p) * M) ^ (1 / 2 : ℝ)
  have hγ : 0 ≤ γ := by positivity
  have hT : 0 ≤ T := by positivity
  refine ⟨T * 3 ^ γ + γ + 1, by positivity,
    fun φ hk Ω _ P _ X hX hQR θ hθΘ Ξ _ _ σ hσ a r hr hr3 => ?_⟩
  obtain ⟨hθ, _, _, _, hI, ⟨E', hE'⟩, hσm, _⟩ := id hσ
  obtain ⟨n, hn1, hn3⟩ := exists_scale hr hr3
  refine ⟨(((Measure.measurable_coe (measurableSet_tiltCube a hr)).comp_aemeasurable
    hσm).div_const _).pow_const _, ?_⟩
  have H := exists_tiltLimit_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk
    P X hX hQR hE'
  refine (lintegral_tiltLimit_cube_rpow_neg_le hS hΩ hk hE' hv H hθΘ hθ hI hB (hBw θ hθΘ hθ hI)
    hp hM.le (fun Ξ' τ hτ b => hunit φ hk P X hX hQR θ hθΘ Ξ' τ hτ b) hσ a hr n hn1 hn3
    (by positivity) (hCb φ hk P X hX E' hE' n a)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (le_of_eq ?_).trans (scale_bound hr hγ hT hn3)
  rw [Real.mul_rpow hC.le (Real.exp_nonneg _), ← Real.exp_mul]
  have he : Real.exp (γ * n) = Real.exp (B * p * n) * Real.exp (Λ * n * (1 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [γ]
    ring
  rw [he]
  dsimp only [T]
  ring

end MatrixChaos.Spectra
