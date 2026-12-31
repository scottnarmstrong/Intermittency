module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.RootedBands.VariableTilt
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Spectra.Brownian.Lengths
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Spectra.Brownian.Restart
import MatrixChaos.Spectra.FlowSpace
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.RootedBands.Modulus
import MatrixChaos.Spectra.Spatial.Band
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Geometry

/-! # The path of lengths at a point (`12-spectra.tex:70`, `12-spectra.tex:137`)

At a fixed point `x` the lengths `L(i, x)` at integer times are adapted to the past, their
increments are independent of the past, and they have the exponential moments of a Gaussian vector
of mean `ℓ` and covariance `k P_𝔞`. These are the hypotheses of the estimates for `variableTilt`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The past of the noise at integer times, augmented by the null sets. -/
@[expose] def bandPast (hX : IsSepNoise P X σS2 σΩ2 k₀) : Filtration ℕ mΩ where
  seq n := augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) (n : ℝ≥0)
  mono' _ _ h := Filtration.mono _ (Nat.cast_le.2 h)
  le' _ := Filtration.le _ _

variable {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} [IsProbabilityMeasure P]

/-- The lengths `L(i, x) = qrLog (Γ_i(x) Ξ(x))` at integer times. -/
@[expose] noncomputable def bandLengths (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : ℕ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  qrLog (detOneFlow σS2 σΩ2 β E' i ω x * Ξ x) (detOneFlow_mul_frame_det_ne_zero hE' hΞ i ω x)

private theorem qrLog_congr {G G' : Matrix (Fin d) (Fin d) ℝ} (h : G = G') (hG : G.det ≠ 0)
    (hG' : G'.det ≠ 0) : qrLog G hG = qrLog G' hG' := by
  subst h
  rfl

private theorem bandLengths_succ (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    bandLengths hE' hΞ (n + 1) ω x = qrLog (detOneFlow σS2 σΩ2 β E' (n + 1) ω x * Ξ x)
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ (n + 1) ω x) :=
  qrLog_congr (by rw [Nat.cast_add, Nat.cast_one]) _ _

theorem measurable_bandLengths (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable[bandPast hX n] fun ω => bandLengths hE' hΞ n ω x :=
  measurable_qrLog_detOneFlow_past hk₀1 hE' x (hΞ x) n

/-- The lengths in a constant frame are continuous in space. -/
theorem continuous_bandLengths (hE' : IsSmoothContVersion hX β E')
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (n : ℕ) (ω : Ω) :
    Continuous (bandLengths hE' (fun _ => hR) n ω) :=
  continuous_qrLog_of_det_ne_zero ((continuous_detOneFlow hE' n ω).matrix_mul continuous_const)
    fun y => detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hR) n ω y

/-- The lengths are jointly measurable for the past at any later time and the position. -/
theorem measurable_bandLengths_prod_past (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i n : ℕ}
    (hin : i ≤ n) :
    Measurable[(bandPast hX n).prod inferInstance]
      fun p : Ω × EuclideanSpace ℝ (Fin d) => bandLengths hE' hΞ i p.1 p.2 := by
  have h := measurable_detOneFlow_prod_past hk₀1 hE' (Nat.cast_le.2 hin : (i : ℝ≥0) ≤ n)
  have hdet (p : Ω × EuclideanSpace ℝ (Fin d)) :=
    detOneFlow_mul_frame_det_ne_zero hE' hΞ i p.1 p.2
  let _ : MeasurableSpace Ω := bandPast hX n
  exact measurable_qrLog (gram_measurable_mul h (hΞm.comp measurable_snd)) hdet

/-- The varying tilt along the lengths is jointly measurable for the past and the position. -/
theorem measurable_variableTilt_bandLengths_prod_past (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hd : 2 ≤ d) (v : ℝ)
    (θ : ℕ → Fin d → ℝ) (n : ℕ) :
    Measurable[(bandPast hX n).prod inferInstance] fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      variableTilt d hd v θ (fun i => bandLengths hE' hΞ i p.1 p.2) n := by
  have h (i : ℕ) (hi : i ≤ n) := measurable_bandLengths_prod_past hk₀1 hE' hΞm hΞ hi
  let _ : MeasurableSpace Ω := bandPast hX n
  refine Finset.measurable_fun_prod _ fun i hi => Real.measurable_exp.comp ?_
  have hi' := Finset.mem_range.1 hi
  have hD := ((h (i + 1) hi').sub (h i hi'.le)).sub_const (qrDrift d hd v)
  exact (Finset.measurable_fun_sum _ fun a _ =>
    ((measurable_pi_apply a).comp hD).const_mul _).sub_const _

/-- The density `w_n(x)` with values in `ℝ≥0∞`, as a function of `(ω, x)`, is measurable for the
past at the band `n` and the position. -/
theorem measurable_rootDensity (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hd : 2 ≤ d) (v : ℝ)
    (θ : ℕ → Fin d → ℝ) (n : ℕ) :
    Measurable[(bandPast hX n).prod inferInstance] fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (variableTilt d hd v θ (fun i => bandLengths hE' hΞ i p.1 p.2) n) :=
  (measurable_variableTilt_bandLengths_prod_past hk₀1 hE' hΞm hΞ hd v θ n).ennreal_ofReal

/-- The lengths start from zero, almost surely at all points together. -/
theorem bandLengths_zero_ae (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ x, bandLengths hE' hΞ 0 ω x = 0 := by
  filter_upwards [ae_forall_detOneFlow_zero hd (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hE']
    with ω hω x
  funext i
  have hdet : (Ξ x * 1).det ≠ 0 := by
    rw [Matrix.mul_one]
    exact (Matrix.UnitaryGroup.det_isUnit ⟨Ξ x, hΞ x⟩).ne_zero
  have h := qrLog_eq_log_diagonal (hΞ x) (R := 1) Matrix.blockTriangular_one
    (fun i => by simp) hdet i
  rw [Matrix.one_apply_eq, Real.log_one] at h
  rw [Pi.zero_apply, ← h, bandLengths]
  exact congrFun (qrLog_congr (by rw [Nat.cast_zero, hω x, Matrix.one_mul, Matrix.mul_one]) _ _) i

/-- The increments of the lengths are independent of the past (Lemma 12.4(ii)). -/
theorem indep_bandLengths_increment (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Indep (MeasurableSpace.comap
      (fun ω => bandLengths hE' hΞ (n + 1) ω x - bandLengths hE' hΞ n ω x) inferInstance)
      (bandPast hX n) P := by
  have h := ((qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' x (hΞ x)).2.2.1 n).2.1
  refine indep_of_indep_of_le_left h ?_
  have he : (fun ω => bandLengths hE' hΞ (n + 1) ω x - bandLengths hE' hΞ n ω x) =
      (fun f : ℝ≥0 → Fin d → ℝ => f 1) ∘ fun ω (t : ℝ≥0) =>
        qrLog (detOneFlow σS2 σΩ2 β E' (n + t) ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ (n + t) ω x) -
        qrLog (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) := by
    funext ω
    rw [bandLengths_succ, bandLengths, Function.comp_apply]
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply (1 : ℝ≥0)).comap_le

/-- The increments of the lengths have the exponential moments of a Gaussian vector of mean `ℓ`
and covariance `k P_𝔞`. -/
theorem lintegral_exp_bandLengths_increment (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv0 : 0 < energyExponent d σS2 β) (hv : energyExponent d σS2 β < 2 * d)
    (hE' : IsSmoothContVersion hX β E') (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (a : Fin d → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (bandLengths hE' hΞ (n + 1) ω x -
        bandLengths hE' hΞ n ω x - qrDrift d hd (energyExponent d σS2 β)))) ∂P =
      ENNReal.ofReal (Real.exp (spectraK d hd (energyExponent d σS2 β) / 2 *
        (projSumZero d a ⬝ᵥ projSumZero d a))) := by
  set v := energyExponent d σS2 β
  have hQ := qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' x (hΞ x)
  have hB := (hQ.2.2.1 n).2.2
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hb : projSumZero d a ∈ sumZero d := by
    change ∑ i, projSumZero d a i = 0
    simp only [projSumZero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hproj {z : Fin d → ℝ} (hz : z ∈ sumZero d) : projSumZero d a ⬝ᵥ z = a ⬝ᵥ z := by
    simp only [projSumZero, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      show ∑ i, z i = 0 from hz, mul_zero, sub_zero]
  obtain ⟨hi, hm⟩ := integral_rpow_tilt_exponential hv0 (hθ := hb) hB 1 1
  simp only [Real.rpow_one, one_pow, sub_self, zero_mul, Real.exp_zero, NNReal.coe_one,
    one_smul, mul_one] at hi hm
  rw [tiltRate_eq hv0] at hi hm
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (projSumZero d a ⬝ᵥ
      (qrLog (detOneFlow σS2 σΩ2 β E' (n + 1) ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ (n + 1) ω x) -
        qrLog (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) - qrDrift d hd v) -
      spectraK d hd v * (projSumZero d a ⬝ᵥ projSumZero d a) / 2)) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Real.exp_nonneg _), hm,
      ENNReal.ofReal_one]
  have hsum := hQ.2.1
  have he : (fun ω => ENNReal.ofReal (Real.exp (a ⬝ᵥ (bandLengths hE' hΞ (n + 1) ω x -
      bandLengths hE' hΞ n ω x - qrDrift d hd v)))) =ᵐ[P] fun ω =>
      ENNReal.ofReal (Real.exp (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))) *
        ENNReal.ofReal (Real.exp (projSumZero d a ⬝ᵥ
      (qrLog (detOneFlow σS2 σΩ2 β E' (n + 1) ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ (n + 1) ω x) -
        qrLog (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) - qrDrift d hd v) -
      spectraK d hd v * (projSumZero d a ⬝ᵥ projSumZero d a) / 2)) := by
    filter_upwards [hsum] with ω hω
    have hz : qrLog (detOneFlow σS2 σΩ2 β E' (n + 1) ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ (n + 1) ω x) -
        qrLog (detOneFlow σS2 σΩ2 β E' n ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) - qrDrift d hd v ∈ sumZero d := by
      have e₁ : ∑ i, _ = (0 : ℝ) := hω (n + 1)
      have e₂ : ∑ i, _ = (0 : ℝ) := hω n
      have e₃ : ∑ i, qrDrift d hd v i = 0 := (qrDrift_mem_qrCone hd hv0).2
      change ∑ i, (_ - _ - _) = (0 : ℝ)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e₃, sub_zero]
      exact sub_eq_zero.2 (e₁.trans e₂.symm)
    rw [hproj hz, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, bandLengths_succ,
      bandLengths]
    exact congrArg (fun r => ENNReal.ofReal (Real.exp r)) (by ring)
  rw [lintegral_congr_ae he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]

/-- At integer times the tilt with a fixed parameter is the constant case of `variableTilt`. -/
theorem tiltWeight_ae_eq_variableTilt (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    (hv0 : 0 < energyExponent d σS2 β) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d)
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ n ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x) =
      variableTilt d hd (energyExponent d σS2 β) (fun _ => θ)
        (fun i => bandLengths hE' hΞ i ω x) n := by
  filter_upwards [bandLengths_zero_ae hd hk₀ hE' hΞ] with ω hω n x
  rw [variableTilt_const, hω x, sub_zero, tiltWeight, tiltRate_eq hv0]
  simp only [bandLengths, NNReal.coe_natCast]

end MatrixChaos.Spectra
