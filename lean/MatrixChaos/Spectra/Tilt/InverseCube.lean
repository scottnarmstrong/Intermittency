module

public import MatrixChaos.Spectra.Tilt.SmallMass
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.CubeGeometry
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The restart for the inverse moments of the tilt mass of a cube of side at most three,
Lemma 12.5(iv) (`12-spectra.tex:90`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem ofReal_mul_rpow {c : ℝ} (hc : 0 < c) (x : ℝ≥0∞) (z : ℝ) :
    (ENNReal.ofReal c * x) ^ z = ENNReal.ofReal (c ^ z) * x ^ z := by
  rw [ENNReal.mul_rpow_eq_ite, ite_eq_right (by simp [hc]), ENNReal.ofReal_rpow_of_pos hc]

private theorem lintegral_sqrt_mul_le {μ : Measure Ω} {S Z : Ω → ℝ≥0∞} (hS : AEMeasurable S μ)
    (hZ : AEMeasurable Z μ) {p : ℝ} :
    ∫⁻ ω, S ω ^ (1 / 2 : ℝ) * Z ω ^ (-p) ∂μ ≤
      (∫⁻ ω, S ω ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, Z ω ^ (-(2 * p)) ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hS.pow_const _) (hZ.pow_const _)).trans_eq ?_
  congr 2
  · refine lintegral_congr fun ω => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  · refine lintegral_congr fun ω => ?_
    rw [← ENNReal.rpow_mul]
    congr 1
    ring

/-- The inverse moment of the normalized mass of a cube of side comparable to `e^{-n}`, from the
moment of the flow at the time `n` and the inverse moments for unit cubes. -/
theorem lintegral_tiltLimit_cube_rpow_neg_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsSmoothContVersion hX β E') (hv : energyExponent d σS2 β < 2 * d)
    {Θ : Set (Fin d → ℝ)}
    (H : ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      ∃ τ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ τ ∧
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
          Bornology.IsBounded (Function.support f) →
          ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ
            j ω x (detOneFlow_mul_frame_det_ne_zero hE' hΞ j ω x)) atTop (𝓝 (∫ x, f x ∂τ ω))) ∧
        ∀ A, MeasurableSet A → ∫⁻ ω, τ ω A ∂P = volume A)
    (hθΘ : θ ∈ Θ) (hθ : θ ∈ sumZero d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    {B : ℝ} (hB : 0 < B)
    (hBw : ∀ (Γ O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ hG : (Γ * O).det ≠ 0, Γ.det = 1 → ∀ t : ℝ, 0 ≤ t →
        1 ≤ matrixOpNorm Γ ∧ Real.exp (-(B * t)) * matrixOpNorm Γ ^ (-B) ≤
          Real.exp (θ ⬝ᵥ (qrLog (Γ * O) hG - t • qrDrift d hd (energyExponent d σS2 β)) -
            qrRate d hd (energyExponent d σS2 β) hv0
              (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t))
    {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hunit : ∀ Ξ' (τ : Ω → Measure (EuclideanSpace ℝ (Fin d))), IsTiltLimit hX β hd hv0 θ Ξ' τ →
      ∀ b, ∫⁻ ω, τ ω (closedCube b 1 one_pos) ^ (-(2 * p)) ∂P ≤ ENNReal.ofReal M)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσ : IsTiltLimit hX β hd hv0 θ Ξ σ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hrn : 1 ≤ Real.exp n * r) (hrn' : Real.exp n * r ≤ 3) {C : ℝ} (hC : 0 ≤ C)
    (hCb : let R := (3 * √d + 1) * Real.exp (-(n : ℝ))
      let S := flowBallSup σS2 σΩ2 β E' n (2 * B * p) a R
      AEMeasurable S P ∧ ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p) ∂P ≤
      ENNReal.ofReal (Real.exp (B * p * n) * (C ^ (1 / 2 : ℝ) *
        ((3 ^ d) ^ (2 * p) * M) ^ (1 / 2 : ℝ))) := by
  let Q := closedCube a r hr
  let S := flowBallSup σS2 σΩ2 β E' n (2 * B * p) a ((3 * √d + 1) * Real.exp (-(n : ℝ)))
  have hen : Real.exp (-(n : ℝ)) * Real.exp n = 1 := by rw [← Real.exp_add]; simp
  have hr3 : r ≤ 3 * Real.exp (-(n : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hrn'
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := energyLimit_closedCube_volume a hr
  have hvol0 : volume Q ≠ 0 := by rw [hvol]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvolt : volume Q ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  obtain ⟨Y, Ξ', ρ, hY, hρ, hlow, hlaw⟩ := exists_restart_mass (hθ := hθ) hS hΩ
    (SatisfiesK2.satisfiesK1 hd hk) (SatisfiesK2.apply_zero hd hk) hE' hv hI (H θ hθΘ hθ) hB hBw
    hσ n (measurableSet_tiltCube a hr)
    (by positivity : 0 < (3 * √(d : ℝ) + 1) * Real.exp (-(n : ℝ)))
    (tiltCube_subset_ball a hr (R := (3 * √d + 1) * Real.exp (-(n : ℝ))) (by
      have h := mul_le_mul_of_nonneg_left hr3 (Real.sqrt_nonneg d)
      have := Real.exp_pos (-(n : ℝ))
      nlinarith)) (p := 2 * B * p) (by positivity)
  -- The restarted mass of the cube, normalized.
  let Z (ω : Ω) := Y ω / volume Q
  have hZ : AEMeasurable Z P := hY.div_const _
  have hpoint : ∀ᵐ ω ∂P, (σ ω Q / volume Q) ^ (-p) ≤
      ENNReal.ofReal (Real.exp (B * p * n)) * (S ω ^ (1 / 2 : ℝ) * Z ω ^ (-p)) := by
    have hSt : ∀ᵐ ω ∂P, S ω < ⊤ :=
      ae_lt_top' hCb.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCb.2)
    filter_upwards [hlow, hSt] with ω ⟨hS1, hω⟩ hSω
    have hS0 : S ω ≠ 0 := (one_pos.trans_le hS1).ne'
    have hexp : -(B / (2 * B * p)) = -(1 / (2 * p)) := by
      rw [neg_inj]
      field_simp
    rw [hexp] at hω
    change ENNReal.ofReal _ * S ω ^ (-(1 / (2 * p))) * Y ω ≤ σ ω Q at hω
    have hT0 : S ω ^ (-(1 / (2 * p))) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hS0, hSω.ne]
    have hTt : S ω ^ (-(1 / (2 * p))) ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, hS0, hSω.ne]
    have e₁ : -(B * n) * -p = B * p * n := by ring
    have e₂ : -(1 / (2 * p)) * -p = 1 / 2 := by field_simp
    refine (ennreal_rpow_le_rpow_of_nonpos (ENNReal.div_le_div_right hω _)
      (neg_nonpos.2 hp.le)).trans_eq ?_
    rw [mul_div_assoc, mul_assoc, ofReal_mul_rpow (Real.exp_pos _), ← Real.exp_mul,
      ENNReal.mul_rpow_eq_ite, ite_eq_right (by simp only [hT0, hTt, false_and, or_self,
        not_false_eq_true]), ← ENNReal.rpow_mul, e₁, e₂]
  have hZm : ∫⁻ ω, Z ω ^ (-(2 * p)) ∂P ≤ ENNReal.ofReal ((3 ^ d) ^ (2 * p) * M) := by
    have h2p : -(2 * p) ≤ 0 := by linarith
    refine (hlaw (fun y => (y / volume Q) ^ (-(2 * p)))
      ((measurable_id.div_const _).pow_const _)).trans_le ?_
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((3 ^ d) ^ (2 * p) * M)) ?_).trans
      (by simp)
    filter_upwards [hρ] with ω hω
    have hsub := unitCube_subset_preimage a hr n 0 (fun i => le_rfl)
      (fun i => by simpa only [PiLp.zero_apply, zero_add] using hrn)
    have hscale : ENNReal.ofReal (((3 : ℝ) ^ d)⁻¹) ≤
        ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) / volume Q := by
      rw [hvol, ← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      calc
        r ^ d ≤ (3 * Real.exp (-(n : ℝ))) ^ d := by gcongr
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    calc
      _ ≤ ∫⁻ v, ENNReal.ofReal ((3 ^ d) ^ (2 * p)) *
          ρ (ω, v) (closedCube (Real.exp (n : ℝ) • a + 0) 1 one_pos) ^ (-(2 * p)) ∂P := by
        refine lintegral_mono fun v => ?_
        have hle : ENNReal.ofReal (((3 : ℝ) ^ d)⁻¹) *
            ρ (ω, v) (closedCube (Real.exp (n : ℝ) • a + 0) 1 one_pos) ≤
            ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) *
              ρ (ω, v) ((fun y => Real.exp (-(n : ℝ)) • y) ⁻¹' Q) / volume Q := by
          rw [ENNReal.mul_div_right_comm]
          exact mul_le_mul' hscale (measure_mono hsub)
        refine (ennreal_rpow_le_rpow_of_nonpos hle h2p).trans_eq ?_
        rw [ofReal_mul_rpow (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity), inv_inv]
      _ = ENNReal.ofReal ((3 ^ d) ^ (2 * p)) * ∫⁻ v,
          ρ (ω, v) (closedCube (Real.exp (n : ℝ) • a + 0) 1 one_pos) ^ (-(2 * p)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right (hunit _ _ hω _) _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (B * p * n)) * (S ω ^ (1 / 2 : ℝ) * Z ω ^ (-p)) ∂P :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (Real.exp (B * p * n)) * ∫⁻ ω, S ω ^ (1 / 2 : ℝ) * Z ω ^ (-p) ∂P :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (B * p * n)) * (ENNReal.ofReal C ^ (1 / 2 : ℝ) *
        ENNReal.ofReal ((3 ^ d) ^ (2 * p) * M) ^ (1 / 2 : ℝ)) := by
      refine mul_le_mul_right ((lintegral_sqrt_mul_le hCb.1 hZ).trans ?_) _
      exact mul_le_mul' (ENNReal.rpow_le_rpow hCb.2 (by norm_num))
        (ENNReal.rpow_le_rpow hZm (by norm_num))
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

end MatrixChaos.Spectra
