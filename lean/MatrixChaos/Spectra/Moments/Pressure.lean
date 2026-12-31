module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Spectra.Variational.Minimizer
import MatrixChaos.Spectra.Variational.Saturation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The annealed pressure `K_tr` at positive orders equals `K_e`; at a negative order `-p` it is
the rate of `E e^{-2 p max_i L_i}` for the Brownian motion of the QR logarithms
(`12-spectra.tex:93, 109`). The upper bound uses `max_i L_i ≥ λ · L` for the optimal probability
vector `λ`, so no density estimate and no rearrangement is needed. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} [NeZero d] {v : ℝ}

theorem traceK_eq_energyK (hd : 2 ≤ d) (hv : 0 < v) {q : ℝ} (hq : 0 ≤ q) :
    traceK d hd v hv q = energyK v q := by
  have h := tiltPoint_thetaE_level hd v q
  have h2 := traceK_eq_at_traceMinimizer hd hv q
  simp only [traceMinimizer_of_nonneg hd hv hq, tiltPoint_thetaE_rate hd hv q] at h2
  rw [h2, energyK]
  simp only [qrLevel] at h
  rw [show 2 * tiltPoint d hd v (q • thetaE d) (smul_thetaE_mem_sumZero q) 0 - spectraB d v =
    v * q - v / 2 by linarith]
  ring

theorem continuous_traceK (hd : 2 ≤ d) (hv : 0 < v) : Continuous (traceK d hd v hv) := by
  have h : traceK d hd v hv = fun q => q * (2 * traceMinimizer d hd v hv q 0 - spectraB d v) -
      qrRate d hd v hv (traceMinimizer d hd v hv q) := funext (traceK_eq_at_traceMinimizer hd hv)
  rw [h]
  have hz := continuous_traceMinimizer hd hv
  exact (continuous_id.mul ((((continuous_apply 0).comp hz).const_mul 2).sub continuous_const)).sub
    ((continuous_qrRate hd hv).comp hz)

/-- The objective of `K_tr` at a point of the cone is at most `K_tr`. -/
private theorem objective_le_traceK (hd : 2 ≤ d) (hv : 0 < v) (q : ℝ) {z : Fin d → ℝ}
    (hz : z ∈ qrCone d) :
    q * (2 * z 0 - spectraB d v) - qrRate d hd v hv z ≤ traceK d hd v hv q := by
  have h := (traceMinimizer_spec hd hv q).2 z hz
  have h2 := traceK_eq_at_traceMinimizer hd hv q
  dsimp only at h2
  rw [h2]
  simp only [qrLevel] at h
  linarith

/-- Some level `τ` makes `(ℓ_i - τ)₊` a probability vector. -/
private theorem exists_water_level (ℓ : Fin d → ℝ) :
    ∃ τ : ℝ, ∑ i, max (ℓ i - τ) 0 = 1 := by
  let F (τ : ℝ) := ∑ i, max (ℓ i - τ) 0
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub continuous_id).max continuous_const
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) ℓ ⟨0, Finset.mem_univ 0⟩
  have h0 : F (ℓ m) = 0 := Finset.sum_eq_zero fun i hi =>
    max_eq_right (sub_nonpos.2 (hm i hi))
  have h1 : 1 ≤ F (ℓ m - 1) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (ℓ i - (ℓ m - 1)) 0)
      (fun i _ => le_max_right _ _) (Finset.mem_univ m))
    simp
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' (by linarith : ℓ m - 1 ≤ ℓ m) hF.continuousOn
    (⟨h0.le.trans zero_le_one, h1⟩ : (1 : ℝ) ∈ Icc (F (ℓ m)) (F (ℓ m - 1)))
  exact ⟨τ, hτ⟩

/-- There is a probability vector whose exponential moment has rate at most `K_tr` at a negative
order. -/
private theorem exists_optimal_weights (hd : 2 ≤ d) (hv : 0 < v) {p : ℝ} (hp : 0 < p) :
    ∃ lam : Fin d → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      -(2 * p) * (lam ⬝ᵥ qrDrift d hd v) + 2 * p ^ 2 * spectraK d hd v *
        (projSumZero d lam ⬝ᵥ projSumZero d lam) + p * spectraB d v ≤ traceK d hd v hv (-p) := by
  let k := spectraK d hd v
  let ℓ := qrDrift d hd v
  have hk : 0 < k := spectraK_pos hd hv
  let c := 2 * p * k
  have hc : 0 < c := by positivity
  obtain ⟨τ, hτ⟩ := exists_water_level fun i => ℓ i / c
  let lam (i : Fin d) := max (ℓ i / c - τ) 0
  let u := projSumZero d lam
  let z := ℓ - c • u
  have hℓ := qrDrift_mem_qrCone hd hv
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hu : ∑ i, u i = 0 := by
    simp only [u, projSumZero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hzi (i : Fin d) : z i = min (c * τ) (ℓ i) + c / d := by
    have h1 : z i = ℓ i - c * (lam i - 1 / d) := by
      simp only [z, u, projSumZero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ j, lam j = 1 from hτ]
    have h2 : c * lam i = max (ℓ i - c * τ) 0 := by
      simp only [lam]
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub, mul_div_cancel₀ _ hc.ne']
    have h3 : ℓ i - max (ℓ i - c * τ) 0 = min (c * τ) (ℓ i) := by
      rcases le_total (ℓ i) (c * τ) with h | h
      · rw [max_eq_right (sub_nonpos.2 h), min_eq_right h, sub_zero]
      · rw [max_eq_left (sub_nonneg.2 h), min_eq_left h, sub_sub_cancel]
    rw [h1, mul_sub, h2, ← h3]
    ring
  have hz : z ∈ qrCone d := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [hzi, hzi]
      gcongr
      exact hℓ.1 hij
    · change ∑ i, (ℓ i - c * u i) = 0
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_zero, sub_zero]
      exact hℓ.2
  -- `z` is constant, equal to its largest coordinate, on the support of the weights
  have hsupp (i : Fin d) : lam i * z i = lam i * z 0 := by
    rcases eq_or_ne (lam i) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · have hi : c * τ ≤ ℓ i := by
        by_contra hlt
        refine h (max_eq_right ?_)
        rw [sub_nonpos, div_le_iff₀ hc, mul_comm]
        exact (not_le.1 hlt).le
      rw [hzi, hzi, min_eq_left hi, min_eq_left (hi.trans (hℓ.1 (Fin.zero_le i)))]
  have hdot : lam ⬝ᵥ z = z 0 := by
    simp only [dotProduct, hsupp, ← Finset.sum_mul]
    rw [show ∑ j, lam j = 1 from hτ, one_mul]
  have hlu : lam ⬝ᵥ u = u ⬝ᵥ u := by
    have h : lam = u + fun _ => (∑ j, lam j) / d := by
      funext i
      simp [u, projSumZero]
    conv_lhs => rw [h, add_dotProduct]
    simp only [dotProduct, ← Finset.mul_sum, hu, mul_zero, add_zero]
  have hrate : qrRate d hd v hv z = 2 * p ^ 2 * k * (u ⬝ᵥ u) := by
    have h : z - qrDrift d hd v = -(c • u) := by
      change ℓ - c • u - ℓ = _
      abel
    rw [qrRate, h, neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change c * (c * (u ⬝ᵥ u)) / (2 * k) = _
    simp only [c]
    field_simp
  have hlin : z 0 = lam ⬝ᵥ ℓ - c * (u ⬝ᵥ u) := by
    rw [← hdot, ← hlu]
    change lam ⬝ᵥ (ℓ - c • u) = _
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine ⟨lam, fun i => le_max_right _ _, hτ, ?_⟩
  refine le_trans (le_of_eq ?_) (objective_le_traceK hd hv (-p) hz)
  rw [hrate, hlin]
  change -(2 * p) * (lam ⬝ᵥ ℓ) + 2 * p ^ 2 * k * (u ⬝ᵥ u) + p * spectraB d v = _
  simp only [c]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The inverse exponential moment of the largest QR logarithm has rate at most `K_tr`. -/
theorem lintegral_exp_max_le_traceK (hd : 2 ≤ d) (hv : 0 < v) {Y : ℝ≥0 → Ω → Fin d → ℝ}
    (hY : IsDriftedBrownian Y (qrDrift d hd v)
      (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (hY0 : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ sumZero d) {p : ℝ} (hp : 0 < p) (t : ℝ≥0) {M : Ω → ℝ}
    (hM : ∀ ω i, Y t ω i ≤ M ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(spectraB d v * t) + 2 * M ω) ^ (-p)) ∂P ≤
      ENNReal.ofReal (Real.exp (traceK d hd v hv (-p) * t)) := by
  obtain ⟨lam, hlam0, hlam1, hopt⟩ := exists_optimal_weights hd hv hp
  let k := spectraK d hd v
  let ℓ := qrDrift d hd v
  let u := projSumZero d lam
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hu : u ∈ sumZero d := by
    change ∑ i, u i = 0
    simp only [u, projSumZero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hproj (y : Fin d → ℝ) (hy : y ∈ sumZero d) : u ⬝ᵥ y = lam ⬝ᵥ y := by
    have hy' : ∑ i, y i = 0 := hy
    simp only [u, projSumZero, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy',
      mul_zero, sub_zero]
  obtain ⟨hi, he⟩ := integral_rpow_tilt_exponential hv (hθ := hu) hY t (-(2 * p))
  dsimp only at hi he
  rw [tiltRate_eq hv hd u hu] at hi he
  let I := k * (u ⬝ᵥ u) / 2
  let w (ω : Ω) := Real.exp (u ⬝ᵥ (Y t ω - (t : ℝ) • ℓ) - I * t)
  have hle : ∀ᵐ ω ∂P, Real.exp (-(spectraB d v * t) + 2 * M ω) ^ (-p) ≤
      Real.exp ((p * spectraB d v - 2 * p * (lam ⬝ᵥ ℓ) - 2 * p * I) * t) * w ω ^ (-(2 * p)) := by
    filter_upwards [hY0] with ω hω
    simp only [w]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmax : lam ⬝ᵥ Y t ω ≤ M ω := by
      calc
        _ ≤ ∑ i, lam i * M ω := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hM ω i) (hlam0 i)
        _ = _ := by rw [← Finset.sum_mul, hlam1, one_mul]
    rw [dotProduct_sub, dotProduct_smul, hproj _ (hω t), hproj _ (qrDrift_mem_qrCone hd hv).2,
      smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hmax hp.le
    change _ ≤ (p * spectraB d v - 2 * p * (lam ⬝ᵥ ℓ) - 2 * p * I) * t +
      (lam ⬝ᵥ Y t ω - t * (lam ⬝ᵥ ℓ) - I * t) * -(2 * p)
    linarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((p * spectraB d v - 2 * p * (lam ⬝ᵥ ℓ) - 2 * p * I) * t) *
        w ω ^ (-(2 * p))) ∂P := lintegral_mono_ae (hle.mono fun ω h => ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (Real.exp ((p * spectraB d v - 2 * p * (lam ⬝ᵥ ℓ) - 2 * p * I) * t) *
        Real.exp (((-(2 * p)) ^ 2 - -(2 * p)) * I * t)) := by
      rw [← he, ← integral_const_mul]
      exact (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall fun ω =>
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _))).symm
    _ ≤ _ := by
      rw [← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hopt t.2)
      simp only [I]
      change _ = (-(2 * p) * (lam ⬝ᵥ ℓ) + 2 * p ^ 2 * k * (u ⬝ᵥ u) + p * spectraB d v) * t
      ring

end MatrixChaos.Spectra
