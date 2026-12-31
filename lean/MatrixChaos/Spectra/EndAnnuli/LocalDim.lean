module

public import MatrixChaos.Spectra.EndAnnuli.Ball
public import MatrixChaos.Frozen.Defs.qrLevel
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Variational.Geometry

/-! # From annuli to balls (`12-spectra.tex:179`)

The masses of the annuli around a point which is not an atom add up to the masses of the balls, with
the same exponent if it is positive; and the level of a tilt with cost at most `d` is positive. -/

public section

open MeasureTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

theorem one_div_pow_rpow_anti (N : ℕ) {s t : ℝ} (h : s ≤ t) :
    ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ t) ≤ ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ s) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) h)

/-- A loss in the exponent absorbs a constant. -/
theorem eventually_const_mul_rpow_le {K : ℝ} {s t : ℝ} (h : s < t) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal K * ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ t) ≤
      ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ s) := by
  filter_upwards [(tendsto_nat_mul_log_three.const_mul_atTop (sub_pos.2 h)).eventually_ge_atTop
    (Real.log (max K 1))] with N hN
  rw [← ENNReal.ofReal_mul' (by positivity), one_div_pow_rpow, one_div_pow_rpow]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK : 0 < max K 1 := lt_max_of_lt_right one_pos
  calc
    _ ≤ Real.exp (Real.log (max K 1)) * Real.exp (-(t * (N * Real.log 3))) := by
      rw [Real.exp_log hK]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)

private theorem ball_subset_annuli (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    Metric.ball x (1 / 3 ^ N) ⊆ {x} ∪ ⋃ k : ℕ, {y | y - x ∈ rootAnnulus d (k + N)} := by
  intro y hy
  rcases eq_or_ne y x with rfl | hne
  · exact .inl rfl
  right
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- the last scale above the distance
  have hex : ∃ k : ℕ, 1 / 3 ^ (k + N) / 4 < ‖y - x‖ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 (show (1 / 3 : ℝ) < 1 by norm_num)
    refine ⟨k, lt_of_le_of_lt ?_ hk⟩
    rw [div_pow, one_pow]
    refine (div_le_self (by positivity) (by norm_num)).trans ?_
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k N))
  refine mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rwa [zero_add]
  · have hk := not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
    refine hk.trans_lt ?_
    rw [show k + 1 + N = k + N + 1 by omega, pow_succ, div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [show (0 : ℝ) < 3 ^ (k + N) by positivity])

private theorem tsum_scales_eq {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal ((1 / 3 ^ (k + N) : ℝ) ^ s) =
      ENNReal.ofReal (1 - (1 / 3 : ℝ) ^ s)⁻¹ * ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ s) := by
  have h0 : (0 : ℝ) < (1 / 3 : ℝ) ^ s := by positivity
  have h1 : (1 / 3 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have h (k : ℕ) : ENNReal.ofReal ((1 / 3 ^ (k + N) : ℝ) ^ s) =
      ENNReal.ofReal ((1 / 3 : ℝ) ^ s) ^ k * ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ s) := by
    rw [← ENNReal.ofReal_pow h0.le, ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_pow_comm (by norm_num), ← Real.mul_rpow (by positivity) (by positivity),
      _root_.one_div_pow, one_div_mul_one_div, pow_add]
  simp only [h]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith),
    ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]

/-- **From annuli to balls** (`12-spectra.tex:179`). -/
theorem eventually_ball_le_of_annuli {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : μ {x} = 0) {s t : ℝ} (hs : 0 < s) (ht : t < s)
    (h : ∀ᶠ N : ℕ in atTop, μ {y | y - x ∈ rootAnnulus d N} ≤ ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ s)) :
    ∀ᶠ N : ℕ in atTop, μ (Metric.ball x (1 / 3 ^ N)) ≤ ENNReal.ofReal ((1 / 3 ^ N : ℝ) ^ t) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N₀, eventually_const_mul_rpow_le
    (K := (1 - (1 / 3 : ℝ) ^ s)⁻¹) ht] with N hN hK
  calc
    _ ≤ μ {x} + ∑' k : ℕ, μ {y | y - x ∈ rootAnnulus d (k + N)} :=
      (measure_mono (ball_subset_annuli x N)).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_iUnion_le _)))
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 3 ^ (k + N) : ℝ) ^ s) := by
      rw [hx, zero_add]
      exact ENNReal.tsum_le_tsum fun k => hN₀ _ (by omega)
    _ ≤ _ := (tsum_scales_eq hs N).trans_le hK

/-- A measure with positive lower local dimensions has no atoms. -/
theorem measure_singleton_eq_zero_of_lowerLocalDim {μ : Measure (EuclideanSpace ℝ (Fin d))} {s : ℝ}
    (hs : 0 < s) (h : ∀ᵐ x ∂μ, (s : EReal) ≤ lowerLocalDim μ x) (x : EuclideanSpace ℝ (Fin d)) :
    μ {x} = 0 := by
  by_contra hne
  have hx : (s : EReal) ≤ lowerLocalDim μ x := by
    by_contra hn
    exact hne (measure_mono_null (singleton_subset_iff.2 hn) (ae_iff.1 h))
  have h1 := eventually_ballMass_le_rpow (s := s / 2)
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (half_lt_self hs)) hx)
  have h2 : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ (s / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ => ENNReal.ofReal r ^ (s / 2) :=
      (ENNReal.continuous_rpow_const).comp ENNReal.continuous_ofReal
    have := hc.tendsto 0
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (half_pos hs)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hne (le_antisymm (ge_of_tendsto h2 ?_) zero_le)
  filter_upwards [h1, self_mem_nhdsWithin] with r hr h0
  exact (measure_mono (singleton_subset_iff.2 (Metric.mem_ball_self h0))).trans hr

/-- The level of a tilt with cost at most `d` is positive. -/
theorem qrLevel_tiltPoint_pos [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv0 : 0 < v) (hv : v < 2 * d)
    {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d)
    (hI : qrRate d hd v hv0 (tiltPoint d hd v θ hθ) ≤ d) :
    0 < qrLevel d v (tiltPoint d hd v θ hθ) := by
  have he : thetaE d ∈ sumZero d := thetaE_mem_sumZero
  have hk := spectraK_pos hd hv0
  have h1 := qrRate_thetaE hd hv0
  have h2 := tiltPoint_thetaE_level hd v 0
  have h3 := thetaE_dotProduct_of_sumZero θ hθ
  rw [tiltRate_eq hv0 hd _ he] at h1
  rw [tiltRate_eq hv0 hd _ hθ] at hI
  simp only [qrLevel, tiltPoint, zero_mul, add_zero, mul_zero, sub_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h2 ⊢
  have hcs : (thetaE d ⬝ᵥ θ) ^ 2 ≤ (thetaE d ⬝ᵥ thetaE d) * (θ ⬝ᵥ θ) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (thetaE d) θ
  rw [h3] at hcs
  have hT : (2 * (spectraK d hd v * θ 0)) ^ 2 < (d + v / 2) ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (spectraK d hd v))
    have h5 : spectraK d hd v * (thetaE d ⬝ᵥ thetaE d) = v := by linarith
    have h6 := mul_le_mul_of_nonneg_left hI hv0.le
    have h7 : spectraK d hd v ^ 2 * ((thetaE d ⬝ᵥ thetaE d) * (θ ⬝ᵥ θ)) =
        spectraK d hd v * (thetaE d ⬝ᵥ thetaE d) * (spectraK d hd v * (θ ⬝ᵥ θ)) := by ring
    rw [h7, h5] at h4
    nlinarith [sq_pos_of_pos (show 0 < d - v / 2 by linarith)]
  have h8 := (abs_lt.1 (sq_lt_sq.1 hT)).2
  rw [abs_of_pos (by positivity)] at h8
  linarith

end MatrixChaos.Spectra
