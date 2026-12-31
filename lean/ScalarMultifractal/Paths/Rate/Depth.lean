module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rates in the depth

Powers of the depth `N` are absorbed by `3^{δN}`, exponentials of `N` by `exp(c 9^{δN})`, and the limit of
`log₃ S(N) / N` along `N = k + 2` gives two-sided bounds for all large integers `N`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

/-- `C (1+N)^a 3^{-δN} → 0`. -/
theorem tendsto_const_mul_rpow_mul_three_rpow_neg (C a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℝ ↦ C * (1 + N) ^ a * (3 : ℝ) ^ (-(δ * N))) atTop (𝓝 0) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a _ (mul_pos hδ hl)).comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (C * (3 : ℝ) ^ δ)
  rw [mul_zero] at h
  refine h.congr fun N ↦ ?_
  have e : Real.exp (-(δ * Real.log 3) * (1 + N)) = (3 : ℝ) ^ (-δ) * (3 : ℝ) ^ (-(δ * N)) := by
    rw [← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have e' : (3 : ℝ) ^ δ * (3 : ℝ) ^ (-δ) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  simp only [Function.comp_apply, id_eq]
  rw [e]
  linear_combination C * (1 + N) ^ a * (3 : ℝ) ^ (-(δ * N)) * e'

/-- `C 3^{pN} exp(-c 9^{δN}) → 0`. -/
theorem tendsto_const_mul_three_rpow_mul_exp_neg (C p : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun N : ℝ ↦ C * (3 : ℝ) ^ (p * N) * Real.exp (-(c * (9 : ℝ) ^ (δ * N)))) atTop (𝓝 0) := by
  have hy : Tendsto (fun N : ℝ ↦ (9 : ℝ) ^ (δ * N)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 9 (by norm_num)).comp (tendsto_id.const_mul_atTop hδ)
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / (2 * δ)) c hc).comp hy).const_mul C
  rw [mul_zero] at h
  refine h.congr fun N ↦ ?_
  have e : ((9 : ℝ) ^ (δ * N)) ^ (p / (2 * δ)) = (3 : ℝ) ^ (p * N) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  simp only [Function.comp_apply]
  rw [e, neg_mul, mul_assoc]

/-- **Two-sided bounds from the logarithmic rate.** -/
theorem exists_forall_rate_bounds {S : ∀ N : ℤ, 2 ≤ N → ℝ≥0∞} {x y z : ℝ} (hy : 0 < y) (hyx : y < x) (hxz : x < z)
    (hS : ∀ N hN, S N hN < ⊤)
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (S (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) :
    ∃ N₀ : ℤ, ∀ N hN, N₀ ≤ N →
      ENNReal.ofReal ((3 : ℝ) ^ (y * N)) ≤ S N hN ∧ S N hN ≤ ENNReal.ofReal ((3 : ℝ) ^ (z * N)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (Ioo_mem_nhds hyx hxz))
  refine ⟨K + 2, fun N hN hKN ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 2 := ⟨(N - 2).toNat, by omega⟩
  obtain ⟨h1, h2⟩ := hK k (by omega)
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [lt_div_iff₀ hk] at h1
  rw [div_lt_iff₀ hk] at h2
  have h0 : 0 < (S (k + 2) hN).toReal := by
    refine ENNReal.toReal_nonneg.lt_of_ne fun h0 ↦ ?_
    rw [← h0, Real.logb_zero] at h1
    exact absurd h1 (not_lt.2 (by positivity))
  push_cast
  constructor
  · exact ENNReal.ofReal_le_of_le_toReal ((Real.le_logb_iff_rpow_le (by norm_num) h0).1 h1.le)
  · rw [← ENNReal.ofReal_toReal (hS _ hN).ne]
    exact ENNReal.ofReal_le_ofReal ((Real.logb_le_iff_le_rpow (by norm_num) h0).1 h2.le)

end ScalarMultifractal.Paths.Rate
