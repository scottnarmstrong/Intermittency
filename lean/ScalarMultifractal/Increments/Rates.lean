module

public import ScalarMultifractal.Increments.Tonelli
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.Filter.AtTopBot.Basic
import AnomalousScaling.Prelim.HomogDet.Transport
import Mathlib.Analysis.SpecificLimits.Basic
import QuenchedIntermittency.Ext.Inc.Upper
import ScalarMultifractal.Oscillation.Window.Neighbours

/-!
# Powers of three: from the energy bounds to the oscillations and the increments

`sections/06-pressure.tex:174-178` (proof of Proposition 6.5(b)), for one continuous function `u`, one order `p` and
one exponent `a = ξ_p - p`. The upper bound `∑_I |I| (osc_I u)^p ≤ 3^{(a+ε)N}` on the cells of `□_{-1}` and the lower
bound `3^{(a-ε)N} ≤ ∑_I |I| σ_I^p` for the `L²` deviations on the enlarged cells of a part of `A_*` give both bounds,
at the exponent `a`, for the oscillations on the cells of `A_*` and for the mean increments; then for a function of
the radius which is comparable with the mean increments of the triadic scales.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- Constants and shifts of the depth are absorbed by a larger exponent. -/
theorem eventually_mul_three_rpow_le {b b' : ℝ} (h : b < b') {c : ℝ≥0∞} (hc : c ≠ ⊤) (j : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * 3 ^ (b * (N + j)) ≤ (3 : ℝ≥0∞) ^ (b' * N) := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : 1 < (3 : ℝ≥0∞) ^ (b' - b) := ENNReal.one_lt_rpow (by norm_num) (by linarith)
  have hK : c * 3 ^ (b * j) < ⊤ := ENNReal.mul_lt_top hc.lt_top (ENNReal.rpow_ne_top_of_ne_zero h3 h3').lt_top
  filter_upwards [(ENNReal.tendsto_pow_atTop_nhds_top_iff.2 h1).eventually (lt_mem_nhds hK)] with N hN
  calc c * 3 ^ (b * (N + j)) = c * 3 ^ (b * j) * 3 ^ (b * N) := by
        rw [mul_add, add_comm, ENNReal.rpow_add _ _ h3 h3', mul_assoc]
    _ ≤ (3 ^ (b' - b)) ^ N * 3 ^ (b * N) := mul_le_mul' hN.le le_rfl
    _ = _ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h3 h3']
        congr 1; ring

theorem mem_cellIndex_iff_latticePt {n k : ℤ} {y : Fin d → ℤ} : y ∈ cellIndex d n k ↔ latticePt n y ∈ cube 0 k := by
  rw [AnomalousScaling.cube_zero_eq]
  rfl

theorem oscSum_mono_cube (u : Vec d → ℝ) (p : ℝ) {k k' : ℤ} (h : k ≤ k') (n : ℤ) : oscSum u p k n ≤ oscSum u p k' n := by
  refine Finset.sum_le_sum_of_subset fun y hy ↦ ?_
  rw [Set.Finite.mem_toFinset, mem_cellIndex_iff_latticePt] at hy ⊢
  refine cube_subset_cube_of_norm ?_ hy
  rw [sub_self, norm_zero, zero_add]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) zero_le_two

/-- The deviations on enlarged cells are at most the oscillations on the cells of `A_*`. -/
private theorem sum_deviation_le_osc {u : Vec d → ℝ} (hu : Continuous u) {p : ℝ} (hp : 1 ≤ p) {n s : ℤ} (hs : n ≤ s)
    (hs2 : s + 1 ≤ -2) (S : Finset (Fin d → ℤ)) (hS : ∀ y ∈ S, cube (latticePt n y) (s + 2) ⊆ cube 0 (-2)) :
    ∑ y ∈ S, volume (cube (latticePt n y) n) * ENNReal.ofReal (normalizedL2On (cube (latticePt n y) s)
        fun x ↦ u x - volumeAverage (cube (latticePt n y) s) u) ^ p ≤ coverConst d p * oscSum u p (-2) (s + 1) := by
  refine le_trans (Finset.sum_le_sum fun y _ ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by linarith)))
    (sum_ediam_enlarged_le hu hp hs hs2 S hS)
  have h := Oscillation.Window.ofReal_cubeOscillation_le_ediam (latticePt n y) s hu.continuousOn
  have h3 : (0 : ℝ) < 3 ^ (-s) := by positivity
  rw [cubeOscillation, ENNReal.ofReal_mul h3.le] at h
  exact (ENNReal.mul_le_mul_iff_right (by simpa using h3) ENNReal.ofReal_ne_top).1 h

/-- Hölder's inequality, solved for its second factor, for powers of three. -/
private theorem three_rpow_le_of_holder {a ε θ s : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {B L : ℝ≥0∞}
    (hB : B ≤ 3 ^ ((a + ε) * s)) (h : 3 ^ ((a - ε) * s) ≤ B ^ (1 - θ) * L ^ θ) :
    (3 : ℝ≥0∞) ^ ((a - ε * (2 - θ) / θ) * s) ≤ L := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : (3 : ℝ≥0∞) ^ ((a - ε) * s) ≤ 3 ^ ((a + ε) * s * (1 - θ)) * L ^ θ := by
    rw [ENNReal.rpow_mul _ ((a + ε) * s)]
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hB (by linarith)) le_rfl)
  have h2 : (3 : ℝ≥0∞) ^ ((a - ε * (2 - θ) / θ) * s * θ) ≤ L ^ θ := by
    refine (ENNReal.mul_le_mul_iff_right (a := 3 ^ ((a + ε) * s * (1 - θ))) (ENNReal.rpow_pos (by norm_num) h3').ne'
      (ENNReal.rpow_ne_top_of_ne_zero h3 h3')).1 (le_trans (le_of_eq ?_) h1)
    rw [← ENNReal.rpow_add _ _ h3 h3']
    congr 1
    field_simp
    ring
  rw [ENNReal.rpow_mul] at h2
  exact (ENNReal.rpow_le_rpow_iff hθ).1 h2

/-- **The rates of the oscillations and of the mean increments.** -/
theorem eventually_rates {u : Vec d → ℝ} (hu : Continuous u) {p a : ℝ} (hp : 1 ≤ p)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, oscSum u p (-1) (-(N : ℤ)) ≤ 3 ^ ((a + ε) * N))
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ S : Finset (Fin d → ℤ),
      (∀ y ∈ S, cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2 + 2) ⊆ cube 0 (-2)) ∧
      3 ^ ((a - ε) * N) ≤ ∑ y ∈ S, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
        ENNReal.ofReal (normalizedL2On (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2))
          fun x ↦ u x - volumeAverage (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2)) u) ^ p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (3 ^ ((a - ε) * N) ≤ oscSum u p (-2) (-(N : ℤ)) ∧ oscSum u p (-2) (-(N : ℤ)) ≤ 3 ^ ((a + ε) * N)) ∧
      (3 ^ ((a - ε) * N) ≤ incMean u p (-(N : ℤ)) ∧ incMean u p (-(N : ℤ)) ≤ 3 ^ ((a + ε) * N)) := by
  intro ε hε
  set θ : ℝ := min 1 (p / 2)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  set K : ℝ≥0∞ := coverConst d p
  have hK : K ≠ ⊤ := coverConst_ne_top hp
  have hK0 : K ≠ 0 := by
    have h1 : (0 : ℝ≥0∞) < (2 ^ d) ^ (p - 1) := ENNReal.rpow_pos (by positivity) (by finiteness)
    exact mul_ne_zero h1.ne' (by positivity)
  have h27 : (27 : ℝ≥0∞) ^ d ≠ 0 := by positivity
  have h27' : (27 : ℝ≥0∞) ^ d ≠ ⊤ := by finiteness
  -- the bounds before the shifts of the depth
  have hosc : ∀ᶠ N : ℕ in atTop, K * 3 ^ ((a - ε) * (N + (-3 : ℝ))) ≤ K * oscSum u p (-2) (-(N : ℤ) + 3) := by
    filter_upwards [hlow (ε / 2) (by linarith), eventually_mul_three_rpow_le (show a - ε < a - ε / 2 by linarith) hK (-3),
      eventually_ge_atTop 5] with N ⟨S, hS, h⟩ h2 h5
    have h1 := sum_deviation_le_osc hu hp (show -(N : ℤ) ≤ -(N : ℤ) + 2 by omega) (by omega) S hS
    rw [show -(N : ℤ) + 2 + 1 = -(N : ℤ) + 3 by ring] at h1
    exact (h2.trans h).trans h1
  have hinc : ∀ᶠ N : ℕ in atTop, 27 ^ d * 3 ^ ((a - ε) * (N + (-4 : ℝ))) ≤ 27 ^ d * incMean u p (-(N : ℤ) + 4) := by
    set δ : ℝ := ε * θ / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    have hshift := (tendsto_sub_atTop_nat 3).eventually (hup (δ / 2) (by linarith))
    filter_upwards [hlow δ hδ0, hshift,
      eventually_mul_three_rpow_le (show a + δ / 2 < a + δ by linarith) hK (-3),
      eventually_mul_three_rpow_le (show a - ε < a - δ * (2 - θ) / θ by
        have : δ * (2 - θ) / θ = ε * (2 - θ) / 4 := by rw [hδ]; field_simp
        rw [this]; nlinarith) h27' (-4), eventually_ge_atTop 5] with N ⟨S, hS, h⟩ h2 h3 h4 h5
    have h1 := sum_deviation_le hu hp (show -(N : ℤ) ≤ -(N : ℤ) + 2 by omega) (by omega) S hS
    rw [show -(N : ℤ) + 2 + 1 = -(N : ℤ) + 3 by ring, show -(N : ℤ) + 2 + 2 = -(N : ℤ) + 4 by ring] at h1
    have hB : K * oscSum u p (-2) (-(N : ℤ) + 3) ≤ 3 ^ ((a + δ) * N) := by
      refine le_trans (mul_le_mul' le_rfl ((oscSum_mono_cube u p (show (-2 : ℤ) ≤ -1 by norm_num) _).trans ?_)) h3
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
      simpa only [neg_sub, Nat.cast_ofNat, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using h2
    exact h4.trans (three_rpow_le_of_holder hθ hθ1 hB (h.trans h1))
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hosc, (tendsto_add_atTop_nat 4).eventually hinc,
    hup ε hε, hup (ε / 2) (by linarith), eventually_mul_three_rpow_le (show a + ε / 2 < a + ε by linarith) hK 0,
    eventually_ge_atTop 2] with N h1 h2 h3 h4 h5 h6
  refine ⟨⟨?_, (oscSum_mono_cube u p (by norm_num) _).trans h3⟩, ?_, ?_⟩
  · have := (ENNReal.mul_le_mul_iff_right hK0 hK).1 h1
    rwa [show -((N + 3 : ℕ) : ℤ) + 3 = -(N : ℤ) by push_cast; ring,
      show ((N + 3 : ℕ) : ℝ) + -3 = N by push_cast; ring] at this
  · have := (ENNReal.mul_le_mul_iff_right h27 h27').1 h2
    rwa [show -((N + 4 : ℕ) : ℤ) + 4 = -(N : ℤ) by push_cast; ring,
      show ((N + 4 : ℕ) : ℝ) + -4 = N by push_cast; ring] at this
  · rw [add_zero] at h5
    exact (incMean_le hu hp (by omega)).trans ((mul_le_mul' le_rfl h4).trans h5)

/-- Real powers of a radius in a triadic shell. -/
private theorem ofReal_rpow_bounds {r : ℝ} {N : ℤ} (h1 : (3 : ℝ) ^ (-N - 1) ≤ r) (h2 : r < (3 : ℝ) ^ (-N)) (s : ℝ) :
    3 ^ (-(s * N) - |s|) ≤ ENNReal.ofReal (r ^ s) ∧ ENNReal.ofReal (r ^ s) ≤ 3 ^ (-(s * N) + |s|) := by
  have h0 : 0 < r := lt_of_lt_of_le (by positivity) h1
  have e (t : ℝ) : (3 : ℝ≥0∞) ^ t = ENNReal.ofReal (3 ^ t) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hr : r ^ s = 3 ^ (Real.logb 3 r * s) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h0]
  have l1 : -(N : ℝ) - 1 ≤ Real.logb 3 r := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) h0]; exact_mod_cast h1
  have l2 : Real.logb 3 r ≤ -(N : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) h0]; exact_mod_cast h2.le
  have key : |(Real.logb 3 r + N) * s| ≤ |s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg s) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨k1, k2⟩ := abs_le.1 key
  rw [e, e, hr]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))⟩

/-- **From triadic scales to radii**: a function `I` of the radius comparable on triadic shells with `f`, whose rate is
`a`, has the logarithmic slope `-a` at `0`. -/
theorem tendsto_log_slope_of_shells {I : Set.Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ)) → ℝ≥0∞} {f : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (hK0 : K ≠ 0) (hK : K ≠ ⊤) (j : ℕ) {a : ℝ}
    (hI : ∀ (N : ℕ) (r : Set.Ioc (0 : ℝ) ((3 : ℝ) ^ (-4 : ℤ))), (3 : ℝ) ^ (-(N : ℤ) - 1) ≤ r.1 → r.1 < (3 : ℝ) ^ (-(N : ℤ)) →
      I r ≤ K * f (-(N : ℤ) + 1) ∧ f (-(N : ℤ) - j) ≤ K * I r)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 3 ^ ((a - ε) * N) ≤ f (-(N : ℤ)) ∧ f (-(N : ℤ)) ≤ 3 ^ ((a + ε) * N)) :
    Tendsto (fun r ↦ ENNReal.log (I r) * (((Real.log r.1)⁻¹ : ℝ) : EReal)) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((-a : ℝ) : EReal)) := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine QuenchedIntermittency.Inc.qiinc_tendsto_of_power_bounds fun ε hε ↦
    QuenchedIntermittency.Inc.qiinc_eventually_of_triadic ?_
  rw [← Nat.map_cast_int_atTop, eventually_map]
  have hc (s : ℝ) : K * 3 ^ |s| ≠ ⊤ := ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_ne_zero h3 h3')
  filter_upwards [(tendsto_add_atTop_nat j).eventually (hf (ε / 2) (by linarith)),
    (tendsto_add_atTop_nat j).eventually
      (eventually_mul_three_rpow_le (show a - ε < a - ε / 2 by linarith) (hc (-a + ε)) (-j)),
    (tendsto_sub_atTop_nat 1).eventually (hf (ε / 2) (by linarith)),
    eventually_mul_three_rpow_le (show a + ε / 2 < a + ε by linarith) (hc (-a - ε)) (-1),
    eventually_ge_atTop 1] with N h1 h2 h4 h5 hN r hr hr'
  obtain ⟨hI1, hI2⟩ := hI N r hr hr'
  constructor
  · refine (ENNReal.mul_le_mul_iff_right hK0 hK).1 (le_trans ?_ (le_trans (h2.trans h1.1) ?_))
    · refine (mul_le_mul' le_rfl (ofReal_rpow_bounds hr hr' _).2).trans_eq ?_
      rw [mul_assoc, ← ENNReal.rpow_add _ _ h3 h3']
      congr 2
      push_cast
      ring
    · rwa [Nat.cast_add, neg_add, ← sub_eq_add_neg]
  · have h6 : f (-(N : ℤ) + 1) ≤ 3 ^ ((a + ε / 2) * (N + (-1 : ℝ))) := by
      have := h4.2
      rwa [Nat.cast_sub hN, Nat.cast_sub hN, Nat.cast_one, Nat.cast_one, neg_sub, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (1 : ℤ)] at this
    refine (hI1.trans (mul_le_mul' le_rfl h6)).trans ((ENNReal.mul_le_mul_iff_right (a := 3 ^ |-a - ε|)
      (ENNReal.rpow_pos (by norm_num) h3').ne' (ENNReal.rpow_ne_top_of_ne_zero h3 h3')).1 ?_)
    calc _ = K * 3 ^ |-a - ε| * 3 ^ ((a + ε / 2) * (N + (-1 : ℝ))) := by ring
      _ ≤ 3 ^ ((a + ε) * N) := h5
      _ = 3 ^ |-a - ε| * 3 ^ (-((-a - ε) * (N : ℤ)) - |-a - ε|) := by
          rw [← ENNReal.rpow_add _ _ h3 h3']
          congr 1
          push_cast
          ring
      _ ≤ _ := mul_le_mul' le_rfl (ofReal_rpow_bounds hr hr' _).1

end ScalarMultifractal.Increments
