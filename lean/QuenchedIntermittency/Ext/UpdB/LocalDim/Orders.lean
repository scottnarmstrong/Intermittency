module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Orders of decay at a point (Theorem 3.17, Step 3)

The order of `f` at `0` is the lower or the upper limit of `log f(r) / log r` as `r ↓ 0`. A bound of
`f(r)^σ` by `r^{a-ε} g(cr)^θ` for every `ε > 0` compares the orders of `f` and `g`; polynomials in
`log(1/r)` are absorbed in `r^{-ε}` (`sections/11-large.tex:55`).
-/

public section

open Filter Topology
open scoped ENNReal

namespace QuenchedIntermittency

/-- For `0 < r < 1` the quotient `log f / log r` is at least `q` exactly when `f ≤ r^q`. -/
theorem qidim_le_logQuot_iff {r q : ℝ} (hr : 0 < r) (hr₁ : r < 1) (f : ℝ≥0∞) :
    (q : EReal) ≤ ENNReal.log f / (Real.log r : EReal) ↔ f ≤ ENNReal.ofReal (r ^ q) := by
  have hl : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr hr₁)
  have hl' : (0 : EReal) < ((-Real.log r : ℝ) : EReal) := by exact_mod_cast hl
  have e : ENNReal.log f / (Real.log r : EReal) = -ENNReal.log f / ((-Real.log r : ℝ) : EReal) := by
    rw [EReal.div_eq_inv_mul, EReal.div_eq_inv_mul, ← EReal.coe_inv, ← EReal.coe_inv, inv_neg,
      EReal.coe_neg, neg_mul_neg]
  have e' : ENNReal.log (ENNReal.ofReal (r ^ q)) = ((q * Real.log r : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hr q), Real.log_rpow hr]
  rw [e, EReal.le_div_iff_mul_le hl' (EReal.coe_ne_top _), ← EReal.coe_mul, EReal.le_neg,
    ← EReal.coe_neg, ← ENNReal.log_le_log_iff, e', mul_neg, neg_neg]

/-- A positive power of `r` absorbs a constant. -/
theorem qidim_const_mul_rpow_le {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ ε ≤ 1 := by
  have h : Tendsto (fun r : ℝ ↦ C * r ^ ε) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) ε (Or.inr hε.le)).tendsto.const_mul C
    rwa [Real.zero_rpow hε.ne', mul_zero] at this
  exact ((h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)).mono fun _ ↦ le_of_lt

/-- A polynomial in the depth `⌈log₃(1/r)⌉` is at most any negative power of `r`. -/
theorem qidim_polylog_le (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * (((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3) ^ k ≤ r ^ (-ε) := by
  have hδ : 0 < ε / (2 * ((k : ℝ) + 1)) := by positivity
  set δ := ε / (2 * ((k : ℝ) + 1)) with hδe
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h₁ := (isLittleO_log_rpow_atTop hδ).bound (half_pos hl3)
  have h₂ := (tendsto_rpow_atTop hδ).eventually_ge_atTop (8 : ℝ)
  have h₃ := (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop C
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [hinv.eventually (h₁.and (h₂.and h₃)), Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))]
    with r ⟨h₁, h₂, h₃⟩ hr
  have hs : 1 ≤ r⁻¹ := (one_le_inv₀ hr.1).2 hr.2.le
  have hs0 : 0 < r⁻¹ := zero_lt_one.trans_le hs
  rw [Real.norm_of_nonneg (Real.log_nonneg hs), Real.norm_of_nonneg (by positivity)] at h₁
  have hlog : Real.logb 3 r⁻¹ ≤ (r⁻¹) ^ δ / 2 := by
    rw [Real.logb, div_le_iff₀ hl3]
    linarith only [h₁]
  have hlog0 : 0 ≤ Real.logb 3 r⁻¹ := Real.logb_nonneg (by norm_num) hs
  have hj := Int.ceil_lt_add_one (Real.logb 3 r⁻¹)
  have hj0 := Int.le_ceil (Real.logb 3 r⁻¹)
  have hle : ((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3 ≤ (r⁻¹) ^ δ := by linarith only [hlog, hj, h₂]
  have hδk : δ * k ≤ ε / 2 := by
    rw [hδe, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith only [hε]
  calc C * (((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3) ^ k ≤ (r⁻¹) ^ (ε / 2) * ((r⁻¹) ^ δ) ^ k :=
        mul_le_mul h₃ (pow_le_pow_left₀ (by linarith only [hlog0, hj0]) hle k)
          (pow_nonneg (by linarith only [hlog0, hj0]) k) (by positivity)
    _ ≤ (r⁻¹) ^ (ε / 2) * (r⁻¹) ^ (ε / 2) := by
        rw [← Real.rpow_mul_natCast hs0.le]
        gcongr
    _ = r ^ (-ε) := by
        rw [← Real.rpow_add hs0, add_halves, Real.inv_rpow hr.1.le, Real.rpow_neg hr.1.le]

/-- If `f(r)^σ ≤ r^{a-ε} g(cr)^θ` for small `r`, for every `ε > 0`, then a value of the quotient of
`g` at `cr` controls the quotient of `f` at `r`. -/
private theorem qidim_quot_step {f g : ℝ → ℝ≥0∞} {a c σ θ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hθ : 0 < θ) (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f r ^ σ ≤ ENNReal.ofReal (r ^ (a - ε)) * g (c * r) ^ θ) {q q' : ℝ} (hq : q < q') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (q' : EReal) ≤ ENNReal.log (g (c * r)) / (Real.log (c * r) : EReal) →
        (((a + θ * q) / σ : ℝ) : EReal) ≤ ENNReal.log (f r) / (Real.log r : EReal) := by
  have hε : 0 < θ * (q' - q) / 2 := by have := sub_pos.2 hq; positivity
  filter_upwards [H _ hε, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)),
    Ioo_mem_nhdsGT (inv_pos.2 hc), qidim_const_mul_rpow_le (C := (c ^ q') ^ θ) hε]
    with r hr hr₁ hrc hsmall hg
  have hcr : c * r < 1 := by
    have := mul_lt_mul_of_pos_left hrc.2 hc
    rwa [mul_inv_cancel₀ hc.ne'] at this
  rw [qidim_le_logQuot_iff (mul_pos hc hr₁.1) hcr] at hg
  rw [qidim_le_logQuot_iff hr₁.1 hr₁.2, ← ENNReal.rpow_le_rpow_iff hσ,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr₁.1 _), ← Real.rpow_mul hr₁.1.le,
    div_mul_cancel₀ _ hσ.ne']
  refine hr.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hg hθ.le) _).trans ?_)
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (mul_pos hc hr₁.1) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₁.1.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc r ^ (a - θ * (q' - q) / 2) * ((c * r) ^ q') ^ θ
      = r ^ (a + θ * q) * ((c ^ q') ^ θ * r ^ (θ * (q' - q) / 2)) := by
        rw [Real.mul_rpow hc.le hr₁.1.le, Real.mul_rpow (by positivity)
          (Real.rpow_nonneg hr₁.1.le _), ← Real.rpow_mul hr₁.1.le, mul_left_comm,
          mul_left_comm (r ^ (a + θ * q)), ← Real.rpow_add hr₁.1, ← Real.rpow_add hr₁.1]
        congr 2
        ring
    _ ≤ r ^ (a + θ * q) := mul_le_of_le_one_right (Real.rpow_nonneg hr₁.1.le _) hsmall

/-- A fixed dilation preserves the small radii. -/
private theorem qidim_map_dilation {c : ℝ} (hc : 0 < c) :
    map (fun r : ℝ ↦ c * r) (𝓝[>] 0) = 𝓝[>] 0 := by
  have h := (Homeomorph.mulLeft₀ c hc.ne').isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0
  simpa [Set.image_mul_left_Ioi hc] using h

/-- Comparison of the lower orders. -/
theorem qidim_lowerOrder_le {f g : ℝ → ℝ≥0∞} {a c σ θ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hθ : 0 < θ) (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f r ^ σ ≤ ENNReal.ofReal (r ^ (a - ε)) * g (c * r) ^ θ) {q : ℝ}
    (hq : (q : EReal) < liminf (fun r ↦ ENNReal.log (g r) / (Real.log r : EReal)) (𝓝[>] 0)) :
    (((a + θ * q) / σ : ℝ) : EReal) ≤
      liminf (fun r ↦ ENNReal.log (f r) / (Real.log r : EReal)) (𝓝[>] 0) := by
  obtain ⟨q', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 hq
  have h := eventually_lt_of_lt_liminf h₂
  rw [← qidim_map_dilation hc, eventually_map] at h
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, qidim_quot_step hc hσ hθ H (EReal.coe_lt_coe_iff.1 h₁)] with r hr hs
  exact hs hr.le

/-- Comparison of the upper orders. -/
theorem qidim_upperOrder_le {f g : ℝ → ℝ≥0∞} {a c σ θ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hθ : 0 < θ) (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f r ^ σ ≤ ENNReal.ofReal (r ^ (a - ε)) * g (c * r) ^ θ) {q : ℝ}
    (hq : (q : EReal) < limsup (fun r ↦ ENNReal.log (g r) / (Real.log r : EReal)) (𝓝[>] 0)) :
    (((a + θ * q) / σ : ℝ) : EReal) ≤
      limsup (fun r ↦ ENNReal.log (f r) / (Real.log r : EReal)) (𝓝[>] 0) := by
  obtain ⟨q', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 hq
  have h := frequently_lt_of_lt_limsup (by isBoundedDefault) h₂
  rw [← qidim_map_dilation hc, frequently_map] at h
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  exact (h.and_eventually (qidim_quot_step hc hσ hθ H (EReal.coe_lt_coe_iff.1 h₁))).mono
    fun r hr ↦ hr.2 hr.1.le

/-- Two extended reals related by both strict comparisons satisfy `D = β + 2 O`. -/
theorem qidim_eq_add_two_mul {D O : EReal} {β : ℝ}
    (h₁ : ∀ q : ℝ, (q : EReal) < O → ((β + 2 * q : ℝ) : EReal) ≤ D)
    (h₂ : ∀ q : ℝ, (q : EReal) < D → (((q - β) / 2 : ℝ) : EReal) ≤ O) :
    D = (β : EReal) + 2 * O := by
  have key (q : ℝ) : (q : EReal) = (β : EReal) + 2 * (((q - β) / 2 : ℝ) : EReal) := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring
  have mono {a b : EReal} (h : a ≤ b) : (β : EReal) + 2 * a ≤ (β : EReal) + 2 * b :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))
  refine le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun q hq ↦ ?_)
    (EReal.ge_of_forall_gt_iff_ge.1 fun q hq ↦ ?_)
  · rw [key q]
    exact mono (h₂ q hq)
  · have h : (((q - β) / 2 : ℝ) : EReal) < O := by
      by_contra hO
      exact absurd ((mono (not_lt.1 hO)).trans_eq (key q).symm) (not_le.2 hq)
    have := h₁ _ h
    rwa [show β + 2 * ((q - β) / 2) = q by ring] at this

end QuenchedIntermittency
