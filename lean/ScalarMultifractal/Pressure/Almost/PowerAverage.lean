module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Exponents.Existence.Core
import IntermittentField.Exponents.Existence.Holder
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Pressure.Exponent.Dense

/-!
# Power averages over finite families, and their exponents at all orders

`powerAvg s f q = ⨍_{i ∈ s} f(i)^q` in `[0, ∞]` is the common form of the averages over cells in Theorem 3.6(b) of
*The multifractal structure*: of `|𝔹_Q ξ|` at the order `p`, and of `μ(Q)/|Q|` at the order `q`. Its logarithm is
convex in the order, so upper and lower exponential bounds at a dense set of orders give the exponent at every order
(Step 3 of the proof, `sections/06-pressure.tex:168`).
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

variable {ι : Type*}

/-- The average of `f^q` over the finite family `s`, in `[0, ∞]`. -/
@[expose] noncomputable def powerAvg (s : Finset ι) (f : ι → ℝ≥0∞) (q : ℝ) : ℝ≥0∞ :=
  (∑ i ∈ s, f i ^ q) / (s.card : ℝ≥0∞)

theorem powerAvg_mono {s : Finset ι} {f g : ι → ℝ≥0∞} (h : ∀ i ∈ s, f i ≤ g i) {q : ℝ} (hq : 0 ≤ q) :
    powerAvg s f q ≤ powerAvg s g q :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun i hi ↦ ENNReal.rpow_le_rpow (h i hi) hq) _

/-- The average over a subfamily is at most the average over the family times the ratio of the numbers of terms. -/
theorem powerAvg_le_of_subset {s t : Finset ι} (h : s ⊆ t) (hs : s.Nonempty) (f : ι → ℝ≥0∞) (q : ℝ) {c : ℝ≥0∞}
    (hc : (t.card : ℝ≥0∞) ≤ c * s.card) : powerAvg s f q ≤ c * powerAvg t f q := by
  have hs0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have ht0 : (t.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hs.mono h).card_pos.ne'
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum_of_subset h).trans ?_)
  calc _ = (t.card : ℝ≥0∞) * powerAvg t f q := by
        rw [powerAvg, ENNReal.mul_div_cancel ht0 (ENNReal.natCast_ne_top _)]
    _ ≤ c * s.card * powerAvg t f q := by gcongr
    _ = _ := by ring

/-- From `c f² ≤ g`: the average of `f^{2q}` is controlled by that of `g^q`. -/
theorem rpow_mul_powerAvg_two_mul_le {s : Finset ι} {f g : ι → ℝ≥0∞} {c : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i ∈ s, c * f i ^ (2 : ℝ) ≤ g i) : c ^ q * powerAvg s f (2 * q) ≤ powerAvg s g q := by
  rw [powerAvg, powerAvg, ← mul_div_assoc, Finset.mul_sum]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun i hi ↦ ?_) _
  rw [ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hq]
  exact ENNReal.rpow_le_rpow (h i hi) hq

/-- A power average of finite numbers, not all zero, is positive and finite. -/
theorem powerAvg_pos_lt_top {s : Finset ι} {f : ι → ℝ≥0∞} (hf : ∀ i ∈ s, f i < ⊤) (h0 : ∃ i ∈ s, f i ≠ 0) {q : ℝ}
    (hq : 0 < q) : 0 < powerAvg s f q ∧ powerAvg s f q < ⊤ := by
  obtain ⟨i, hi, hi0⟩ := h0
  have hs : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne'
  refine ⟨ENNReal.div_pos (fun h ↦ hi0 ?_) (ENNReal.natCast_ne_top _), ENNReal.div_lt_top ?_ hs⟩
  · exact (ENNReal.rpow_eq_zero_iff_of_pos hq).1 (Finset.sum_eq_zero_iff.1 h i hi)
  · exact ENNReal.sum_ne_top.2 fun i hi ↦ ENNReal.rpow_ne_top_of_nonneg hq.le (hf i hi).ne

/-- The logarithm of a power average is convex in the order `q > 0`. -/
theorem convexOn_logb_powerAvg {s : Finset ι} {f : ι → ℝ≥0∞} (hf : ∀ i ∈ s, f i < ⊤) (h0 : ∃ i ∈ s, f i ≠ 0) :
    ConvexOn ℝ (Set.Ioi 0) fun q ↦ Real.logb 3 (powerAvg s f q).toReal := by
  have key (q : ℝ) (hq : 0 < q) : powerAvg s f q =
      IntermittentField.exexistMom (Measure.dirac ()) (fun (i : s) (_ : Unit) ↦ (f i).toReal) q := by
    have hs : (0 : ℝ) < s.card := by
      obtain ⟨i, hi, -⟩ := h0
      exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
    rw [IntermittentField.exexistMom, lintegral_dirac, Fintype.card_coe, ENNReal.ofReal_div_of_pos hs,
      ENNReal.ofReal_natCast, Finset.sum_coe_sort s fun i ↦ (f i).toReal ^ q,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, powerAvg]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hq.le (hf i hi).ne)]
  refine convexOn_iff_forall_pos.2 ⟨convex_Ioi 0, fun p hp q hq a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hr : 0 < a * p + (1 - a) * q := add_pos (mul_pos ha hp) (mul_pos hb hq)
  have h := IntermittentField.exexistMom_convex (μ := Measure.dirac ()) (fun (i : s) (_ : Unit) ↦ (f i).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ aemeasurable_const) hp hq ha (by linarith)
  rw [← key _ hp, ← key _ hq, ← key _ hr] at h
  have h := IntermittentField.exexist_log_convex ha (by linarith) (powerAvg_pos_lt_top hf h0 hp)
    (powerAvg_pos_lt_top hf h0 hq) (powerAvg_pos_lt_top hf h0 hr) h
  simp only [smul_eq_mul, Real.logb]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le

/-- **All orders from a dense set of orders.** Let `N k → ∞`. If, at each order `r` of a dense subset of `(a, b)` and for
every `ε > 0`, eventually `3^{(g(r)-ε)N} ≤ ⨍ f^r ≤ 3^{(g(r)+ε)N}`, with `g` continuous on `(a, b)`, `a ≥ 0`, then the
exponent of `⨍ f^p` is `g(p)` at every `p ∈ (a, b)`. -/
theorem tendsto_log_powerAvg_of_dense {s : ℕ → Finset ι} {f : ℕ → ι → ℝ≥0∞} {N : ℕ → ℝ} {g : ℝ → ℝ} {D : Set ℝ}
    {a b : ℝ} (hN : Tendsto N atTop atTop) (hf : ∀ k, ∀ i ∈ s k, f k i < ⊤) (hD : Dense D) (ha : 0 ≤ a)
    (hg : ContinuousOn g (Set.Ioo a b))
    (hup : ∀ r ∈ D ∩ Set.Ioo a b, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, powerAvg (s k) (f k) r ≤ ENNReal.ofReal ((3 : ℝ) ^ ((g r + ε) * N k)))
    (hlow : ∀ r ∈ D ∩ Set.Ioo a b, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ENNReal.ofReal ((3 : ℝ) ^ ((g r - ε) * N k)) ≤ powerAvg (s k) (f k) r)
    {p : ℝ} (hp : p ∈ Set.Ioo a b) :
    Tendsto (fun k ↦ ENNReal.log (powerAvg (s k) (f k) p) * (((N k * Real.log 3)⁻¹ : ℝ) : EReal)) atTop
      (𝓝 (g p : EReal)) := by
  -- positivity at one order gives positivity at all orders
  have h0 : ∀ᶠ k in atTop, 0 < N k ∧ ∃ i ∈ s k, f k i ≠ 0 := by
    obtain ⟨r, hr, hr'⟩ := hD.exists_between (hp.1.trans hp.2)
    filter_upwards [hlow r ⟨hr, hr'⟩ 1 one_pos, hN.eventually_gt_atTop 0] with k hk hNk
    refine ⟨hNk, ?_⟩
    by_contra! h
    have h1 : powerAvg (s k) (f k) r = 0 := by
      rw [powerAvg, Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, ENNReal.zero_rpow_of_pos (ha.trans_lt hr'.1)],
        ENNReal.zero_div]
    exact (ENNReal.ofReal_pos.2 (by positivity)).not_ge (hk.trans_eq h1)
  let F (k : ℕ) (q : ℝ) : ℝ := Real.logb 3 (powerAvg (s k) (f k) q).toReal / N k
  have hF : ∀ᶠ k in atTop, ConvexOn ℝ (Set.Ioo a b) (F k) := by
    filter_upwards [h0] with k ⟨hNk, hk⟩
    have h := (convexOn_logb_powerAvg (hf k) hk).smul (inv_nonneg.2 hNk.le)
    refine (h.subset (fun x hx ↦ ha.trans_lt hx.1) (convex_Ioo a b)).congr fun q _ ↦ ?_
    simp only [F, smul_eq_mul, div_eq_inv_mul]
  have hle (r) (hr : r ∈ D ∩ Set.Ioo a b) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, F k r ≤ g r + ε := by
    filter_upwards [h0, hup r hr ε hε] with k ⟨hNk, hk⟩ h
    have hpos := powerAvg_pos_lt_top (hf k) hk (ha.trans_lt hr.2.1)
    rw [div_le_iff₀ hNk, Real.logb_le_iff_le_rpow (by norm_num) (ENNReal.toReal_pos hpos.1.ne' hpos.2.ne)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hge (r) (hr : r ∈ D ∩ Set.Ioo a b) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, g r - ε ≤ F k r := by
    filter_upwards [h0, hlow r hr ε hε] with k ⟨hNk, hk⟩ h
    have hpos := powerAvg_pos_lt_top (hf k) hk (ha.trans_lt hr.2.1)
    rw [le_div_iff₀ hNk, Real.le_logb_iff_rpow_le (by norm_num) (ENNReal.toReal_pos hpos.1.ne' hpos.2.ne)]
    exact (ENNReal.ofReal_le_iff_le_toReal hpos.2.ne).1 h
  have hlim : Tendsto (fun k ↦ F k p) atTop (𝓝 (g p)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Exponent.eventually_le_of_dense hD hF hg hle isCompact_singleton (Set.singleton_subset_iff.2 hp)
      (half_pos hε), Exponent.eventually_ge_of_dense hD hF hg (fun r hr ↦ ⟨_, hle r hr 1 one_pos⟩) hge
      isCompact_singleton (Set.singleton_subset_iff.2 hp) (half_pos hε)] with k h1 h2
    have h1 := h1 p rfl
    have h2 := h2 p rfl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ((continuous_coe_real_ereal.tendsto _).comp hlim).congr' ?_
  filter_upwards [h0] with k ⟨_, hk⟩
  have hpos := powerAvg_pos_lt_top (hf k) hk (ha.trans_lt hp.1)
  exact (QuenchedIntermittency.Common.qicommon_logRate_eq hpos.1 hpos.2 _).symm

end ScalarMultifractal.Pressure.Almost
