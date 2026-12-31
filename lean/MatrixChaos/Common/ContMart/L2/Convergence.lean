module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.NNReal.Lemmas
import MatrixChaos.Common.ContMart.L2.Doob

/-! # Convergence of `L²`-bounded martingales on `ℝ≥0`

An `L²`-bounded martingale converges in `L²` and is closed by its limit; if it is a.s. continuous,
it also converges a.s. -/

public section

open MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MatrixChaos.ContMart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- Orthogonality of martingale increments: `E (M t - M s)² = E (M t)² - E (M s)²`. -/
theorem integral_sq_sub_of_martingale (hM : Martingale M 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : MemLp (M t) 2 P) :
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P = ∫ ω, M t ω ^ 2 ∂P - ∫ ω, M s ω ^ 2 ∂P := by
  have hs := memLp_two_of_martingale hM hst ht
  have hst' : Integrable (fun ω => M s ω * M t ω) P := hs.integrable_mul ht
  have h : ∫ ω, M s ω * M t ω ∂P = ∫ ω, M s ω ^ 2 ∂P := by
    rw [integral_mul_eq_of_martingale hM hst ht (hM.stronglyMeasurable s) hs]
    simp only [sq]
  have he : (fun ω => (M t ω - M s ω) ^ 2) =
      fun ω => M t ω ^ 2 - 2 * (M s ω * M t ω) + M s ω ^ 2 := by
    funext ω
    ring
  have h1 : Integrable (fun ω => M t ω ^ 2 - 2 * (M s ω * M t ω)) P :=
    ht.integrable_sq.sub (hst'.const_mul 2)
  rw [he, integral_add h1 hs.integrable_sq, integral_sub ht.integrable_sq (hst'.const_mul 2),
    integral_const_mul, h]
  ring

/-- A martingale converging in `L²` to `L` is the conditional expectation of `L`. -/
theorem condExp_ae_eq_of_martingale_tendsto_eLpNorm (hM : Martingale M 𝓕 P) {L : Ω → ℝ}
    (hL : MemLp L 2 P) (h : Tendsto (fun t => eLpNorm (M t - L) 2 P) atTop (𝓝 0)) (t : ℝ≥0) :
    P[L | 𝓕 t] =ᵐ[P] M t := by
  have hLi : Integrable L P := hL.integrable one_le_two
  have hm : AEStronglyMeasurable (P[L | 𝓕 t] - M t) P :=
    integrable_condExp.aestronglyMeasurable.sub (hM.integrable t).aestronglyMeasurable
  have hle : ∀ᶠ u in atTop, eLpNorm (P[L | 𝓕 t] - M t) 2 P ≤ eLpNorm (M u - L) 2 P := by
    filter_upwards [eventually_ge_atTop t] with u hu
    have : P[L | 𝓕 t] - M t =ᵐ[P] P[L - M u | 𝓕 t] := by
      filter_upwards [condExp_sub hLi (hM.integrable u) (𝓕 t), hM.condExp_ae_eq hu] with ω h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae this, eLpNorm_sub_comm (M u)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  have h0 : eLpNorm (P[L | 𝓕 t] - M t) 2 P = 0 := le_antisymm (ge_of_tendsto h hle) zero_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.1 hω

/-- The second moments of an `L²`-bounded martingale control its increments uniformly: there is a
function `δ → 0` with `‖M t - M s‖_{L²} ≤ δ s` for all `s ≤ t`. -/
private theorem exists_increment_bound (hM : Martingale M 𝓕 P)
    (hb : ∃ C, ∀ t, ∫ ω, M t ω ^ 2 ∂P ≤ C) (hm : ∀ t, MemLp (M t) 2 P) :
    ∃ δ : ℝ≥0 → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ s t, s ≤ t → eLpNorm (M t - M s) 2 P ≤ δ s := by
  obtain ⟨C, hC⟩ := hb
  let a (t : ℝ≥0) : ℝ := ∫ ω, M t ω ^ 2 ∂P
  have hbdd : BddAbove (Set.range a) := ⟨C, Set.forall_mem_range.2 hC⟩
  have hmono : Monotone a := fun s t hst => sub_nonneg.1 <|
    (integral_nonneg fun _ => sq_nonneg _).trans_eq (integral_sq_sub_of_martingale hM hst (hm t))
  have ha : Tendsto a atTop (𝓝 (⨆ t, a t)) := tendsto_atTop_ciSup hmono hbdd
  refine ⟨fun s => ENNReal.ofReal (((⨆ t, a t) - a s) ^ (2 : ℝ)⁻¹), ?_, fun s t hst => ?_⟩
  · have h := (ha.const_sub (⨆ t, a t)).rpow_const (p := (2 : ℝ)⁻¹) (.inr (by positivity))
    rw [sub_self, Real.zero_rpow (by norm_num)] at h
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  · rw [((hm t).sub (hm s)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) ?_
      (by positivity))
    rw [integral_sq_sub_of_martingale hM hst (hm t)]
    exact sub_le_sub_right (le_ciSup hbdd t) _

/-- An `L²`-bounded martingale (no path regularity) converges in `L²`, converges a.s. along the
integer times, and is the conditional expectation of its limit. -/
theorem exists_tendsto_eLpNorm_of_martingale_L2_bdd (hM : Martingale M 𝓕 P)
    (hb : ∃ C, ∀ t, ∫ ω, M t ω ^ 2 ∂P ≤ C) (hm : ∀ t, MemLp (M t) 2 P) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun t => eLpNorm (M t - L) 2 P) atTop (𝓝 0) ∧ ∀ t, P[L | 𝓕 t] =ᵐ[P] M t := by
  obtain ⟨δ, hδ, hinc⟩ := exists_increment_bound hM hb hm
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun n => 𝓕 n, fun _ _ h => 𝓕.mono (Nat.cast_le.2 h), fun n => 𝓕.le _⟩
  have hN : Submartingale (fun n : ℕ => M n) 𝒢 P :=
    Martingale.submartingale
      ⟨fun n => hM.stronglyMeasurable _, fun _ _ h => hM.condExp_ae_eq (Nat.cast_le.2 h)⟩
  -- a uniform `L²` bound along the integers, hence a uniform `L¹` bound
  obtain ⟨R, hR2⟩ : ∃ R : ℝ≥0, ∀ n : ℕ, eLpNorm (M n) 2 P ≤ R := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨(C ^ (2 : ℝ)⁻¹).toNNReal, fun n => ?_⟩
    rw [(hm n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) (hC n) (by positivity))
  obtain ⟨R', hR1⟩ : ∃ R' : ℝ≥0, ∀ n : ℕ, eLpNorm (M n) 1 P ≤ R' := by
    let c : ℝ≥0∞ := P Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
    have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    refine ⟨(R * c).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hc)]
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (hm n).aestronglyMeasurable).trans (mul_le_mul_left (hR2 n) c)
  let L := 𝒢.limitProcess (fun n : ℕ => M n) P
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M n ω) atTop (𝓝 (L ω)) := hN.ae_tendsto_limitProcess hR1
  have hL : MemLp L 2 P := hN.memLp_limitProcess hR2
  have hbound (t : ℝ≥0) : eLpNorm (M t - L) 2 P ≤ δ t := by
    have h := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := P) (p := 2) (f := fun n : ℕ => M t - M n)
      (fun n => ((hm t).sub (hm n)).aestronglyMeasurable) (M t - L)
      ((hm t).sub hL).aestronglyMeasurable
      (hae.mono fun ω h => tendsto_const_nhds.sub h)
    refine h.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    rw [eLpNorm_sub_comm]
    exact hinc t n hn
  have hlim : Tendsto (fun t => eLpNorm (M t - L) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => zero_le) hbound
  exact ⟨L, hL, hae, hlim, condExp_ae_eq_of_martingale_tendsto_eLpNorm hM hL hlim⟩

/-- An a.s. continuous, `L²`-bounded martingale converges a.s. as `t → ∞`. -/
private theorem ae_exists_tendsto_of_martingale_L2_bdd (hM : Martingale M 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω)
    (hb : ∃ C, ∀ t, ∫ ω, M t ω ^ 2 ∂P ≤ C) (hm : ∀ t, MemLp (M t) 2 P) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (fun t => M t ω) atTop (𝓝 l) := by
  obtain ⟨δ, hδ, hinc⟩ := exists_increment_bound hM hb hm
  let q := denseSeq ℝ≥0
  -- the squared oscillation of `M` after time `n`, over a countable dense set of times
  let Z (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ i, ‖M (n + q i) ω - M n ω‖ₑ ^ 2
  have hmeas (t : ℝ≥0) : Measurable (M t) := ((hM.stronglyMeasurable t).mono (𝓕.le _)).measurable
  have hZm (n : ℕ) : Measurable (Z n) :=
    .iSup fun i => ((hmeas _).sub (hmeas _)).enorm.pow_const 2
  have hZ (n : ℕ) : ∫⁻ ω, Z n ω ∂P ≤ 4 * δ n ^ 2 := by
    let 𝒢 : Filtration ℝ≥0 mΩ :=
      ⟨fun u => 𝓕 (n + u), fun _ _ h => 𝓕.mono (add_le_add_right h _), fun u => 𝓕.le _⟩
    let N (u : ℝ≥0) : Ω → ℝ := M (n + u) - M n
    have hN : Martingale N 𝒢 P := by
      refine ⟨fun u => (hM.stronglyMeasurable _).sub
        ((hM.stronglyMeasurable _).mono (𝓕.mono le_self_add)), fun u v huv => ?_⟩
      have hn : P[M n | 𝓕 (n + u)] = M n :=
        condExp_of_stronglyMeasurable (𝓕.le _)
          ((hM.stronglyMeasurable _).mono (𝓕.mono le_self_add)) (hM.integrable _)
      filter_upwards [condExp_sub (hM.integrable (n + v)) (hM.integrable n) (𝓕 (n + u)),
        hM.condExp_ae_eq (add_le_add_right huv (n : ℝ≥0))] with ω h1 h2
      change (P[M (n + v) - M n | 𝓕 (n + u)]) ω = M (n + u) ω - M n ω
      rw [h1, Pi.sub_apply, h2, hn]
    have hNc : ∀ᵐ ω ∂P, Continuous fun u => N u ω := by
      filter_upwards [hc] with ω hω
      exact (hω.comp (continuous_const_add _)).sub continuous_const
    have hfin (K : ℕ) :
        ∫⁻ ω, ⨆ i ∈ Finset.range K, ‖N (q i) ω‖ₑ ^ 2 ∂P ≤ 4 * δ n ^ 2 := by
      let T := (Finset.range K).sup q
      have hT : MemLp (N T) 2 P := (hm _).sub (hm _)
      refine (lintegral_mono fun ω => iSup₂_le fun i hi => ?_).trans
        ((lintegral_iSup_sq_le_of_martingale hN hNc T hT).trans (mul_le_mul_right ?_ 4))
      · exact le_iSup₂ (f := fun u (_ : u ≤ T) => ‖N u ω‖ₑ ^ 2) (q i) (Finset.le_sup hi)
      · have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero
          hT.aestronglyMeasurable
        simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h2
        rw [← h2]
        exact pow_le_pow_left₀ zero_le (hinc n (n + T) le_self_add) 2
    have hZeq (ω : Ω) : Z n ω = ⨆ K, ⨆ i ∈ Finset.range K, ‖N (q i) ω‖ₑ ^ 2 := by
      refine le_antisymm (iSup_le fun i => le_iSup_of_le (i + 1) ?_)
        (iSup_le fun K => iSup₂_le fun i _ => ?_)
      · exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range (i + 1)) => ‖N (q j) ω‖ₑ ^ 2) i
          (Finset.self_mem_range_succ i)
      · exact le_iSup (fun j => ‖N (q j) ω‖ₑ ^ 2) i
    simp_rw [hZeq]
    rw [lintegral_iSup]
    · exact iSup_le hfin
    · exact fun K => .iSup fun i => .iSup fun _ =>
        ((hmeas _).sub (hmeas _)).enorm.pow_const 2
    · exact fun K K' h ω => biSup_mono fun i hi => Finset.range_mono h hi
  have hZ0 : Tendsto (fun n => ∫⁻ ω, Z n ω ∂P) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 4 * δ n ^ 2) atTop (𝓝 (4 * 0 ^ 2)) :=
      ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.pow (hδ.comp tendsto_natCast_atTop_atTop)) (.inr ENNReal.ofNat_ne_top)
    rw [zero_pow two_ne_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hZ
  have hliminf : ∀ᵐ ω ∂P, liminf (fun n => Z n ω) atTop = 0 := by
    have h : ∫⁻ ω, liminf (fun n => Z n ω) atTop ∂P = 0 :=
      le_antisymm ((lintegral_liminf_le hZm).trans_eq hZ0.liminf_eq) zero_le
    exact (lintegral_eq_zero_iff (.liminf hZm)).1 h
  filter_upwards [hc, hliminf] with ω hω h0
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) ^ 2 :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.2 (div_pos hε three_pos)) 2
  obtain ⟨n, hn⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) (h0 ▸ hpos)).exists
  have hall (u : ℝ≥0) : dist (M (n + u) ω) (M n ω) ≤ ε / 3 := by
    have hclosed : IsClosed {u : ℝ≥0 | dist (M (n + u) ω) (M n ω) ≤ ε / 3} :=
      isClosed_le ((hω.comp (continuous_const_add _)).dist continuous_const) continuous_const
    refine (denseRange_denseSeq ℝ≥0).induction_on u hclosed fun i => ?_
    have hi : ‖M (n + q i) ω - M n ω‖ₑ ^ 2 < ENNReal.ofReal (ε / 3) ^ 2 :=
      (le_iSup (fun i => ‖M (n + q i) ω - M n ω‖ₑ ^ 2) i).trans_lt hn
    rw [ENNReal.pow_lt_pow_left_iff two_ne_zero, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff (div_pos hε three_pos)] at hi
    exact hi.le
  have hfrom (t : ℝ≥0) (ht : (n : ℝ≥0) ≤ t) : dist (M t ω) (M n ω) ≤ ε / 3 := by
    simpa only [add_tsub_cancel_of_le ht] using hall (t - n)
  refine ⟨n + 1, fun t ht => ?_⟩
  calc dist (M t ω) (M (n + 1) ω) ≤ dist (M t ω) (M n ω) + dist (M (n + 1) ω) (M n ω) :=
        dist_triangle_right _ _ _
    _ < ε := by
        have h1 := hfrom t (le_self_add.trans ht)
        have h2 := hfrom (n + 1) le_self_add
        linarith

/-- An `L²`-bounded, a.s. continuous martingale converges a.s. and in `L²`, and it is the
conditional expectation of its limit. -/
theorem exists_tendsto_of_martingale_L2_bdd (hM : Martingale M 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω)
    (hb : ∃ C, ∀ t, ∫ ω, M t ω ^ 2 ∂P ≤ C) (hm : ∀ t, MemLp (M t) 2 P) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun t => M t ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun t => eLpNorm (M t - L) 2 P) atTop (𝓝 0) ∧ ∀ t, P[L | 𝓕 t] =ᵐ[P] M t := by
  obtain ⟨L, hL, hae, hlim, hce⟩ := exists_tendsto_eLpNorm_of_martingale_L2_bdd hM hb hm
  refine ⟨L, hL, ?_, hlim, hce⟩
  filter_upwards [ae_exists_tendsto_of_martingale_L2_bdd hM hc hb hm, hae] with ω ⟨l, hl⟩ hω
  rwa [tendsto_nhds_unique (hl.comp tendsto_natCast_atTop_atTop) hω] at hl

end MatrixChaos.ContMart
