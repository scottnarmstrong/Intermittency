module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Data.Finset.Sort

/-!
# Almost sure convergence of nonnegative continuous martingales

The integer-time martingale supplies the candidate limit. Doob's upcrossing estimate
on finite subsets of a countable dense set, together with path continuity, rules out
oscillation between the integer times.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MatrixChaos.ContMart

variable {Ω : Type*}

private noncomputable def sampledTimes (q : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  insert 0 ((Finset.range n).image q)

/-- Sort the first sampled times, then repeat the last time. -/
private noncomputable def sample (q : ℕ → ℝ≥0) (n : ℕ) : ℕ →o ℝ≥0 :=
  let S := sampledTimes q n
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hc : 0 < S.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  ⟨fun j => e ⟨min j (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩,
    fun _ _ h => e.monotone (min_le_min h le_rfl)⟩

private theorem eventually_mem_range_sample (q : ℕ → ℝ≥0) (i : ℕ) :
    ∀ᶠ n in atTop, ∃ j, sample q n j = q i := by
  filter_upwards [eventually_gt_atTop i] with n hin
  let S := sampledTimes q n
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hmem : q i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hin, rfl⟩)
  obtain ⟨j, hj⟩ : q i ∈ range e := by
    rwa [Finset.range_orderEmbOfFin]
  refine ⟨j.val, ?_⟩
  have hmin : min j.val (S.card - 1) = j.val :=
    min_eq_left (Nat.le_sub_one_of_lt j.isLt)
  change e ⟨min j.val (S.card - 1), _⟩ = q i
  simpa only [hmin, Fin.eta] using hj

/-- Arbitrarily late low and high values force any prescribed number of crossings in
all sufficiently large finite samples of the dense sequence. -/
private theorem eventually_many_upcrossings {q : ℕ → ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {a b : ℝ} (hab : a < b)
    (hlo : ∀ r, ∃ i, r < q i ∧ M (q i) ω < a)
    (hhi : ∀ r, ∃ i, r < q i ∧ b < M (q i) ω) (k : ℕ) :
    ∀ᶠ n in atTop, (k : ℝ≥0∞) ≤ upcrossings a b (M ∘ sample q n) ω := by
  -- Extend an existing count before index j by k crossings strictly after time r.
  have hstep (k : ℕ) (r : ℝ≥0) : ∀ᶠ n in atTop, ∀ j : ℕ,
      (∀ i < j, sample q n i ≤ r) → ∃ N : ℕ,
        upcrossingsBefore a b (M ∘ sample q n) j ω + k ≤
          upcrossingsBefore a b (M ∘ sample q n) N ω := by
    induction k generalizing r with
    | zero =>
      exact .of_forall fun _ j _ => ⟨j, by rw [Nat.add_zero]⟩
    | succ k ih =>
      obtain ⟨l, hrl, hl⟩ := hlo r
      obtain ⟨u, hlu, hu⟩ := hhi (q l)
      filter_upwards [eventually_mem_range_sample q l, eventually_mem_range_sample q u,
        ih (q u)] with n hln hun hn j hj
      obtain ⟨i₁, hi₁⟩ := hln
      obtain ⟨i₂, hi₂⟩ := hun
      have hj₁ : j ≤ i₁ := by
        by_contra! h
        exact hrl.not_ge (hi₁ ▸ hj i₁ h)
      have h₁₂ : i₁ ≤ i₂ := by
        by_contra! h
        exact hlu.not_ge (hi₁ ▸ hi₂ ▸ (sample q n).mono h.le)
      have hcross := upcrossingsBefore_lt_of_exists_upcrossing
        (f := M ∘ sample q n) (ω := ω) hab hj₁
        (show M (sample q n i₁) ω < a by rwa [hi₁]) h₁₂
        (show b < M (sample q n i₂) ω by rwa [hi₂])
      obtain ⟨N, hN⟩ := hn (i₂ + 1) fun i hi =>
        (sample q n).mono (Nat.le_of_lt_succ hi) |>.trans_eq hi₂
      exact ⟨N, by omega⟩
  filter_upwards [hstep k 0] with n hn
  obtain ⟨N, hN⟩ := hn 0 (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  exact (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans hN)).trans
    (le_iSup (fun j => (upcrossingsBefore a b (M ∘ sample q n) j ω : ℝ≥0∞)) N)

private theorem exists_sample_after {q : ℕ → ℝ≥0} (hq : DenseRange q)
    {s : Set ℝ≥0} (hs : IsOpen s) (h : ∃ᶠ t in atTop, t ∈ s) (r : ℝ≥0) :
    ∃ i, r < q i ∧ q i ∈ s := by
  obtain ⟨t, hrt, ht⟩ := frequently_atTop'.mp h r
  obtain ⟨_, ⟨hri, hi⟩, ⟨i, rfl⟩⟩ :=
    hq.inter_open_nonempty (Ioi r ∩ s) (isOpen_Ioi.inter hs) ⟨t, hrt, ht⟩
  exact ⟨i, hri, hi⟩

variable [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

private def sampleFiltration (τ : ℕ →o ℝ≥0) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    Filtration ℕ ‹MeasurableSpace Ω› :=
  ⟨fun n => 𝓕 (τ n), fun _ _ h => 𝓕.mono (τ.mono h), fun n => 𝓕.le (τ n)⟩

private theorem martingale_sample {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (τ : ℕ →o ℝ≥0) :
    Martingale (M ∘ τ) (sampleFiltration τ 𝓕) P :=
  ⟨fun n => hM.stronglyMeasurable (τ n), fun _ _ h => hM.condExp_ae_eq (τ.mono h)⟩

variable [IsProbabilityMeasure P]

private theorem integral_eq_initial {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (t : ℝ≥0) :
    (∫ ω, M t ω ∂P) = ∫ ω, M 0 ω ∂P := by
  simpa only [setIntegral_univ] using
    (hM.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) (s := univ) MeasurableSet.univ).symm

/-- Fatou's lemma passes the uniform Doob bound to the lower limit of the counts
on the finite sample sets. -/
private theorem ae_liminf_upcrossings_lt_top {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (h0 : ∀ t ω, 0 ≤ M t ω)
    (q : ℕ → ℝ≥0) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, liminf (fun n => upcrossings a b (M ∘ sample q n) ω) atTop < ∞ := by
  let U (n : ℕ) := upcrossings a b (M ∘ sample q n)
  have hU (n : ℕ) : Measurable (U n) :=
    (martingale_sample hM (sample q n)).stronglyAdapted.measurable_upcrossings hab
  let C := ENNReal.ofReal ((∫ ω, M 0 ω ∂P) + |a|)
  have hpos (t : ℝ≥0) :
      ∫⁻ ω, ENNReal.ofReal ((M t ω - a)⁺) ∂P ≤ C := by
    have hg : Integrable (fun ω => M t ω + |a|) P :=
      (hM.integrable t).add (integrable_const |a|)
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (M t ω + |a|) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
          (max_le (by simpa only [sub_eq_add_neg] using add_le_add_right (neg_le_abs a) (M t ω))
            (add_nonneg (h0 t ω) (abs_nonneg a)))
      _ = C := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg
          (.of_forall fun ω => add_nonneg (h0 t ω) (abs_nonneg a))]
        simp only [C, integral_add (hM.integrable t) (integrable_const |a|), integral_eq_initial hM,
          integral_const, probReal_univ, one_smul]
  have hgap : ENNReal.ofReal (b - a) ≠ 0 := by
    simpa only [ne_eq, ENNReal.ofReal_eq_zero, sub_nonpos, not_le] using hab
  have hbound (n : ℕ) : ∫⁻ ω, U n ω ∂P ≤ C / ENNReal.ofReal (b - a) := by
    apply (ENNReal.le_div_iff_mul_le (.inl hgap) (.inl ENNReal.ofReal_lt_top.ne)).2
    rw [mul_comm]
    have hm := (martingale_sample hM (sample q n)).submartingale
    exact (hm.mul_lintegral_upcrossings_le_lintegral_pos_part a b).trans
      (iSup_le fun j => hpos (sample q n j))
  refine ae_lt_top (Measurable.liminf hU) (ne_of_lt ?_)
  exact ((lintegral_liminf_le hU).trans (liminf_le_of_frequently_le'
    (Eventually.of_forall hbound).frequently)).trans_lt (ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne hgap)

/-- A nonnegative martingale with almost surely continuous paths has an integrable,
measurable, everywhere nonnegative almost sure limit at infinity. -/
theorem exists_ae_tendsto_of_martingale_nonneg {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (h0 : ∀ t ω, 0 ≤ M t ω) (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) :
    ∃ L : Ω → ℝ, Measurable L ∧ (∀ ω, 0 ≤ L ω) ∧ Integrable L P ∧
      ∀ᵐ ω ∂P, Tendsto (fun t => M t ω) atTop (𝓝 (L ω)) := by
  let τ : ℕ →o ℝ≥0 := ⟨fun n => n, fun _ _ h => Nat.cast_le.mpr h⟩
  let 𝓖 := sampleFiltration τ 𝓕
  have hd : Martingale (M ∘ τ) 𝓖 P := martingale_sample hM τ
  let C := Real.toNNReal (∫ ω, M 0 ω ∂P)
  have hb (t : ℝ≥0) : eLpNorm (M t) 1 P ≤ (C : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hM.integrable t).aestronglyMeasurable]
    simp_rw [Real.enorm_eq_ofReal (h0 t _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hM.integrable t) (.of_forall (h0 t)),
      integral_eq_initial hM]
    rfl
  have hbd (n : ℕ) : eLpNorm ((M ∘ τ) n) 1 P ≤ (C : ℝ≥0∞) := hb (τ n)
  let L₀ := 𝓖.limitProcess (M ∘ τ) P
  have hL₀ : Measurable L₀ :=
    (Filtration.stronglyMeasurable_limit_process' (f := M ∘ τ) (ℱ := 𝓖) (μ := P)).measurable
  let L : Ω → ℝ := fun ω => max (L₀ ω) 0
  have hL₀lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => M (τ n) ω) atTop (𝓝 (L₀ ω)) :=
    hd.submartingale.ae_tendsto_limitProcess hbd
  have hL₀nonneg : ∀ᵐ ω ∂P, 0 ≤ L₀ ω :=
    hL₀lim.mono fun ω hω => le_of_tendsto_of_tendsto' tendsto_const_nhds hω (fun n => h0 (τ n) ω)
  have hL₀eq : L₀ =ᵐ[P] L := hL₀nonneg.mono fun _ h => (max_eq_left h).symm
  have hLi : Integrable L P :=
    (memLp_one_iff_integrable.mp (hd.submartingale.memLp_limitProcess hbd)).congr hL₀eq
  let q := denseSeq ℝ≥0
  have hq : DenseRange q := denseRange_denseSeq ℝ≥0
  have hcross : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b →
      liminf (fun n => upcrossings (a : ℝ) (b : ℝ) (M ∘ sample q n) ω) atTop < ∞ := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    exact fun a b hab => ae_liminf_upcrossings_lt_top hM h0 q (Rat.cast_lt.mpr hab)
  refine ⟨L, hL₀.max measurable_const, fun _ => le_max_right _ _, hLi, ?_⟩
  filter_upwards [hc, hL₀lim, hL₀eq, hcross] with ω hωc hω hωeq hωcross
  rw [← hωeq]
  have hno (a b : ℚ) (hab : (a : ℝ) < (b : ℝ))
      (hlo : ∃ᶠ t in atTop, M t ω < (a : ℝ))
      (hhi : ∃ᶠ t in atTop, (b : ℝ) < M t ω) : False := by
    have hmany := eventually_many_upcrossings hab
      (exists_sample_after hq (isOpen_lt hωc continuous_const) hlo)
      (exists_sample_after hq (isOpen_lt continuous_const hωc) hhi)
    have hle (k : ℕ) : (k : ℝ≥0∞) ≤
        liminf (fun n => upcrossings (a : ℝ) (b : ℝ) (M ∘ sample q n) ω) atTop :=
      le_liminf_of_le (by isBoundedDefault) (hmany k)
    have htop := iSup_le hle
    rw [ENNReal.iSup_natCast] at htop
    exact (hωcross a b (Rat.cast_lt.mp hab)).not_ge htop
  have hτ : Tendsto τ atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨b, hxb, hb⟩ := exists_rat_btwn hx
    obtain ⟨a, hxa, hab⟩ := exists_rat_btwn hxb
    by_contra h
    exact hno a b hab ((not_eventually.mp h).mono fun _ ht => (not_lt.mp ht).trans_lt hxa)
      (hτ.frequently ((tendsto_order.1 hω).1 _ hb).frequently)
  · obtain ⟨a, ha, hax⟩ := exists_rat_btwn hx
    obtain ⟨b, hab, hbx⟩ := exists_rat_btwn hax
    by_contra h
    exact hno a b hab (hτ.frequently ((tendsto_order.1 hω).2 _ ha).frequently)
      ((not_eventually.mp h).mono fun _ ht => hbx.trans_le (not_lt.mp ht))

end MatrixChaos.ContMart
