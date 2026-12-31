module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Counting observers through witnesses at independent sites

Source: `sections/14b-one.tex:405-436` and `:462-467`. The counts of Steps 3 and 4 of the proof of the
differentiability at order one all have one form: an index `k` of a finite set is counted only if an
event `B k i` holds at some site `i ∈ ℤ`, the probability of `B k i` is exponentially small in the
distance from `i` to the position of `k`, and the sites of one residue class modulo `R` are
independent. If the farthest index counted by the site `i` is at distance `D`, then `i` counts at most
`2 D + 1` indices; this gives an exponential moment of the count of one site. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The exponential moment of the number of indices counted by the site `i`, pointwise. -/
private theorem ofReal_exp_card_le {κ : Type*} (K : Finset κ) {pos : κ → ℤ}
    (hpos : Set.InjOn pos K) (i : ℤ) (P : κ → Prop) [DecidablePred P] {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (Real.exp (θ * (K.filter P).card)) ≤
      1 + ∑ k ∈ K, if P k then ENNReal.ofReal (Real.exp (θ * (2 * |pos k - i| + 1 : ℤ))) else 0 := by
  classical
  rcases (K.filter P).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ (fun k ↦ |pos k - i|) h
  have hcard : ((K.filter P).card : ℤ) ≤ 2 * |pos k₀ - i| + 1 := by
    have h1 : (K.filter P).card ≤ (Finset.Icc (i - |pos k₀ - i|) (i + |pos k₀ - i|)).card := by
      refine Finset.card_le_card_of_injOn pos (fun k hk ↦ ?_)
        (hpos.mono fun k hk ↦ (Finset.mem_filter.1 hk).1)
      have := abs_le.1 (hmax k hk)
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by lia, by lia⟩)
    rw [Int.card_Icc] at h1
    have := abs_nonneg (pos k₀ - i)
    lia
  obtain ⟨hkK, hkP⟩ := Finset.mem_filter.1 hk₀
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hkK)
  rw [ite_eq_left hkP]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hcard) hθ))

/-- A geometric series in the distance to an integer. -/
private theorem sum_pow_natAbs_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) (p : ℤ) (F : Finset ℤ) :
    ∑ i ∈ F, u ^ (p - i).natAbs ≤ 4 := by
  have h1 : HasSum (fun n : ℕ ↦ u ^ ((n : ℤ)).natAbs) (1 - u)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hu (by linarith)
  have h2 : HasSum (fun n : ℕ ↦ u ^ (-((n : ℤ) + 1)).natAbs) ((1 - u)⁻¹ * u) := by
    have h := (hasSum_geometric_of_lt_one hu (by linarith)).mul_right u
    refine h.congr_fun fun n ↦ ?_
    rw [← pow_succ]
    congr 1
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ ↦ u ^ j.natAbs) h1 h2
  have h4 : ∑ i ∈ F, u ^ (p - i).natAbs = ∑ j ∈ F.image (p - ·), u ^ j.natAbs := by
    rw [Finset.sum_image fun a _ b _ h ↦ by simpa using h]
  rw [h4]
  refine (sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hu _) h3).trans ?_
  have h5 : (1 - u)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  nlinarith

/-- **The count of the indices with a witness.** Let the sites of each residue class modulo `R` be
independent, let `B k i` be an event of the site `i`, and let its probability be at most
`C exp(-G (1 + |pos k - i|))`, for an injective `pos`. If `4 C exp(-(G - 2 R θ)) ≤ 1`, then at least `n` of
the indices of `K` have a witness with probability at most `exp(#K - θ n)`. -/
theorem measure_card_witness_le {Ω κ : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Finset κ) {pos : κ → ℤ} (hpos : Set.InjOn pos K)
    (𝓢 : ℤ → MeasurableSpace Ω) (h𝓢 : ∀ i, 𝓢 i ≤ mΩ)
    {R : ℕ} (hR : 0 < R)
    (hind : ∀ c : ℤ, iIndep (fun n : ℤ ↦ 𝓢 (n * R + c)) μ) (B : κ → ℤ → Set Ω)
    (hB : ∀ k ∈ K, ∀ i, MeasurableSet[𝓢 i] (B k i)) {C G θ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ)
    (hG : 4 * C * Real.exp (-(G - 2 * R * θ)) ≤ 1)
    (hp : ∀ k ∈ K, ∀ i, μ (B k i) ≤ ENNReal.ofReal (C * Real.exp (-(G * (1 + |pos k - i| : ℤ)))))
    [∀ ω, DecidablePred fun k ↦ ∃ i, ω ∈ B k i] (n : ℝ) :
    μ {ω | n ≤ (K.filter fun k ↦ ∃ i, ω ∈ B k i).card} ≤ ENNReal.ofReal (Real.exp (K.card - θ * n)) := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set u := Real.exp (-(G - 2 * R * θ)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 / 4 := by nlinarith
  -- the number of indices counted by one site
  let N (i : ℤ) (ω : Ω) : ℕ := (K.filter fun k ↦ ω ∈ B k i).card
  let e (i : ℤ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (R * θ * N i ω))
  have hNm (i : ℤ) : Measurable[𝓢 i] (N i) := by
    let : MeasurableSpace Ω := 𝓢 i
    have : N i = fun ω ↦ ∑ k ∈ K, if ω ∈ B k i then 1 else 0 :=
      funext fun ω ↦ Finset.card_filter _ _
    rw [this]
    exact Finset.measurable_sum _ fun k hk ↦
      Measurable.ite (hB k hk i) measurable_const measurable_const
  have hem (i : ℤ) : Measurable[𝓢 i] (e i) :=
    (measurable_from_top (f := fun m : ℕ ↦ ENNReal.ofReal (Real.exp (R * θ * m)))).comp (hNm i)
  have he1 (i : ℤ) : ∫⁻ ω, e i ω ∂μ ≤
      1 + ∑ k ∈ K, ENNReal.ofReal (C * (u * u ^ (pos k - i).natAbs)) := by
    have h1 (ω : Ω) : e i ω ≤ 1 + ∑ k ∈ K, (B k i).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (R * θ * (2 * |pos k - i| + 1 : ℤ)))) ω := by
      refine (ofReal_exp_card_le K hpos i (fun k ↦ ω ∈ B k i) (by positivity)).trans (le_of_eq ?_)
      simp only [Set.indicator_apply]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun k hk ↦ measurable_const.indicator (h𝓢 i _ (hB k hk i))]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [lintegral_indicator_const (h𝓢 i _ (hB k hk i))]
    refine (mul_le_mul_right (hp k hk i) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [hu, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (((pos k - i).natAbs : ℕ) : ℝ) = ((|pos k - i| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs]; simp
    rw [h2]
    push_cast
    nlinarith
  -- one residue class
  have hclass (c : ℤ) (S : Finset ℤ) :
      ∫⁻ ω, ∏ m ∈ S, e (m * R + c) ω ∂μ ≤ ENNReal.ofReal (Real.exp K.card) := by
    have hif : iIndepFun (fun (m : ℤ) (ω : Ω) ↦ e (m * R + c) ω) μ :=
      iIndep_of_iIndep_of_le (hind c) fun m ↦ (hem _).comap_le
    have h1 : ∫⁻ ω, ∏ m ∈ S, e (m * R + c) ω ∂μ = ∏ m ∈ S, ∫⁻ ω, e (m * R + c) ω ∂μ := by
      have := lintegral_prod_eq_prod_lintegral_of_indepFun S (fun m ω ↦ e (m * R + c) ω) hif
        fun m ↦ (hem _).mono (h𝓢 _) le_rfl
      simpa using this
    rw [h1]
    have h2 (m : ℤ) : ∫⁻ ω, e (m * R + c) ω ∂μ ≤ ENNReal.ofReal
        (Real.exp (∑ k ∈ K, C * (u * u ^ (pos k - (m * R + c)).natAbs))) := by
      refine (he1 _).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (Finset.prod_le_prod fun m _ ↦ h2 m).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun m _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_comm]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ ?_).trans (by simp)
    have h3 : ∑ m ∈ S, u ^ (pos k - (m * R + c)).natAbs =
        ∑ i ∈ S.image (fun m ↦ m * R + c), u ^ (pos k - i).natAbs := by
      rw [Finset.sum_image fun a _ b _ h ↦ by simpa [hR.ne'] using h]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h3]
    have h4 := sum_pow_natAbs_le hu0.le hu1 (pos k) (S.image fun m ↦ m * R + c)
    have h5 : C * (u * ∑ i ∈ S.image (fun m ↦ m * R + c), u ^ (pos k - i).natAbs) ≤ C * (u * 4) := by
      gcongr
    linarith
  -- finitely many sites
  let A (S : Finset ℤ) (ω : Ω) : ℕ :=
    (K.filter fun k ↦ ∃ c ∈ Finset.range R, ∃ m ∈ S, ω ∈ B k (m * R + (c : ℤ))).card
  have hA (S : Finset ℤ) : μ {ω | n ≤ A S ω} ≤ ENNReal.ofReal (Real.exp (K.card - θ * n)) := by
    let f (c : ℕ) (ω : Ω) : ℝ≥0∞ := ∏ m ∈ S, e (m * R + (c : ℤ)) ω
    have hfm (c : ℕ) : Measurable (f c) :=
      Finset.measurable_prod _ fun m _ ↦ (hem _).mono (h𝓢 _) le_rfl
    have hpt (ω : Ω) (hω : n ≤ A S ω) : ENNReal.ofReal (Real.exp (θ * n)) ≤
        ENNReal.ofReal (1 / R) * ∑ c ∈ Finset.range R, f c ω := by
      have h1 : A S ω ≤ ∑ c ∈ Finset.range R, ∑ m ∈ S, N (m * R + (c : ℤ)) ω := by
        refine (Finset.card_le_card (t := (Finset.range R).biUnion fun c ↦ S.biUnion fun m ↦
          K.filter fun k ↦ ω ∈ B k (m * R + (c : ℤ))) fun k hk ↦ ?_).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ Finset.card_biUnion_le))
        obtain ⟨hk, c, hc, m, hm, h⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_filter.2 ⟨hk, h⟩⟩⟩
      have h2 (c : ℕ) : f c ω =
          ENNReal.ofReal (Real.exp (R * θ * ∑ m ∈ S, (N (m * R + (c : ℤ)) ω : ℝ))) := by
        rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      simp only [h2]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := convexOn_exp.map_sum_le (t := Finset.range R) (w := fun _ ↦ (1 / R : ℝ))
        (p := fun c ↦ R * θ * ∑ m ∈ S, (N (m * R + (c : ℤ)) ω : ℝ)) (fun _ _ ↦ by positivity)
        (by simp [hR0.ne']) (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul, ← Finset.mul_sum] at h3
      refine le_trans (Real.exp_le_exp.2 ?_) h3
      have h4 : (A S ω : ℝ) ≤ ∑ c ∈ Finset.range R, ∑ m ∈ S, (N (m * R + (c : ℤ)) ω : ℝ) := by
        exact_mod_cast h1
      refine (mul_le_mul_of_nonneg_left (hω.trans h4) hθ).trans_eq ?_
      field_simp
    have h1 : ENNReal.ofReal (Real.exp (θ * n)) * μ {ω | n ≤ A S ω} ≤
        ENNReal.ofReal (Real.exp K.card) := by
      have h2 := mul_meas_ge_le_lintegral (μ := μ)
        (f := fun ω ↦ ENNReal.ofReal (1 / R) * ∑ c ∈ Finset.range R, f c ω)
        (measurable_const.mul (Finset.measurable_sum _ fun c _ ↦ hfm c))
        (ENNReal.ofReal (Real.exp (θ * n)))
      refine (mul_le_mul_right (measure_mono fun ω hω ↦ hpt ω hω) _).trans (h2.trans ?_)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ ↦ hfm c),
        lintegral_finsetSum _ fun c _ ↦ hfm c]
      refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun (c : ℕ) _ ↦ hclass c S) _).trans ?_
      rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc, show ((R : ℕ) : ℝ≥0∞) = ENNReal.ofReal R by simp,
        ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hR0.ne', ENNReal.ofReal_one, one_mul]
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    refine (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ENNReal.ofReal_ne_top)).2
      (by rwa [mul_comm])
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  -- all the sites
  let S (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hmono : Monotone fun N ↦ {ω | n ≤ A (S N) ω} := by
    intro a b hab ω (hω : n ≤ A (S a) ω)
    refine hω.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
    refine Finset.monotone_filter_right _ fun k _ ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, m, ?_, h⟩
    have := Finset.mem_Icc.1 hm
    exact Finset.mem_Icc.2 ⟨by lia, by lia⟩
  refine (measure_mono (t := ⋃ N, {ω | n ≤ A (S N) ω}) fun ω hω ↦ ?_).trans ?_
  · choose! i hi using fun k (hk : ∃ i, ω ∈ B k i) ↦ hk
    refine Set.mem_iUnion.2 ⟨∑ k ∈ K, (i k / R).natAbs, le_trans (Set.mem_ofPred_eq ▸ hω) ?_⟩
    refine Nat.cast_le.2 (Finset.card_le_card fun k hk ↦ ?_)
    obtain ⟨hkK, hk⟩ := Finset.mem_filter.1 hk
    have h0 := Int.emod_nonneg (i k) (Int.natCast_pos.2 hR).ne'
    have h1 := Int.emod_lt_of_pos (i k) (Int.natCast_pos.2 hR)
    refine Finset.mem_filter.2 ⟨hkK, (i k % R).toNat, Finset.mem_range.2 ?_, i k / R, ?_, ?_⟩
    · exact (Int.toNat_lt h0).2 h1
    · have h2 := Finset.single_le_sum (f := fun k ↦ (i k / R).natAbs) (fun _ _ ↦ Nat.zero_le _) hkK
      refine Finset.mem_Icc.2 (abs_le.1 ?_)
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h2
    · rw [Int.toNat_of_nonneg h0, Int.ediv_mul_add_emod]
      exact hi k hk
  · rw [hmono.measure_iUnion]
    exact iSup_le fun N ↦ hA _

/-- **The count of the observers with a witness.** The observer `j` is at `pos j` and looks at the sites from
the scales `k ∈ A j`; the event `B j k i` has probability at most `C exp(-G (1 + |k - i|))` and is empty
unless the site `i` is at least as far from `k` as from `pos j`. -/
theorem measure_card_observer_le {Ω κ : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Finset κ) {pos : κ → ℤ} (hpos : Set.InjOn pos K)
    (𝓢 : ℤ → MeasurableSpace Ω) (h𝓢 : ∀ i, 𝓢 i ≤ mΩ) {R : ℕ} (hR : 0 < R)
    (hind : ∀ c : ℤ, iIndep (fun n : ℤ ↦ 𝓢 (n * R + c)) μ) (A : κ → Set ℤ)
    (B : κ → ℤ → ℤ → Set Ω) (hB : ∀ j ∈ K, ∀ k ∈ A j, ∀ i, MeasurableSet[𝓢 i] (B j k i))
    {C G : ℝ} (hC : 1 ≤ C) (hG : 16 * C * Real.exp (-(G / 4)) ≤ 1)
    (hp : ∀ j ∈ K, ∀ k ∈ A j, ∀ i, (B j k i).Nonempty → |pos j - i| ≤ |k - i| ∧
      μ (B j k i) ≤ ENNReal.ofReal (C * Real.exp (-(G * (1 + |k - i| : ℤ)))))
    [∀ ω, DecidablePred fun j ↦ ∃ k ∈ A j, ∃ i, ω ∈ B j k i] (n : ℝ) :
    μ {ω | n ≤ (K.filter fun j ↦ ∃ k ∈ A j, ∃ i, ω ∈ B j k i).card} ≤
      ENNReal.ofReal (Real.exp (K.card - G / (8 * R) * n)) := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hG0 : 0 < G := by
    by_contra! h
    have := Real.one_le_exp (show 0 ≤ -(G / 4) by linarith)
    nlinarith
  set u := Real.exp (-(G / 2)) with hu
  have hu1 : u ≤ 1 / 4 := by
    have h1 : u ≤ Real.exp (-(G / 4)) := Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.exp_pos (-(G / 4))]
  have h := measure_card_witness_le μ K hpos 𝓢 h𝓢 hR hind (fun j i ↦ ⋃ k ∈ A j, B j k i)
    (fun j hj i ↦ @MeasurableSet.biUnion _ _ (𝓢 i) _ _ (A j).to_countable fun k hk ↦ hB j hj k hk i)
    (C := 4 * C) (G := G / 2) (θ := G / (8 * R)) (by linarith) (by positivity) (by
      rw [show G / 2 - 2 * R * (G / (8 * R)) = G / 4 by field_simp; ring]; linarith) ?_ n
  · refine (measure_mono fun ω hω ↦ ?_).trans h
    refine le_trans (Set.mem_ofPred_eq ▸ hω) (Nat.cast_le.2 (Finset.card_le_card ?_))
    refine Finset.monotone_filter_right _ fun j _ ⟨k, hk, i, hi⟩ ↦ ⟨i, Set.mem_iUnion₂.2 ⟨k, hk, hi⟩⟩
  intro j hj i
  have h1 (k : ℤ) : μ (⋃ _ : k ∈ A j, B j k i) ≤ ENNReal.ofReal
      (C * Real.exp (-(G / 2 * (1 + |pos j - i| : ℤ))) * u ^ (i - k).natAbs) := by
    by_cases hk : k ∈ A j
    swap
    · simp [hk]
    rcases (B j k i).eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨h2, h3⟩ := hp j hj k hk i he
    refine (measure_mono (Set.iUnion_subset fun _ ↦ subset_rfl)).trans (h3.trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc, hu, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    have h4 : (((i - k).natAbs : ℕ) : ℝ) = ((|k - i| : ℤ) : ℝ) := by
      rw [abs_sub_comm, ← Int.natCast_natAbs]; simp
    have h5 : ((|pos j - i| : ℤ) : ℝ) ≤ ((|k - i| : ℤ) : ℝ) := Int.cast_le.2 h2
    rw [h4]
    push_cast at h5 ⊢
    nlinarith
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := sum_pow_natAbs_le (Real.exp_pos _).le hu1 i F
  calc _ ≤ C * Real.exp (-(G / 2 * (1 + |pos j - i| : ℤ))) * 4 := by gcongr
    _ = _ := by ring

end ScalarMultifractal.One.Diff.Core
