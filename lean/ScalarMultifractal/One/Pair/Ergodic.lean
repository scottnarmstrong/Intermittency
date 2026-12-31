module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.PartialSups
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Birkhoff averages converge almost everywhere (Section 14.1, Step 4)

Birkhoff's theorem for a measure preserving map of a finite measure space which need not be ergodic,
with Garsia's proof of the maximal inequality. Only the existence of the limits (in the extended reals)
is stated: this is what the comparison of the lower and the upper local dimension needs. -/

public section

open MeasureTheory Filter Topology

namespace ScalarMultifractal.One.Pair

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {θ : X → X}

private theorem measurable_birkhoffSum (hθ : Measurable θ) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum θ f n) := by
  unfold birkhoffSum
  exact Finset.measurable_fun_sum _ fun k _ ↦ hf.comp (hθ.iterate k)

private theorem integrable_birkhoffSum (hθ : MeasurePreserving θ μ μ) {f : X → ℝ} (hf : Integrable f μ)
    (n : ℕ) : Integrable (birkhoffSum θ f n) μ := by
  unfold birkhoffSum
  exact integrable_finsetSum _ fun k _ ↦ (hθ.iterate k).integrable_comp_of_integrable hf

/-- **The maximal ergodic theorem.** -/
private theorem integral_nonneg_of_exists_pos (hθ : MeasurePreserving θ μ μ) {f : X → ℝ}
    (hfm : Measurable f) (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum θ f n x) :
    0 ≤ ∫ x, f x ∂μ := by
  let S (n : ℕ) : X → ℝ := birkhoffSum θ f n
  let T (n : ℕ) (x : X) : ℝ := partialSups (fun k ↦ S k x) n
  have hTm (n : ℕ) : Measurable (T n) := by
    simp only [T, partialSups_eq_sup'_range]
    exact Finset.measurable_range_sup'' fun k _ ↦ measurable_birkhoffSum hθ.measurable hfm k
  have hT0 (n : ℕ) (x : X) : 0 ≤ T n x :=
    (birkhoffSum_zero_apply θ f x).symm.le.trans (le_partialSups_of_le (fun k ↦ S k x) (Nat.zero_le n))
  have hTi (n : ℕ) : Integrable (T n) μ := by
    refine Integrable.mono' (integrable_finsetSum (Finset.range (n + 1))
      fun k _ ↦ (integrable_birkhoffSum hθ hf k).abs) (hTm n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hT0 n x)]
    refine partialSups_le _ _ _ fun k hk ↦ (le_abs_self _).trans ?_
    exact Finset.single_le_sum (f := fun k ↦ |S k x|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hle (n : ℕ) (x : X) (hx : 0 < T n x) : T n x ≤ f x + T n (θ x) := by
    obtain ⟨k, hk, hkx⟩ := exists_partialSups_eq (fun k ↦ S k x) n
    have hkx : T n x = S k x := hkx
    cases k with
    | zero => rw [hkx] at hx; simp [S] at hx
    | succ k =>
      rw [hkx]
      change birkhoffSum θ f (k + 1) x ≤ _
      rw [birkhoffSum_succ_apply']
      exact add_le_add_right (le_partialSups_of_le (fun k ↦ S k (θ x)) (by lia)) _
  let E (n : ℕ) : Set X := {x | 0 < T n x}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hTm n)
  have key (n : ℕ) : 0 ≤ ∫ x in E n, f x ∂μ := by
    have h1 : ∫ x in E n, T n x ∂μ ≤ ∫ x in E n, f x ∂μ + ∫ x in E n, T n (θ x) ∂μ := by
      have hc : Integrable (fun x ↦ T n (θ x)) μ := hθ.integrable_comp_of_integrable (hTi n)
      rw [← integral_add hf.integrableOn hc.integrableOn]
      exact setIntegral_mono_on (hTi n).integrableOn (hf.add hc).integrableOn (hE n) fun x hx ↦ hle n x hx
    have h2 : ∫ x in E n, T n x ∂μ = ∫ x, T n x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ le_antisymm (not_lt.1 hx) (hT0 n x)
    have h3 : ∫ x in E n, T n (θ x) ∂μ ≤ ∫ x, T n (θ x) ∂μ :=
      setIntegral_le_integral (hθ.integrable_comp_of_integrable (hTi n)) (.of_forall fun x ↦ hT0 n _)
    have h4 : ∫ x, T n (θ x) ∂μ = ∫ x, T n x ∂μ := by
      rw [← integral_map hθ.measurable.aemeasurable (hTm n).aestronglyMeasurable, hθ.map_eq]
    linarith
  have hmono : Monotone E := fun m n hmn x hx ↦
    lt_of_lt_of_le hx ((partialSups (fun k ↦ S k x)).monotone hmn)
  have hlim := tendsto_setIntegral_of_monotone hE hmono (f := f) hf.integrableOn
  have huniv : ∫ x in ⋃ n, E n, f x ∂μ = ∫ x, f x ∂μ := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (h.mono fun x ⟨n, hn⟩ hx ↦ (hx ?_).elim)
    exact Set.mem_iUnion.2 ⟨n, lt_of_lt_of_le hn (le_partialSups (fun k ↦ S k x) n)⟩
  rw [← huniv]
  exact ge_of_tendsto' hlim key

/-- The points at which the upper limit of the averages is at least `b`. -/
private def upperSet (θ : X → X) (f : X → ℝ) (b : ℝ) : Set X :=
  {x | ∀ c : ℚ, (c : ℝ) < b → ∃ᶠ n : ℕ in atTop, (c : ℝ) * n < birkhoffSum θ f n x}

private theorem measurableSet_upperSet (hθ : Measurable θ) {f : X → ℝ} (hf : Measurable f) (b : ℝ) :
    MeasurableSet (upperSet θ f b) := by
  simp only [upperSet, frequently_atTop, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  refine .iInter fun c ↦ .iInter fun _ ↦ .iInter fun n ↦ .iUnion fun k ↦ .inter (.const _) ?_
  exact measurableSet_lt measurable_const (measurable_birkhoffSum hθ hf k)

omit [MeasurableSpace X] in
private theorem preimage_upperSet (f : X → ℝ) (b : ℝ) : θ ⁻¹' upperSet θ f b = upperSet θ f b := by
  have hlin (c c' : ℚ) (h : c < c') (y : ℝ) : ∀ᶠ n : ℕ in atTop, (c : ℝ) * n + y ≤ c' * n := by
    have h' : (0 : ℝ) < c' - c := by rw [sub_pos]; exact_mod_cast h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h' |>.eventually_ge_atTop y]
      with n hn
    linarith
  ext x
  constructor
  · intro h c hc
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hc
    have h3 := ((h c' h2).and_eventually (hlin c c' (by exact_mod_cast h1) (c - f x)))
    refine (tendsto_add_atTop_nat 1).frequently (h3.mono fun n hn ↦ ?_)
    rw [birkhoffSum_succ_apply']
    push_cast
    linarith [hn.1, hn.2]
  · intro h c hc
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hc
    have h3 := ((h c' h2).and_eventually ((hlin c c' (by exact_mod_cast h1) (f x - c)).and
      (eventually_ge_atTop 1)))
    refine (tendsto_sub_atTop_nat 1).frequently (h3.mono fun n hn ↦ ?_)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
    have h4 := hn.1
    have h5 := hn.2.1
    rw [birkhoffSum_succ_apply'] at h4
    push_cast at h4 h5
    simp only [Nat.add_sub_cancel]
    linarith

private theorem mul_le_integral_upperSet [IsFiniteMeasure μ] (hθ : MeasurePreserving θ μ μ) {f : X → ℝ}
    (hfm : Measurable f) (hf : Integrable f μ) (b : ℝ) {E : Set X} (hE : MeasurableSet E)
    (hEθ : θ ⁻¹' E = E) (hEb : E ⊆ upperSet θ f b) : b * μ.real E ≤ ∫ x in E, f x ∂μ := by
  have h (c : ℚ) (hc : (c : ℝ) < b) : c * μ.real E ≤ ∫ x in E, f x ∂μ := by
    have hθ' := hθ.restrict_preimage hE
    rw [hEθ] at hθ'
    have h1 := integral_nonneg_of_exists_pos hθ' (f := fun x ↦ f x - c) (hfm.sub_const _)
      (hf.integrableOn.sub (integrable_const _)) (by
        filter_upwards [ae_restrict_mem hE] with x hx
        obtain ⟨n, hn⟩ := (hEb hx c hc).exists
        refine ⟨n, ?_⟩
        have : birkhoffSum θ (fun x ↦ f x - c) n x = birkhoffSum θ f n x - c * n := by
          simp [birkhoffSum, mul_comm]
        rw [this]
        linarith)
    rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at h1
    linarith
  have hlim : Tendsto (fun c : ℝ ↦ c * μ.real E) (𝓝[<] b) (𝓝 (b * μ.real E)) :=
    ((continuous_id.mul continuous_const).tendsto b).mono_left nhdsWithin_le_nhds
  refine le_of_forall_lt fun y hy ↦ ?_
  obtain ⟨c₀, hc₀, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hlim.eventually (lt_mem_nhds hy))
  obtain ⟨c, h1, h2⟩ := exists_rat_btwn hc₀
  exact (H ⟨h1, h2⟩).trans_le (h c h2)

/-- **Birkhoff's theorem**: the averages of an integrable function along the orbits of a measure
preserving map have a limit in `EReal` almost everywhere. -/
theorem ae_exists_tendsto_birkhoff [IsFiniteMeasure μ] (hθ : MeasurePreserving θ μ μ) {f : X → ℝ}
    (hfm : Measurable f) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∃ l : EReal, Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * birkhoffSum θ f n x : ℝ) : EReal))
      atTop (𝓝 l) := by
  have hnull (a b : ℚ) (hab : a < b) : ∀ᵐ x ∂μ, ¬ (x ∈ upperSet θ f b ∧ x ∈ upperSet θ (-f) (-a)) := by
    set E := upperSet θ f b ∩ upperSet θ (-f) (-a)
    have hE : MeasurableSet E := (measurableSet_upperSet hθ.measurable hfm _).inter
      (measurableSet_upperSet hθ.measurable hfm.neg _)
    have hEθ : θ ⁻¹' E = E := by rw [Set.preimage_inter, preimage_upperSet, preimage_upperSet]
    have h1 := mul_le_integral_upperSet hθ hfm hf b hE hEθ Set.inter_subset_left
    have h2 := mul_le_integral_upperSet hθ hfm.neg hf.neg (-a) hE hEθ Set.inter_subset_right
    simp only [Pi.neg_apply, integral_neg] at h2
    have h3 : (0 : ℝ) < b - a := by rw [sub_pos]; exact_mod_cast hab
    have h4 : μ.real E = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra! h
      linarith [mul_pos h3 h]
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h4)
  filter_upwards [ae_all_iff.2 fun a : ℚ ↦ ae_all_iff.2 fun b : ℚ ↦ ae_all_iff.2 (hnull a b)] with x hx
  refine tendsto_of_no_upcrossings (s := Set.range fun q : ℚ ↦ ((q : ℝ) : EReal)) ?_ ?_
  · exact EReal.denseRange_ratCast
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨h1, h2⟩
    have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := (eventually_gt_atTop 0).mono fun n hn ↦ by exact_mod_cast hn
    refine hx a b (Rat.cast_lt.1 (EReal.coe_lt_coe_iff.1 hab)) ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · refine (h2.and_eventually hpos).mono fun n hn ↦ ?_
      have h3 := EReal.coe_lt_coe_iff.1 hn.1
      rw [lt_inv_mul_iff₀ hn.2] at h3
      nlinarith [hn.2]
    · refine (h1.and_eventually hpos).mono fun n hn ↦ ?_
      have h3 := EReal.coe_lt_coe_iff.1 hn.1
      rw [inv_mul_lt_iff₀ hn.2] at h3
      rw [birkhoffSum_neg_apply]
      nlinarith [hn.2]

end ScalarMultifractal.One.Pair
