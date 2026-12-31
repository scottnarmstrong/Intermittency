module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic
import QuenchedIntermittency.Gauss.Field.Basis
import QuenchedIntermittency.Gauss.Split.Split
import QuenchedIntermittency.Flat.Atomless.Null

/-! # Zero sets of line-analytic functions under Gaussian measures (`07-flat.tex:89-94`, Lemma 9.4)

Let `μ` be a centred Gaussian Borel probability measure on a separable real Banach space `E` and
`f : E → ℝ` continuous and real-analytic along every line, with `f b ≠ 0` at a point `b` of the
support of `μ`.  Then `μ {f = 0} = 0` (`qigaussB_null`).

The paper cites BM13, Corollary 2.  Here instead: by the finite Cameron–Martin splitting
`X = Σ_{i<n} ξ_i h_i + X'_n` and the lemma on products of atomless laws applied on each fibre,
`μ {f = 0} ≤ μ (B_n)`, where `B_n = {x | f = 0 on x + span (h_i)_{i<n}}`.  The sets `B_n`
decrease, and `⋂ B_n` does not meet the closed span `H̄` of the `h_i`, which has full measure and
contains `b`. -/

public section

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace

namespace QuenchedIntermittency.Gauss

/-- **Gaussian measures (Lemma 9.4).** If `μ` is a centred Gaussian Borel probability measure on a
separable real Banach space `E`, and `f : E → ℝ` is continuous, real-analytic along every line, and
nonzero at some point of the support of `μ`, then `μ {f = 0} = 0`. -/
theorem qigaussB_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (hμ : ∫ x, x ∂μ = 0) (f : E → ℝ) (hf : Continuous f)
    (hline : ∀ x v : E, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (x + t • v)) univ)
    (b : E) (hb : b ∈ μ.support) (hfb : f b ≠ 0) : μ {x | f x = 0} = 0 := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨N, ℓ, h, hon, hN, hh, hfull⟩ := qigfield_exists_basis μ
  have hh0 (i : ℕ) (hi : N ≤ i) : h i = 0 := by simp [hh i, hN i hi]
  -- `B n`: the points `x` such that `f` vanishes on `x + span (h_i)_{i<n}`
  let B : ℕ → Set E := fun n => {x | ∀ t : Fin n → ℝ, f (x + ∑ i, t i • h i) = 0}
  have hBc (n : ℕ) : IsClosed (B n) := by
    simp only [B, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const
  -- the fibrewise step
  have hle (n : ℕ) (hn : (n : ℕ∞) ≤ N) : μ {x | f x = 0} ≤ μ (B n) := by
    have hlt (i : ℕ) (hi : i < n) : (i : ℕ∞) < N := (Nat.cast_lt.2 hi).trans_le hn
    have hsplit := qigaussA_split (n := n) (μ := μ) (ℓ := ℓ) (h := h) hμ
      (fun i j hi hj => hon i j (hlt i hi) (hlt j hj)) (fun i _ => hh i)
    have hBP : B n = qigaussA_proj n ℓ h ⁻¹' B n := by
      ext x
      have key (t : Fin n → ℝ) : qigaussA_proj n ℓ h x + ∑ i, t i • h i =
          x + ∑ i : Fin n, (t i - ℓ i x) • h i := by
        simp only [qigaussA_proj_apply, sub_smul, Finset.sum_sub_distrib]
        abel
      refine ⟨fun hx t => ?_, fun hx t => ?_⟩
      · rw [key]; exact hx _
      · have := hx fun i => t i + ℓ i x
        rw [key] at this
        simpa using this
    have hZ : MeasurableSet {x | f x = 0} := (isClosed_eq hf continuous_const).measurableSet
    have hB : μ (B n) = μ.map (qigaussA_proj n ℓ h) (B n) := by
      rw [Measure.map_apply (by fun_prop) (hBc n).measurableSet, ← hBP]
    have hA : Measurable fun p : (Fin n → ℝ) × E => ∑ i, p.1 i • h i + p.2 := by fun_prop
    rw [hB]
    conv_lhs => rw [hsplit]
    rw [Measure.map_apply hA hZ, Measure.prod_apply_symm (hA hZ),
      ← lintegral_indicator_one (hBc n).measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ B n
    · simpa [hy] using prob_le_one
    have hg : Continuous fun t : Fin n → ℝ => f (∑ i, t i • h i + y) := by fun_prop
    have hnull := Flat.Atomless.qiatomless_null (fun _ : Fin n => gaussianReal 0 1)
      (fun _ x => by
        have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
        exact measure_singleton x)
      _ hg.measurable (fun t i => ?_) ?_
    · rw [indicator_of_notMem hy]
      exact hnull.le
    · have e (s : ℝ) : ∑ j, update t i s j • h j + y =
          (∑ j ∈ {i}ᶜ, t j • h j + y) + s • h i := by
        have e' : ∑ j ∈ {i}ᶜ, update t i s j • h j = ∑ j ∈ {i}ᶜ, t j • h j :=
          Finset.sum_congr rfl fun j hj => by rw [update_of_ne (by simpa using hj)]
        rw [Fintype.sum_eq_add_sum_compl i, update_self, e']
        abel
      simp only [e]
      exact hline _ _
    · obtain ⟨t, ht⟩ := not_forall.1 hy
      exact ⟨t, by rwa [add_comm]⟩
  -- the decreasing sequence `B (min k N)`
  let m : ℕ → ℕ := fun k => (min (k : ℕ∞) N).toNat
  have hm (k : ℕ) : (m k : ℕ∞) = min (k : ℕ∞) N :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top k) (min_le_left _ _))
  have hmono : Monotone m := fun j k hjk => by
    rw [← ENat.natCast_le_natCast, hm, hm]
    exact min_le_min_right _ (Nat.cast_le.2 hjk)
  have hanti : Antitone fun k => B (m k) := fun j k hjk x hx t => by
    have hjk' := hmono hjk
    have := hx fun i => if hi : (i : ℕ) < m j then t ⟨i, hi⟩ else 0
    have e : ∑ i : Fin (m k), (if hi : (i : ℕ) < m j then t ⟨i, hi⟩ else 0) • h i =
        ∑ i : Fin (m j), t i • h i := by
      refine (Fintype.sum_of_injective (Fin.castLE hjk') (Fin.castLE_injective hjk') _ _
        (fun i hi => ?_) (fun i => ?_)).symm
      · rw [dite_eq_right, zero_smul]
        exact fun hi' => hi ⟨⟨i, hi'⟩, rfl⟩
      · simp
    rwa [e] at this
  have hinter : μ {x | f x = 0} ≤ μ (⋂ k, B (m k)) := by
    rw [hanti.measure_iInter (fun k => (hBc _).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun k => hle _ (hm k ▸ min_le_right _ _)
  -- `⋂ B (m k)` misses the closed span of the `h i`
  set H := Submodule.span ℝ (range h) with hH
  have hHae : closure (H : Set E) ∈ ae μ :=
    mem_ae_iff.2 <| (prob_compl_eq_zero_iff isClosed_closure.measurableSet).2 hfull
  have hbH : b ∈ closure (H : Set E) :=
    Measure.support_subset_of_isClosed isClosed_closure hHae hb
  have hdisj : (⋂ k, B (m k)) ⊆ (closure (H : Set E))ᶜ := by
    intro x hx hxH
    have hxv : ∀ v ∈ H, f (x + v) = 0 := fun v hv => by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
      set k := c.support.sup id + 1 with hk
      have hsum : ∑ i : Fin (m k), c i • h i = v := by
        rw [Fin.sum_univ_eq_sum_range (fun i => c i • h i), ← hc, Finsupp.sum]
        have hmk : m k ≤ k := by
          rw [← ENat.natCast_le_natCast, hm]; exact min_le_left _ _
        have h0 (i : ℕ) (hi : i < k) (hi' : ¬ i < m k) : h i = 0 := by
          refine hh0 i ?_
          rw [not_lt, ← ENat.natCast_le_natCast, hm, min_le_iff] at hi'
          exact hi'.resolve_left (not_le.2 (Nat.cast_lt.2 hi))
        rw [Finset.sum_subset (Finset.range_mono hmk) (fun i hi hi' => by
            rw [h0 i (Finset.mem_range.1 hi) (by simpa using hi'), smul_zero])]
        refine (Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)).symm
        · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
        · rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
      rw [← hsum]
      exact mem_iInter.1 hx k fun i => c i
    have hcl : closure (H : Set E) ⊆ {v | f (x + v) = 0} :=
      closure_minimal hxv (isClosed_eq (by fun_prop) continuous_const)
    have hbx : b - x ∈ closure (H : Set E) := by
      rw [← Submodule.topologicalClosure_coe] at hbH hxH ⊢
      exact H.topologicalClosure.sub_mem hbH hxH
    exact hfb (by simpa using hcl hbx)
  exact nonpos_iff_eq_zero.1 <| hinter.trans <| (measure_mono hdisj).trans (mem_ae_iff.1 hHae).le

end QuenchedIntermittency.Gauss
