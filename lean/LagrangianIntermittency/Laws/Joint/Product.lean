module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Lipschitz
import LagrangianIntermittency.Laws.Joint.Weak
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Products of bounded Lipschitz tests determine convergence in law on a product (11:65)

If `𝔼[Φ(X_N) Ψ(Y_N)] → (∫ Φ dν)(∫ Ψ dν')` for all bounded Lipschitz `Φ, Ψ ≥ 0`, then
`(X_N, Y_N)` converges in law to `ν ⊗ ν'`. The proof is the open-set criterion: an open set is a
countable union of rectangles, whose indicator is approximated from below by inclusion–exclusion
in products of Lipschitz cut-offs.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.Laws

section Tests

variable {E : Type*} [PseudoMetricSpace E]

/-- The class of tests used below: `[0,1]`-valued Lipschitz functions. It is stable under
products. -/
private def lljoint_IsTest (Φ : E →ᵇ ℝ≥0) : Prop :=
  (∀ x, Φ x ≤ 1) ∧ ∃ L, LipschitzWith L Φ

private theorem lljoint_isTest_prod {ι : Type*} (t : Finset ι) {Φ : ι → E →ᵇ ℝ≥0}
    (h : ∀ i, lljoint_IsTest (Φ i)) : lljoint_IsTest (∏ i ∈ t, Φ i) := by
  refine Finset.prod_induction Φ lljoint_IsTest ?_ ?_ fun i _ ↦ h i
  · rintro a b ⟨ha, La, hLa⟩ ⟨hb, Lb, hLb⟩
    refine ⟨fun x ↦ mul_le_one' (ha x) (hb x), La + Lb, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h1 := hLa.dist_le_mul x y
    have h2 := hLb.dist_le_mul x y
    rw [NNReal.dist_eq] at h1 h2 ⊢
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, NNReal.coe_mul, NNReal.coe_add]
    have hbx : |(b x : ℝ)| ≤ 1 := by rw [NNReal.abs_eq]; exact_mod_cast hb x
    have hay : |(a y : ℝ)| ≤ 1 := by rw [NNReal.abs_eq]; exact_mod_cast ha y
    calc |(a x : ℝ) * b x - a y * b y|
        = |((a x : ℝ) - a y) * b x + a y * ((b x : ℝ) - b y)| := by ring_nf
      _ ≤ |(a x : ℝ) - a y| * |(b x : ℝ)| + |(a y : ℝ)| * |(b x : ℝ) - b y| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ |(a x : ℝ) - a y| * 1 + 1 * |(b x : ℝ) - b y| := by gcongr
      _ ≤ ((La : ℝ) + Lb) * dist x y := by linarith
  · exact ⟨fun _ ↦ le_rfl, 0, LipschitzWith.const 1⟩

/-- Lipschitz cut-offs increasing to the indicator of an open set. -/
private theorem lljoint_exists_cutoff {U : Set E} (hU : IsOpen U) :
    ∃ a : ℕ → E →ᵇ ℝ≥0, (∀ k, lljoint_IsTest (a k)) ∧ (∀ k, ∀ x ∉ U, a k x = 0) ∧
      ∀ x ∈ U, Tendsto (fun k ↦ a k x) atTop (𝓝 1) := by
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ Nat.one_div_pos_of_nat
  refine ⟨fun k ↦ 1 - thickenedIndicator (hδ k) Uᶜ, fun k ↦ ⟨fun x ↦ tsub_le_self,
    (1 / (k + 1) : ℝ).toNNReal⁻¹, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    fun k x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine le_trans ?_ ((lipschitzWith_thickenedIndicator (hδ k) Uᶜ).dist_le_mul x y)
    simp only [NNReal.dist_eq, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.coe_one, Pi.one_apply,
      NNReal.coe_sub (thickenedIndicator_le_one _ _ _), NNReal.coe_one, sub_sub_sub_cancel_left]
    exact (abs_sub_comm _ _).le
  · change 1 - thickenedIndicator (hδ k) Uᶜ x = 0
    rw [thickenedIndicator_one (hδ k) Uᶜ hx, tsub_self]
  · have h := thickenedIndicator_tendsto_indicator_closure hδ
      tendsto_one_div_add_atTop_nhds_zero_nat Uᶜ
    rw [hU.isClosed_compl.closure_eq, tendsto_pi_nhds] at h
    have h' := h x
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)] at h'
    have h'' := (tendsto_const_nhds (x := (1 : ℝ≥0)) (f := atTop (α := ℕ))).sub h'
    rw [tsub_zero] at h''
    simpa only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.coe_one,
      Pi.one_apply] using h''

end Tests

/-- Bounded Lipschitz product tests determine the limit law on a product: if
`𝔼[Φ(X_N) Ψ(Y_N)] → (∫ Φ dν)(∫ Ψ dν')` for all bounded Lipschitz `Φ, Ψ ≥ 0`, then
`(X_N, Y_N) → ν ⊗ ν'` in law. -/
theorem lljoint_tendsto_prod {Ω E E' : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace E']
    [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E'] {μ : ℕ → Measure Ω}
    [∀ N, IsProbabilityMeasure (μ N)] {X : ℕ → Ω → E} {Y : ℕ → Ω → E'}
    (hX : ∀ N, AEMeasurable (X N) (μ N)) (hY : ∀ N, AEMeasurable (Y N) (μ N))
    {ν : Measure E} {ν' : Measure E'} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ∀ (Φ : E →ᵇ ℝ≥0) (Ψ : E' →ᵇ ℝ≥0), (∃ L, LipschitzWith L Φ) →
      (∃ L, LipschitzWith L Ψ) →
      Tendsto (fun N ↦ ∫⁻ ω, (Φ (X N ω) : ℝ≥0∞) * Ψ (Y N ω) ∂μ N) atTop
        (𝓝 ((∫⁻ x, Φ x ∂ν) * ∫⁻ y, Ψ y ∂ν'))) :
    ∀ f : (E × E') →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ ω, f (X N ω, Y N ω) ∂μ N) atTop (𝓝 (∫⁻ p, f p ∂(ν.prod ν'))) := by
  have hXY : ∀ N, AEMeasurable (fun ω ↦ (X N ω, Y N ω)) (μ N) := fun N ↦ (hX N).prodMk (hY N)
  refine (lljoint_tendsto_iff hXY).2 ?_
  set ρ : ℕ → Measure (E × E') := fun N ↦ (μ N).map fun ω ↦ (X N ω, Y N ω) with hρ
  have : ∀ N, IsProbabilityMeasure (ρ N) := fun N ↦ by
    rw [hρ]
    infer_instance
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ ?_
  change (ν.prod ν') G ≤ atTop.liminf fun N ↦ ρ N G
  -- `G` is a countable union of open rectangles.
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  set S : Set (Set E × Set E') :=
    {r | r.1 ∈ countableBasis E ∧ r.2 ∈ countableBasis E' ∧ r.1 ×ˢ r.2 ⊆ G} with hS
  have hmemS : ∀ p ∈ G, ∃ r ∈ S, p ∈ r.1 ×ˢ r.2 := by
    intro p hp
    obtain ⟨_, ⟨U, hU, V, hV, rfl⟩, hpUV, hsub⟩ :=
      ((isBasis_countableBasis E).prod (isBasis_countableBasis E')).exists_subset_of_mem_open hp hG
    refine ⟨(U, V), ?_, hpUV⟩
    simp only [hS, Set.mem_ofPred_eq]
    exact ⟨hU, hV, hsub⟩
  have hScount : S.Countable :=
    ((countable_countableBasis E).prod (countable_countableBasis E')).mono
      fun r hr ↦ Set.mem_prod.2 ⟨hr.1, hr.2.1⟩
  have hSne : S.Nonempty := by
    obtain ⟨r, hr, -⟩ := hmemS _ hne.some_mem
    exact ⟨r, hr⟩
  obtain ⟨e, he⟩ := hScount.exists_eq_range hSne
  have heS : ∀ n, e n ∈ S := fun n ↦ he ▸ Set.mem_range_self n
  -- The cut-offs and the approximation of the indicator of `G` from below.
  choose a ha ha0 ha1 using fun n ↦
    lljoint_exists_cutoff (isOpen_of_mem_countableBasis (heS n).1)
  choose b hb hb0 hb1 using fun n ↦
    lljoint_exists_cutoff (isOpen_of_mem_countableBasis (heS n).2.1)
  set g : ℕ → E × E' → ℝ := fun k p ↦
    1 - ∏ n ∈ Finset.range k, (1 - (a n k p.1 : ℝ) * (b n k p.2)) with hg
  have hab : ∀ n k (p : E × E'), (a n k p.1 : ℝ) * (b n k p.2) ∈ Set.Icc (0 : ℝ) 1 :=
    fun n k p ↦ ⟨by positivity,
      by exact_mod_cast mul_le_one' ((ha n k).1 p.1) ((hb n k).1 p.2)⟩
  have hprod : ∀ k (p : E × E'), (∏ n ∈ Finset.range k, (1 - (a n k p.1 : ℝ) * (b n k p.2))) ∈
      Set.Icc (0 : ℝ) 1 := fun k p ↦
    ⟨Finset.prod_nonneg fun n _ ↦ sub_nonneg.2 (hab n k p).2,
      Finset.prod_le_one₀ (fun n _ ↦ sub_nonneg.2 (hab n k p).2)
        fun n _ ↦ sub_le_self 1 (hab n k p).1⟩
  have hgc : ∀ k, Continuous (g k) := fun k ↦ by
    simp only [hg]
    fun_prop
  have hg1 : ∀ k p, ‖g k p‖ ≤ 1 := fun k p ↦ by
    have h0 := (hprod k p).1
    have h1 := (hprod k p).2
    have he : g k p = 1 - ∏ n ∈ Finset.range k, (1 - (a n k p.1 : ℝ) * (b n k p.2)) := rfl
    rw [Real.norm_eq_abs, abs_le, he]
    constructor <;> linarith
  have hgG : ∀ k p, g k p ≤ G.indicator 1 p := by
    intro k p
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp]
      exact (le_abs_self _).trans (hg1 k p)
    · rw [Set.indicator_of_notMem hp]
      have : ∀ n ∈ Finset.range k, 1 - (a n k p.1 : ℝ) * (b n k p.2) = 1 := by
        intro n _
        have hn : p ∉ (e n).1 ×ˢ (e n).2 := fun h ↦ hp ((heS n).2.2 h)
        rcases not_and_or.1 hn with h | h
        · simp [ha0 n k _ h]
        · simp [hb0 n k _ h]
      simp [hg, Finset.prod_eq_one this]
  have hglim : ∀ p, Tendsto (fun k ↦ g k p) atTop (𝓝 (G.indicator 1 p)) := by
    intro p
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp, Pi.one_apply]
      obtain ⟨r, hr, hpr⟩ := hmemS p hp
      obtain ⟨n, rfl⟩ : r ∈ Set.range e := he ▸ hr
      have hn : Tendsto (fun k ↦ 1 - (a n k p.1 : ℝ) * (b n k p.2)) atTop (𝓝 0) := by
        simpa using ((NNReal.tendsto_coe.2 (ha1 n _ hpr.1)).mul
          (NNReal.tendsto_coe.2 (hb1 n _ hpr.2))).const_sub 1
      have h0 : Tendsto (fun k ↦ ∏ i ∈ Finset.range k, (1 - (a i k p.1 : ℝ) * (b i k p.2)))
          atTop (𝓝 0) := by
        refine squeeze_zero' (.of_forall fun k ↦ (hprod k p).1) ?_ hn
        filter_upwards [eventually_gt_atTop n] with k hk
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hk)]
        exact mul_le_of_le_one_right (sub_nonneg.2 (hab n k p).2)
          (Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.2 (hab i k p).2)
            fun i _ ↦ sub_le_self 1 (hab i k p).1)
      simpa [hg] using h0.const_sub 1
    · rw [Set.indicator_of_notMem hp]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have : ∀ n ∈ Finset.range k, 1 - (a n k p.1 : ℝ) * (b n k p.2) = 1 := by
        intro n _
        have hn : p ∉ (e n).1 ×ˢ (e n).2 := fun h ↦ hp ((heS n).2.2 h)
        rcases not_and_or.1 hn with h | h
        · simp [ha0 n k _ h]
        · simp [hb0 n k _ h]
      simp [hg, Finset.prod_eq_one this]
  -- Expectations of the approximations converge, by expanding the product.
  have hterm : ∀ (Φ : E →ᵇ ℝ≥0) (Ψ : E' →ᵇ ℝ≥0), lljoint_IsTest Φ → lljoint_IsTest Ψ →
      Tendsto (fun N ↦ ∫ p, (Φ p.1 : ℝ) * Ψ p.2 ∂ρ N) atTop
        (𝓝 (∫ p, (Φ p.1 : ℝ) * Ψ p.2 ∂(ν.prod ν'))) := by
    intro Φ Ψ hΦ hΨ
    have hconv : ∀ m : Measure (E × E'), ∫ p, (Φ p.1 : ℝ) * Ψ p.2 ∂m =
        (∫⁻ p, (Φ p.1 : ℝ≥0∞) * Ψ p.2 ∂m).toReal := by
      intro m
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ by positivity)
        (by exact Continuous.aestronglyMeasurable (by fun_prop))]
      simp [ENNReal.ofReal_mul]
    have hlim : (∫⁻ p, (Φ p.1 : ℝ≥0∞) * Ψ p.2 ∂(ν.prod ν')) =
        (∫⁻ x, Φ x ∂ν) * ∫⁻ y, Ψ y ∂ν' :=
      lintegral_prod_mul (f := fun x ↦ (Φ x : ℝ≥0∞)) (g := fun y ↦ (Ψ y : ℝ≥0∞))
        (by fun_prop) (by fun_prop)
    have hmap : ∀ N, ∫⁻ p, (Φ p.1 : ℝ≥0∞) * Ψ p.2 ∂ρ N =
        ∫⁻ ω, (Φ (X N ω) : ℝ≥0∞) * Ψ (Y N ω) ∂μ N := fun N ↦
      lintegral_map' (by fun_prop) (hXY N)
    simp only [hconv, hlim, hmap]
    refine (ENNReal.tendsto_toReal ?_).comp (h Φ Ψ hΦ.2 hΨ.2)
    exact ENNReal.mul_ne_top (BoundedContinuousFunction.lintegral_lt_top_of_nnreal ν Φ).ne
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal ν' Ψ).ne
  have hgint : ∀ k, Tendsto (fun N ↦ ∫ p, g k p ∂ρ N) atTop (𝓝 (∫ p, g k p ∂(ν.prod ν'))) := by
    intro k
    have hexp : ∀ p, g k p = 1 - ∑ t ∈ (Finset.range k).powerset, (-1 : ℝ) ^ t.card *
        (((∏ n ∈ t, a n k) p.1 : ℝ) * ((∏ n ∈ t, b n k) p.2 : ℝ)) := by
      intro p
      simp only [hg, sub_eq_neg_add (1 : ℝ), Finset.prod_add_one, Finset.prod_neg,
        Finset.prod_mul_distrib, BoundedContinuousFunction.coe_prod, Finset.prod_apply,
        NNReal.coe_prod]
    have hint : ∀ (m : Measure (E × E')) [IsProbabilityMeasure m], ∫ p, g k p ∂m =
        1 - ∑ t ∈ (Finset.range k).powerset, (-1 : ℝ) ^ t.card *
          ∫ p, ((∏ n ∈ t, a n k) p.1 : ℝ) * ((∏ n ∈ t, b n k) p.2 : ℝ) ∂m := by
      intro m _
      have hI : ∀ t : Finset ℕ, Integrable (fun p : E × E' ↦
          ((∏ n ∈ t, a n k) p.1 : ℝ) * ((∏ n ∈ t, b n k) p.2 : ℝ)) m := by
        intro t
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact_mod_cast mul_le_one' ((lljoint_isTest_prod t fun n ↦ ha n k).1 p.1)
          ((lljoint_isTest_prod t fun n ↦ hb n k).1 p.2)
      simp only [hexp]
      rw [integral_sub (integrable_const _)
        (integrable_finsetSum _ fun t _ ↦ (hI t).const_mul _),
        integral_finsetSum _ fun t _ ↦ (hI t).const_mul _]
      simp [integral_const_mul]
    simp only [hint]
    exact (tendsto_finsetSum _ fun t _ ↦ (hterm _ _ (lljoint_isTest_prod t fun n ↦ ha n k)
      (lljoint_isTest_prod t fun n ↦ hb n k)).const_mul _).const_sub 1
  -- Conclude.
  have hk : ∀ k, ENNReal.ofReal (∫ p, g k p ∂(ν.prod ν')) ≤ atTop.liminf fun N ↦ ρ N G := by
    intro k
    rw [← (ENNReal.tendsto_ofReal (hgint k)).liminf_eq]
    refine liminf_le_liminf (.of_forall fun N ↦ ?_)
    have hI : Integrable (g k) (ρ N) :=
      Integrable.of_bound (hgc k).aestronglyMeasurable 1 (ae_of_all _ (hg1 k))
    refine (ENNReal.ofReal_le_ofReal (integral_mono hI
      ((integrable_const (1 : ℝ)).indicator hG.measurableSet) (hgG k))).trans_eq ?_
    rw [integral_indicator_const _ hG.measurableSet, smul_eq_mul, mul_one, ofReal_measureReal]
  have hlim : Tendsto (fun k ↦ ∫ p, g k p ∂(ν.prod ν')) atTop (𝓝 ((ν.prod ν').real G)) := by
    rw [← integral_indicator_one hG.measurableSet]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ (hgc k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ (hg1 k)) (ae_of_all _ hglim)
  have := le_of_tendsto' (ENNReal.tendsto_ofReal hlim) hk
  rwa [ofReal_measureReal] at this

end LagrangianIntermittency.Laws
