module

public import IntermittentField.Limits.Convergence.Separating

/-! # Convergence in law from products of test functions

`06-genealogy.tex:90`: on a finite-dimensional space, a tight sequence of probability measures
converges in law to `ν` as soon as `∫ ∏_c f_c(p_c x) dμ N → ∫ ∏_c f_c(p_c x) dν` for all bounded
continuous `f_c`, where the finitely many continuous maps `p_c` jointly separate points (for
instance the coordinate projections of a finite product). The span of such products is a subalgebra
of the bounded continuous functions that separates points. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ c, MetricSpace (F c)]

/-- The span of the products `x ↦ ∏_c f_c (p_c x)` of bounded continuous functions, as a
subalgebra of the bounded continuous functions. -/
private noncomputable def cvlawProducts (p : ∀ c, E → F c) :
    Subalgebra ℝ (E →ᵇ ℝ) :=
  let P : Set (E →ᵇ ℝ) := {G | ∃ f : ∀ c, F c →ᵇ ℝ, ∀ x, G x = ∏ c, f c (p c x)}
  have hP1 : (1 : E →ᵇ ℝ) ∈ P := ⟨fun _ ↦ 1, fun x ↦ by simp⟩
  have hPmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P := by
    rintro a ⟨f, hf⟩ b ⟨f', hf'⟩
    exact ⟨fun c ↦ f c * f' c, fun x ↦ by
      simp [hf x, hf' x, Finset.prod_mul_distrib]⟩
  (Submodule.span ℝ P).toSubalgebra (Submodule.subset_span hP1) (by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact Submodule.subset_span (hPmul a ha b hb)
      | zero => simp
      | add b b' _ _ h h' => rw [mul_add]; exact add_mem h h'
      | smul r b _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | zero => simp
    | add a a' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul r a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cvlaw_exists_prod {p : ∀ c, E → F c} (hp : ∀ c, Continuous (p c))
    (f : ∀ c, F c →ᵇ ℝ) : ∃ G : E →ᵇ ℝ, ∀ x, G x = ∏ c, f c (p c x) := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ∏ c, f c (p c x))
    (continuous_finsetProd _ fun c _ ↦ (f c).continuous.comp (hp c)) (∏ c, ‖f c‖) fun x ↦ ?_,
    fun _ ↦ rfl⟩
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ by
    simpa [Real.norm_eq_abs] using (f c).norm_coe_le_norm (p c x)

/-- **Convergence in law from products of test functions** (06:90). Let `p_c : E → F_c` (`c` in a
finite index type) be continuous maps into metric spaces that jointly separate points of `E`, `μ N`
a tight sequence of probability measures and `ν` a probability measure. If
`∫ ∏_c f_c (p_c x) dμ N → ∫ ∏_c f_c (p_c x) dν` for all bounded continuous `f_c`, then
`∫ g dμ N → ∫ g dν` for every bounded continuous `g` on `E`. -/
theorem cvlaw_of_products (p : ∀ c, E → F c) (hp : ∀ c, Continuous (p c))
    (hsep : ∀ x y : E, (∀ c, p c x = p c y) → x = y)
    (μ : ℕ → Measure E) (ν : Measure E) [∀ N, IsProbabilityMeasure (μ N)]
    [IsProbabilityMeasure ν] (htight : IsTightMeasureSet (Set.range μ))
    (hprod : ∀ f : ∀ c, F c →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ x, ∏ c, f c (p c x) ∂μ N) atTop (𝓝 (∫ x, ∏ c, f c (p c x) ∂ν)))
    (g : E →ᵇ ℝ) : Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  classical
  refine cvlaw_of_separating μ ν htight (cvlawProducts p) ?_ ?_ g
  · intro x y hxy
    obtain ⟨c₀, hc₀⟩ : ∃ c, p c x ≠ p c y := by
      by_contra h
      exact hxy (hsep x y (by simp_all))
    let φ : F c₀ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ min 1 (dist z (p c₀ x))) (by fun_prop) 1 fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _
    let f : ∀ c, F c →ᵇ ℝ := Function.update (fun _ ↦ 1) c₀ φ
    have hprodf : ∀ z, ∏ c, f c (p c z) = φ (p c₀ z) := fun z ↦
      (Finset.prod_eq_single c₀ (fun c _ hc ↦ by simp [f, Function.update_of_ne hc])
        (fun h ↦ absurd (Finset.mem_univ c₀) h)).trans (by simp [f])
    obtain ⟨G, hG⟩ := cvlaw_exists_prod hp f
    refine ⟨G, Submodule.subset_span ⟨f, hG⟩, ?_⟩
    rw [hG, hG, hprodf, hprodf]
    have h1 : φ (p c₀ x) = 0 := by simp [φ]
    have h2 : φ (p c₀ y) ≠ 0 := by
      simp only [φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact (lt_min one_pos (dist_pos.2 hc₀.symm)).ne'
    rw [h1]; exact h2.symm
  · intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f, hf⟩ := ha
      have : (a : E → ℝ) = fun x ↦ ∏ c, f c (p c x) := funext hf
      rw [this]; exact hprod f
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [funext fun N ↦ integral_add (a.integrable (μ N)) (b.integrable (μ N)),
        integral_add (a.integrable ν) (b.integrable ν)]
      exact ha.add hb
    | smul r a _ ha =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, integral_const_mul]
      exact ha.const_mul r

end General

section Pi

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ c, NormedAddCommGroup (F c)]
  [∀ c, NormedSpace ℝ (F c)] [∀ c, FiniteDimensional ℝ (F c)] [∀ c, MeasurableSpace (F c)]
  [∀ c, BorelSpace (F c)]


end Pi

end IntermittentField
