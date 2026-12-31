module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Linear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonvanishing on frequency spheres

Restricting an analytic symbol to one ray through a nonzero value suffices to
control the radii at which the whole sphere could have zero symbol.
-/

public section

open MeasureTheory Set

namespace QuenchedIntermittency.Gaussian

/-- At almost every frequency, some point of the same radius has nonzero analytic symbol.
It suffices to find one nonzero value away from the origin. -/
theorem ae_exists_same_norm_analytic_ne_zero {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → F} (hf : AnalyticOnNhd ℝ f univ)
    {v : V} (hv : v ≠ 0) (hfv : f v ≠ 0) :
    ∀ᵐ x ∂μ, ∃ y : V, ‖y‖ = ‖x‖ ∧ f y ≠ 0 := by
  let L : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let g : ℝ → F := fun t ↦ f (L t)
  have hg : AnalyticOnNhd ℝ g univ := fun t _ ↦
    (hf (L t) (mem_univ _)).comp (L.analyticAt t)
  have hg1 : g 1 ≠ 0 := by simpa [g, L] using hfv
  have hdis : IsDiscrete (g ⁻¹' ({0} : Set F)) := by
    have hc := hg.preimage_zero_mem_codiscrete hg1
    have hd := isDiscrete_of_codiscreteWithin (U := (univ : Set ℝ))
      (s := g ⁻¹' ({0} : Set F)) hc
    simpa only [inter_univ] using hd
  have hcount : (g ⁻¹' ({0} : Set F)).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdis
  let Z : Set V := ⋃ t ∈ g ⁻¹' ({0} : Set F), Metric.sphere 0 (t * ‖v‖)
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  have hZ : μ Z = 0 := (measure_biUnion_null_iff hcount).2 fun t _ ↦ μ.addHaar_sphere 0 _
  have hxZ : ∀ᵐ x ∂μ, x ∉ Z := ae_iff.2 (by
    simp only [not_not]
    exact hZ)
  filter_upwards [hxZ] with x hx
  let t := ‖x‖ / ‖v‖
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have htn : t * ‖v‖ = ‖x‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have hLv : L t = t • v := by simp [L]
  refine ⟨L t, by rw [hLv, norm_smul, Real.norm_of_nonneg ht, htn], ?_⟩
  intro h
  apply hx
  refine mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨h, ?_⟩⟩
  simp only [Metric.mem_sphere, dist_zero_right, htn]

open scoped RealInnerProductSpace

/-- A complex-valued linear functional annihilating the reflection orbit of a nonzero
complexified vector in a real subspace vanishes on that subspace. -/
theorem eq_zero_on_submodule_of_annihilates_reflections {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} {a b : V} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ 0 ∨ b ≠ 0)
    (L : V →ₗ[ℝ] ℂ) (hid : L a + Complex.I * L b = 0)
    (href : ∀ u ∈ K, L ((ℝ ∙ u)ᗮ.reflection a) +
      Complex.I * L ((ℝ ∙ u)ᗮ.reflection b) = 0) :
    ∀ u ∈ K, L u = 0 := by
  let c (u : V) : ℂ := (⟪u, a⟫ : ℝ) + Complex.I * (⟪u, b⟫ : ℝ)
  have hcadd (u v : V) : c (u + v) = c u + c v := by
    dsimp [c]
    push_cast [inner_add_left]
    ring
  have hcprod (u : V) (hu : u ∈ K) : c u * L u = 0 := by
    by_cases h : u = 0
    · simp [h]
    have hn : (↑‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    have hR := href u hu
    simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      map_neg, map_sub, two_smul, map_add, map_smul, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_pow] at hR
    dsimp [c]
    field_simp [hn] at hR
    linear_combination -hR / 2 + hid * (↑‖u‖ : ℂ) ^ 2 / 2
  have hnon (u : V) (hcu : c u = 0) :
      ⟪u, a⟫ = 0 ∧ ⟪u, b⟫ = 0 := by
    constructor
    · simpa [c, Complex.mul_re] using congrArg Complex.re hcu
    · simpa [c, Complex.mul_im] using congrArg Complex.im hcu
  have hex : ∃ v ∈ K, c v ≠ 0 := by
    rcases hab with h | h
    · refine ⟨a, ha, fun hca ↦ h (inner_self_eq_zero.mp (hnon a hca).1)⟩
    · refine ⟨b, hb, fun hcb ↦ h (inner_self_eq_zero.mp (hnon b hcb).2)⟩
  obtain ⟨v, hv, hcv⟩ := hex
  have hLv := (mul_eq_zero.mp (hcprod v hv)).resolve_left hcv
  intro u hu
  by_cases hcu : c u = 0
  · have hcvu : c (v + u) ≠ 0 := by rwa [hcadd, hcu, add_zero]
    have := (mul_eq_zero.mp (hcprod (v + u) (K.add_mem hv hu))).resolve_left hcvu
    rwa [map_add, hLv, zero_add] at this
  · exact (mul_eq_zero.mp (hcprod u hu)).resolve_left hcu

/-- An orbit of a nonzero transverse complex vector at a frequency of the same radius
spans the transverse directions at the target frequency. -/
theorem eq_zero_of_annihilates_transverse_orbit {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {η ξ a b : V} (hr : ‖η‖ = ‖ξ‖) (ha : a ∈ (ℝ ∙ η)ᗮ) (hb : b ∈ (ℝ ∙ η)ᗮ)
    (hab : a ≠ 0 ∨ b ≠ 0) (L : V →ₗ[ℝ] ℂ)
    (hL : ∀ R : V ≃ₗᵢ[ℝ] V, R η = ξ → L (R a) + Complex.I * L (R b) = 0) :
    ∀ v ∈ (ℝ ∙ ξ)ᗮ, L v = 0 := by
  let R₀ := (ℝ ∙ (η - ξ))ᗮ.reflection
  have hR₀ : R₀ η = ξ := Submodule.reflection_sub hr
  let L₀ := L.comp R₀.toLinearEquiv.toLinearMap
  have hzero : ∀ u ∈ (ℝ ∙ η)ᗮ, L₀ u = 0 :=
    eq_zero_on_submodule_of_annihilates_reflections ha hb hab L₀ (hL R₀ hR₀)
      (fun u hu ↦ by
        have hfix : (ℝ ∙ u)ᗮ.reflection η = η := by
          apply Submodule.reflection_mem_subspace_eq_self
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu ⊢
          simpa only [real_inner_comm] using hu
        exact hL (((ℝ ∙ u)ᗮ.reflection).trans R₀) (by
          rw [LinearIsometryEquiv.trans_apply, hfix, hR₀]))
  intro v hv
  have hv₀ : R₀.symm v ∈ (ℝ ∙ η)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [← R₀.inner_map_map (R₀.symm v) η, R₀.apply_symm_apply, hR₀]
    exact hv
  simpa only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, R₀.apply_symm_apply] using hzero (R₀.symm v) hv₀

end QuenchedIntermittency.Gaussian

end
