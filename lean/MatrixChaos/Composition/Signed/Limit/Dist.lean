module

public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The distribution `ψ ↦ -∫ ∂_a ψ(φ_∞(y)) y_b dy`

`sections/07-pf-composition.tex:23`: if `∫ |y| 1{|L(y)| ≤ n} dy < ∞` for every `n`, then
`⟨Φ, M⟩ = ∫ g(L(y)) · y dy` with `g = -div Φ` is a distribution (the bound is
`|⟨Φ, M⟩| ≤ I_n sup |div Φ|` on `𝓓_K`, `K ⊆ B(0, n)`). We build it from the order-zero functionals
`Λ_b(χ) = ∫ χ(L(y)) y_b dy` and the derivative `∂_a` of test functions.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

namespace MatrixChaos

private abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The weight `1{|L(y)| ≤ n} |y|` is integrable. -/
private theorem integrable_weight {L : Sp d → Sp d} (hL : Measurable L)
    (hI : ∀ n : ℕ, ∫⁻ y in {y | ‖L y‖ ≤ n}, ‖y‖ₑ ≠ ⊤) (n : ℕ) :
    Integrable ({y | ‖L y‖ ≤ n}.indicator fun y => ‖y‖) := by
  have hS : MeasurableSet {y | ‖L y‖ ≤ (n : ℝ)} := measurableSet_le hL.norm measurable_const
  rw [integrable_indicator_iff hS]
  exact ⟨continuous_norm.aestronglyMeasurable, by simpa [HasFiniteIntegral] using (hI n).lt_top⟩

/-- Pointwise bound for `f ∈ 𝓓_K` with `K ⊆ B(0, n)`. -/
private theorem norm_comp_mul_le {L : Sp d → Sp d} {K : Compacts (Sp d)} {n : ℕ}
    (hK : ∀ x ∈ K, ‖x‖ ≤ n) (f : ContDiffMapSupportedIn (Sp d) ℝ ⊤ K) (b : Fin d) (y : Sp d) :
    ‖f (L y) * y b‖ ≤ (ContDiffMapSupportedIn.seminorm ℝ (Sp d) ℝ ⊤ K 0 f) *
      ({y | ‖L y‖ ≤ n}.indicator (fun y => ‖y‖) y) := by
  by_cases hy : ‖L y‖ ≤ n
  · rw [indicator_of_mem (by exact hy), norm_mul]
    exact mul_le_mul (ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ) (PiLp.norm_apply_le y b)
      (norm_nonneg _) (apply_nonneg _ _)
  · have : L y ∉ K := fun h => hy (hK _ h)
    rw [indicator_of_notMem (by exact hy), f.zero_on_compl this]
    simp

/-- The order-zero functional `χ ↦ ∫ χ(L(y)) y_b dy` on `𝓓(ℝ^d)`. -/
private theorem exists_functional_comp {L : Sp d → Sp d} (hL : Measurable L)
    (hI : ∀ n : ℕ, ∫⁻ y in {y | ‖L y‖ ≤ n}, ‖y‖ₑ ≠ ⊤) (b : Fin d) :
    ∃ Λ : TestFunction (⊤ : Opens (Sp d)) ℝ ⊤ →L[ℝ] ℝ, ∀ χ,
      Integrable (fun y => χ (L y) * y b) ∧ Λ χ = ∫ y, χ (L y) * y b := by
  have hrad : ∀ K : Compacts (Sp d), ∃ n : ℕ, ∀ x ∈ K, ‖x‖ ≤ n := fun K => by
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.exists_norm_le
    exact ⟨⌈R⌉₊, fun x hx => (hR x hx).trans (Nat.le_ceil R)⟩
  have hint : ∀ (K : Compacts (Sp d)) (f : ContDiffMapSupportedIn (Sp d) ℝ ⊤ K),
      Integrable fun y => f (L y) * y b := fun K f => by
    obtain ⟨n, hn⟩ := hrad K
    refine Integrable.mono' ((integrable_weight hL hI n).const_mul
      (ContDiffMapSupportedIn.seminorm ℝ (Sp d) ℝ ⊤ K 0 f)) ?_ (ae_of_all _ (norm_comp_mul_le hn f b))
    exact ((f.continuous.measurable.comp hL).mul
      (EuclideanSpace.proj b).continuous.measurable).aestronglyMeasurable
  let T (K : Compacts (Sp d)) (_ : (K : Set (Sp d)) ⊆ (⊤ : Opens (Sp d))) :
      ContDiffMapSupportedIn (Sp d) ℝ ⊤ K →L[ℝ] ℝ :=
    ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ) (fun f => ∫ y, f (L y) * y b)
      (fun f g => by
        rw [← integral_add (hint K f) (hint K g)]
        simp only [FunLike.coe_add, Pi.add_apply, add_mul])
      (fun c f => by
        rw [smul_eq_mul, ← integral_const_mul]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (by
        obtain ⟨n, hn⟩ := hrad K
        refine ⟨{0}, ∫ y, {y | ‖L y‖ ≤ n}.indicator (fun y => ‖y‖) y, integral_nonneg fun y =>
          indicator_nonneg (fun _ _ => norm_nonneg _) y, fun f => ?_⟩
        rw [Finset.sup_singleton, mul_comm, ← integral_const_mul]
        exact norm_integral_le_of_norm_le ((integrable_weight hL hI n).const_mul _)
          (ae_of_all _ (norm_comp_mul_le hn f b)))
  exact ⟨TestFunction.limitCLM ℝ (fun χ => ∫ y, χ (L y) * y b) T (fun K hK f => rfl), fun χ =>
    ⟨hint ⟨tsupport χ, χ.hasCompactSupport⟩
      (ContDiffMapSupportedIn.of_support_subset χ.contDiff subset_closure), rfl⟩⟩

/-- **The distribution** `⟨ψ e_a ⊗ e_b, M⟩ = -∫ ∂_a ψ(L(y)) y_b dy`, for a measurable `L` with
`∫ |y| 1{|L(y)| ≤ n} dy < ∞` for every `n`. -/
theorem exists_distribution_comp {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hL : Measurable L)
    (hI : ∀ n : ℕ, ∫⁻ y in {y | ‖L y‖ ≤ n}, ‖y‖ₑ ≠ ⊤) :
    ∃ M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      ∀ (ψ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (a b : Fin d),
        Integrable (fun y => fderiv ℝ ψ (L y) (EuclideanSpace.single a 1) * y b) ∧
          M ψ a b = -∫ y, fderiv ℝ ψ (L y) (EuclideanSpace.single a 1) * y b := by
  choose Λ hΛ using exists_functional_comp hL hI
  refine ⟨ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    -(Λ b).comp (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single a 1) :
      TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ →L[ℝ] TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤), fun ψ a b => ?_⟩
  have h := hΛ b ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single a 1) :
      TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ →L[ℝ]
        TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) ψ)
  refine ⟨h.1, ?_⟩
  change -Λ b ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single a 1) :
      TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ →L[ℝ]
        TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) ψ) = _
  rw [h.2]
  congr 2

end MatrixChaos
