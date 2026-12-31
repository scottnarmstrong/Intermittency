module

public import MatrixChaos.Composition.Signed.Limit.Kernel
public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.matPairing
import MatrixChaos.Composition.Signed.Limit.Dist
import MatrixChaos.Composition.Signed.Limit.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod

/-! # The random distribution `M^comp` from the limit field

`sections/07-pf-composition.tex:23`: on the event `{I_n < ∞ ∀ n}` we define
`⟨Φ, M⟩ := ∫ g(φ_∞(y)) · y dy` and `M := 0` on its complement. This is a random distribution, and
`⟨Φ, M⟩ = -∫ G_Φ(φ_∞(y), y) dy` almost surely, for all `Φ` simultaneously.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **The random distribution of a field `L` with locally finite weights.** -/
theorem exists_randomDistribution_comp {L : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : Measurable (Function.uncurry L))
    (hI : ∀ n : ℕ, ∀ᵐ ω ∂P, ∫⁻ y in {y | ‖L ω y‖ ≤ n}, ‖y‖ₑ ≠ ⊤) :
    ∃ M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution M ∧ ∀ᵐ ω ∂P, ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        Integrable (fun y => compLimitKernel Φ (L ω y) y) ∧
          matPairing Φ (M ω) = -∫ y, compLimitKernel Φ (L ω y) y := by
  classical
  let Ω₀ : Set Ω := {ω | ∀ n : ℕ, ∫⁻ y in {y | ‖L ω y‖ ≤ n}, ‖y‖ₑ ≠ ⊤}
  have hΩ₀ : MeasurableSet Ω₀ := by
    have hn : ∀ n : ℕ, Measurable fun ω => ∫⁻ y in {y | ‖L ω y‖ ≤ n}, ‖y‖ₑ := fun n =>
      measurable_lintegral_norm_le hL n
    have : Ω₀ = ⋂ n : ℕ, {ω | ∫⁻ y in {y | ‖L ω y‖ ≤ n}, ‖y‖ₑ ≠ ⊤} := by ext; simp [Ω₀]
    rw [this]
    exact MeasurableSet.iInter fun n => (hn n) (measurableSet_singleton ⊤).compl
  have hLω : ∀ ω, Measurable (L ω) := fun ω => hL.of_uncurry_left
  let M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤ :=
    fun ω => if h : ω ∈ Ω₀ then Classical.choose (exists_distribution_comp (hLω ω) h) else 0
  have hspec : ∀ ω ∈ Ω₀, ∀ (Φ : Fin d → Fin d →
        TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
        Integrable (fun y => compLimitKernel Φ (L ω y) y) ∧
          matPairing Φ (M ω) = -∫ y, compLimitKernel Φ (L ω y) y := by
    intro ω hω Φ
    have h := Classical.choose_spec (exists_distribution_comp (hLω ω) hω)
    have hM : M ω = Classical.choose (exists_distribution_comp (hLω ω) hω) := by simp [M, hω]
    have hint : ∀ i j, Integrable fun y =>
        fderiv ℝ (Φ i j) (L ω y) (EuclideanSpace.single i 1) * y j := fun i j => (h _ i j).1
    have hK : (fun y => compLimitKernel Φ (L ω y) y) = fun y => ∑ j, ∑ i,
        fderiv ℝ (Φ i j) (L ω y) (EuclideanSpace.single i 1) * y j :=
      funext fun y => compLimitKernel_eq Φ _ _
    rw [hK]
    refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint i j, ?_⟩
    have e1 : matPairing Φ (M ω) = ∑ i, ∑ j, -∫ y,
        fderiv ℝ (Φ i j) (L ω y) (EuclideanSpace.single i 1) * y j := by
      rw [hM, matPairing]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h _ i j).2
    have e2 : ∫ y, ∑ j, ∑ i, fderiv ℝ (Φ i j) (L ω y) (EuclideanSpace.single i 1) * y j =
        ∑ j, ∑ i, ∫ y, fderiv ℝ (Φ i j) (L ω y) (EuclideanSpace.single i 1) * y j := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint i j]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => hint i j
    rw [e1, e2]
    simp only [Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have hM0 : ∀ ω, ω ∉ Ω₀ → ∀ Φ, matPairing Φ (M ω) = 0 := fun ω hω Φ => by
    simp [M, hω, matPairing]
  refine ⟨M, fun Φ => ?_, ?_⟩
  · have hmeas : Measurable fun ω => -∫ y, compLimitKernel Φ (L ω y) y :=
      (StronglyMeasurable.integral_prod_right' (f := fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        compLimitKernel Φ (L p.1 p.2) p.2) ((continuous_compLimitKernel Φ).measurable.comp
          (hL.prodMk measurable_snd)).stronglyMeasurable).measurable.neg
    have e : (fun ω => matPairing Φ (M ω)) =
        Ω₀.indicator fun ω => -∫ y, compLimitKernel Φ (L ω y) y := by
      funext ω
      by_cases hω : ω ∈ Ω₀
      · simp [Set.indicator_of_mem hω, (hspec ω hω Φ).2]
      · simp [Set.indicator_of_notMem hω, hM0 ω hω Φ]
    rw [e]
    exact hmeas.indicator hΩ₀
  · filter_upwards [ae_all_iff.2 hI] with ω hω Φ using hspec ω (fun n => hω n) Φ

end MatrixChaos
