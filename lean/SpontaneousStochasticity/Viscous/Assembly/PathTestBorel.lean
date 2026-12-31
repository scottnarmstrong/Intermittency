module

public import SpontaneousStochasticity.Pathtest.Tests
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Data.PNat.Basic
import SpontaneousStochasticity.Pathtest.Family
import SpontaneousStochasticity.Pathtest.Separation
import SpontaneousStochasticity.Viscous.Assembly.ProbabilityStandardBorel
import SpontaneousStochasticity.Viscous.Assembly.ProbabilityBorel
import MarkovProcess.Path.Polish

/-! # The separating Laplace tests detect joint weak Borel measurability -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory Pathtest Set
open scoped BoundedContinuousFunction ZeroAtInfty

/-- Borel measurability of the bounded continuous Laplace test expectations
implies weak Borel measurability of the law. -/
theorem measurable_pathLaw_of_pathTests {S : Type*} [MeasurableSpace S] {d : ℕ}
    {P : S → PathLaw d}
    (hP : ∀ (k : ℕ+) (n : Fin k → ℕ+) (f : Fin k → C₀(Vec d, ℝ)),
      Measurable (fun s => ∫ w, pathTest (fun i => ((n i : ℕ) : ℝ))
        (fun i => (f i).toBCF) w ∂(P s).toMeasure)) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) P := by
  obtain ⟨V, hVc, hV, _⟩ := exists_countable_dense_pathTestData d
  let I := Σ k : ℕ+, (Fin k → ℕ+) × (Fin k → V)
  have : Countable I := countable_pathTestIndex V hVc
  let T (a : I) := pathTestBCF (fun i => ((a.2.1 i : ℕ) : ℝ))
    (fun i => Nat.cast_pos.mpr (a.2.1 i).pos) (fun i => (a.2.2 i).1.toBCF)
  let Φ (Q : PathLaw d) (a : I) := ∫ w, T a w ∂Q.toMeasure
  have hΦ : Function.Injective Φ := by
    intro Q₁ Q₂ h
    apply pathLaw_eq_of_pathTests V hV Q₁ Q₂
    intro k n f
    exact congrFun h (⟨k, n, f⟩ : I)
  have hmΦ : Measurable Φ := by
    apply Measurable.of_eval
    intro a
    have hm : @Measurable _ _ (borel (PathLaw d)) inferInstance (fun Q => Φ Q a) := by
      let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
      have : BorelSpace (PathLaw d) := ⟨rfl⟩
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T a)).measurable
    exact hm.comp (measurable_probabilityMeasure_weakBorel measurable_id)
  have : StandardBorelSpace (PathLaw d) := viscous_standardBorelSpace_probabilityMeasure
  have hcomp : Measurable (Φ ∘ P) :=
    Measurable.of_eval fun a : I => hP a.1 a.2.1 (fun i => (a.2.2 i).1)
  exact measurable_probabilityMeasure_weakBorel ((hmΦ.measurableEmbedding hΦ).measurable_comp_iff.mp hcomp)

end SpontaneousStochasticity.Viscous
