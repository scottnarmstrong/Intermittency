module

public import SpontaneousStochasticity.Pathtest.Tests
public import MarkovProcess.Semigroup.PositiveShift
import SpontaneousStochasticity.Pathtest.Family
import SpontaneousStochasticity.Pathtest.KilledError
import SpontaneousStochasticity.Pathtest.Separation

/-! # Viscous path tests with positive shifts -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Pathtest
open scoped BoundedContinuousFunction

variable {d k : ℕ}

/-- Restrict bounded continuous data along the inclusion of a subset. -/
@[expose] def restrictBCF (U : Set (Vec d)) (f : Vec d →ᵇ ℝ) : U →ᵇ ℝ :=
  f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩

/-- The killed test applied to the restrictions of ambient data. -/
noncomputable abbrev viscousPathTest (U : Set (Vec d)) (lam : Fin k → PositiveShift)
    (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) : ℝ :=
  killedPathTest U (fun i ↦ lam i) (fun i ↦ restrictBCF U (f i)) w

theorem measurable_viscousPathTest {U : Set (Vec d)} (hU : IsOpen U)
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) :
    Measurable (viscousPathTest U lam f) :=
  measurable_killedPathTest hU _ _

theorem viscousPathTest_univ (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    viscousPathTest univ lam f w = pathTest (fun i ↦ lam i) f w :=
  killedPathTest_univ _ f w

/-- Positive integer discounts separate laws on Euclidean continuous paths. -/
theorem pathLaw_ext_of_positiveIntegralDiscountTests {P P' : PathLaw d}
    (h : ∀ (k : ℕ) (n : Fin k → ℕ) (f : Fin k → Vec d →ᵇ ℝ),
      (∫ w, viscousPathTest univ (fun i ↦ ⟨(n i : ℝ) + 1, by change 0 < (n i : ℝ) + 1; positivity⟩) f w ∂P.toMeasure) =
      ∫ w, viscousPathTest univ (fun i ↦ ⟨(n i : ℝ) + 1, by change 0 < (n i : ℝ) + 1; positivity⟩) f w ∂P'.toMeasure) :
    P = P' := by
  obtain ⟨V, _, hV, _⟩ := exists_countable_dense_pathTestData d
  apply pathLaw_eq_of_pathTests V hV P P'
  intro k n g
  have hn (i : Fin (k : ℕ)) : (((n i : ℕ) - 1 : ℕ) : ℝ) + 1 = ((n i : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (n i).pos
  simpa only [viscousPathTest_univ, hn] using
    h k (fun i ↦ (n i : ℕ) - 1) (fun i ↦ (g i).1.toBCF)

end SpontaneousStochasticity.Viscous
