module

public import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-! # The test in the neighbouring-cube minimum principle

For a nonnegative function on a cube, the positive difference with a
zero-trace function is an admissible test. When the two functions are
ordered on the support of the forcing, that forcing vanishes against the
test. This is the test used in `sections/06-floor.tex:137–139`. -/

public section

open MeasureTheory Filter Homogenization
open SpontaneousStochasticity.Resolvent DivergenceFormProcess.Form

namespace LagrangianIntermittency

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- Admissibility and annihilation of the forcing for the positive difference
test, when the zero-trace function is below the positive function on the
load set. -/
theorem floor_positiveDifference_test (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    (u : H1Function U) (w : H10Function U)
    (hu : ∀ᵐ x ∂volume.restrict U, 0 ≤ u x)
    {E : Set (Vec d)} (hE : MeasurableSet E)
    (hle : ∀ᵐ x ∂volume.restrict E, w.toH1Function x ≤ u x) (c : ℝ) :
    ∃ φ : H10Function U,
      φ.toH1Function.toFun = (fun x => max (w.toH1Function x - u x) 0) ∧
        (∫ x in U, E.indicator (fun _ => c) x * φ.toH1Function x) = 0 := by
  obtain ⟨φ, hφ⟩ := killedWeak_restricted_test hU hU hne (Set.Subset.rfl) u w hu
  refine ⟨φ, hφ, ?_⟩
  have he := (ae_restrict_iff' (μ := volume) hE).1 hle
  calc
    _ = ∫ _ : Vec d in U, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_mono Measure.restrict_le_self he] with x hx
      by_cases hm : x ∈ E
      · rw [congrFun hφ x, max_eq_right (sub_nonpos.mpr (hx hm)), mul_zero]
      · rw [Set.indicator_of_notMem hm, zero_mul]
    _ = 0 := integral_zero _ _

namespace Floor.Neighbour.Internal

/-- The indicator comparison given a weak minimum principle with forcing
nonpositive on the superlevel set. -/
theorem comparison_of_nonposOnPositive (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    {a : CoeffField d} (u : H1Function U) (w : H10Function U)
    (hu : ∀ᵐ x ∂volume.restrict U, 0 ≤ u x)
    {E : Set (Vec d)} (hE : MeasurableSet E)
    (hle : ∀ᵐ x ∂volume.restrict E, w.toH1Function x ≤ u x) (c : ℝ)
    (hy : IsScalarForcedWeakSolution a U (E.indicator (fun _ => c)) (w.toH1Function - u))
    (hmax : ∀ (y : H1Function U) (f : Vec d → ℝ), IsScalarForcedWeakSolution a U f y →
      (∀ᵐ x ∂volume.restrict U, 0 < y x → f x ≤ 0) →
      MemH10 U (fun x => max (y x) 0) → ∀ᵐ x ∂volume.restrict U, y x ≤ 0) :
    ∀ᵐ x ∂volume.restrict U, w.toH1Function x ≤ u x := by
  let y := w.toH1Function - u
  obtain ⟨φ, hφ, -⟩ := floor_positiveDifference_test hU hne u w hu hE hle c
  have htrace : MemH10 U (fun x => max (y x) 0) :=
    ⟨φ, by simpa only [y, H1Function.sub_toFun] using hφ⟩
  have he := (ae_restrict_iff' (μ := volume) hE).1 hle
  have hf : ∀ᵐ x ∂volume.restrict U, 0 < y x → E.indicator (fun _ => c) x ≤ 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self he] with x hx hyx
    have hc : x ∉ E := fun hmem => by
      have h := hx hmem
      change 0 < (w.toH1Function - u).toFun x at hyx
      rw [H1Function.sub_toFun] at hyx
      exact (not_lt_of_ge (sub_nonpos.mpr h)) hyx
    rw [Set.indicator_of_notMem hc]
  filter_upwards [hmax y _ hy hf htrace] with x hx
  change (w.toH1Function - u).toFun x ≤ 0 at hx
  rw [H1Function.sub_toFun] at hx
  exact sub_nonpos.mp hx

end Floor.Neighbour.Internal

end LagrangianIntermittency
