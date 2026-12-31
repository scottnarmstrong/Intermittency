module

public import LagrangianIntermittency.Continuity.Closed.Main
public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-!
# Existence of the continuous representative on a cube

For a continuous coefficient field with symmetric part `ν • 1`, the continuity up to the boundary of
`licont_continuous_solution_cube` is pasted with `ℓ_ξ` off the cube: the result is a continuous
function on `ℝ^d` equal to `ℓ_ξ` off the cube and to `solutionFun` a.e. on it.
-/

public section

namespace LagrangianIntermittency.Continuity

open AnomalousScaling Homogenization MeasureTheory LagrangianIntermittency

variable {d : ℕ}

/-- **Existence of the continuous representative on a cube** for a continuous field with symmetric
part `ν • 1`. -/
theorem lirep_exists_cube [NeZero d] (hd : 2 ≤ d) (x : Vec d) (l : ℤ) {ν : ℝ} (hν : 0 < ν)
    {a : CoeffField d} (hsymm : ∀ y, symmPart (a y) = ν • (1 : Mat d))
    (hcont : Continuous fun y ↦ a y - ν • (1 : Mat d)) (ha : IsUniformlyElliptic (cube x l) a)
    (ξ : Vec d) : ∃ u, IsContinuousRep (cube x l) (cube_isDomain x l) a ha ξ u := by
  classical
  obtain ⟨v, hvc, hvb, hva⟩ := licont_continuous_solution_cube hd x l hν hsymm hcont ha ξ
  have hU : IsOpen (cube x l) := (cube_isDomain x l).1
  have hℓ : Continuous fun y : Vec d ↦ vecDot ξ y :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  set u : Vec d → ℝ := fun y ↦ if y ∈ cube x l then v y else vecDot ξ y with hu
  have hcl : ContinuousOn u (closure (cube x l)) := by
    refine hvc.congr fun y hy ↦ ?_
    by_cases hyU : y ∈ cube x l
    · simp [hu, hyU]
    · simp [hu, hyU, hvb y ⟨hy, hyU⟩]
  have hco : ContinuousOn u (cube x l)ᶜ := by
    refine hℓ.continuousOn.congr fun y hy ↦ ?_
    simp [hu, show y ∉ cube x l from hy]
  refine ⟨u, ?_, fun y hy ↦ by simp [hu, hy], ?_⟩
  · rw [← continuousOn_univ]
    have : (Set.univ : Set (Vec d)) = closure (cube x l) ∪ (cube x l)ᶜ := by
      rw [eq_comm, Set.eq_univ_iff_forall]
      exact fun y ↦ by
        by_cases h : y ∈ cube x l
        · exact Or.inl (subset_closure h)
        · exact Or.inr h
    rw [this]
    exact hcl.union_of_isClosed hco isClosed_closure hU.isClosed_compl
  · refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hva] with y hy hyU
    simp [hu, hyU, hy hyU]

end LagrangianIntermittency.Continuity
