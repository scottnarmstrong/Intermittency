module

public import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.Closed.EventSupport

/-! # The nested zero-viscosity resolvent on a triadic cube -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MeasureTheory Resolvent Set
open scoped BoundedContinuousFunction Topology ZeroAtInfty

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (h : Interfaces.Gridselect.killedResolventsConverge hd hg j) (M : ℕ+)

include h in
private theorem selection_zero_step_existsUnique (lam : Ioi (0 : ℝ))
    (f : C₀(triadicCube d M, ℝ)) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃! v, Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0
      (pow_pos zero_lt_three M.val) lam (selectionCubeLoad 0 (3 ^ M.val) f.toBCF) [] v := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨v, _, load, hload, hv⟩ := h M lam f
  have he : load = selectionCubeLoad 0 (3 ^ M.val) f.toBCF :=
    Subtype.ext (Lp.ext (hload.trans (selectionCubeLoad_ae 0 (3 ^ M.val) f.toBCF).symm))
  rw [← he]
  refine ⟨_, hv, fun u hu => ?_⟩
  let : (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact tendsto_nhds_unique hu.1 hv.1

/-- The single zero-viscosity resolvent of a C₀ datum, represented on the
closed cube with zero boundary values. -/
noncomputable def selectionZeroStep (lam : Ioi (0 : ℝ)) (f : C₀(triadicCube d M, ℝ)) :
    {v : C(closure (triadicCube d M : Set (Vec d)), ℝ) //
      ∀ x : closure (triadicCube d M : Set (Vec d)), (x : Vec d) ∉ triadicCube d M → v x = 0} :=
  let hv := selection_zero_step_existsUnique hd hg j h M lam f
  ⟨Classical.choose hv, (Classical.choose_spec hv).1.2⟩

/-- Characterization of the zero step by the closed-cube sup-norm limit. -/
theorem selectionZeroStep_spec (lam : Ioi (0 : ℝ)) (f : C₀(triadicCube d M, ℝ)) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeIterateLimit hd hg j false 0
      (pow_pos zero_lt_three M.val) lam (selectionCubeLoad 0 (3 ^ M.val) f.toBCF) []
      (selectionZeroStep hd hg j h M lam f).1 := by
  unfold selectionZeroStep
  exact (Classical.choose_spec (selection_zero_step_existsUnique hd hg j h M lam f)).1

/-- The zero-viscosity killed iterate is the nested composition of the single
zero steps with the given multipliers, as in `sections/08-limit.tex:28`. -/
@[expose] noncomputable def selectionZeroIterate :
    Ioi (0 : ℝ) → C₀(triadicCube d M, ℝ) →
    List (Ioi (0 : ℝ) × C₀(triadicCube d M, ℝ)) →
    {v : C(closure (triadicCube d M : Set (Vec d)), ℝ) //
      ∀ x : closure (triadicCube d M : Set (Vec d)), (x : Vec d) ∉ triadicCube d M → v x = 0}
  | lam, f, [] => selectionZeroStep hd hg j h M lam f
  | lam, f, (l, g) :: tail =>
    let v := selectionZeroIterate l g tail
    selectionZeroStep hd hg j h M lam
      (f * (show C₀(triadicCube d M, ℝ) from selectionRestrictZero 0 (3 ^ M.val) v.1 v.2))

end SpontaneousStochasticity.LimitSelection
