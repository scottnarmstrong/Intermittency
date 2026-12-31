module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Current.EqualLoad
import SpontaneousStochasticity.Twoform.TwoLoads
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Legendre

/-! # The resolvent data on the common closed-cube event -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Interfaces Interfaces.Current Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform MeasureTheory Resolvent Set
open scoped Topology

private theorem current_viscosity_neBot :
    (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  apply comap_neBot
  intro t ht
  obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem (inter_mem ht (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))
  exact ⟨⟨x, hx⟩, hxt⟩

/-- The two sign choices are interchanged by negating the shell sequence. -/
theorem current_negate_signed_sample {d : ℕ} {gamma : ℝ} (j : OmegaReg d gamma) (reverse : Bool) :
    killedNegateSample (if reverse then killedNegateSample j else j) =
      if !reverse then killedNegateSample j else j := by
  cases reverse
  · rfl
  · apply Subtype.ext
    funext l
    apply ShellField.ext
    intro x
    simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, killedNegateSample,
      ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- The positive-viscosity operator is determined by its weak Dirichlet solution. -/
theorem current_existsUnique_viscous_operator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (M : ℕ+)
    (lam nu : Ioi (0 : ℝ)) :
    ∃! R, isViscousKilledOperator hg j M lam.1 lam.2.le nu R := by
  obtain ⟨R, _, hR⟩ := Strongrate.strongrate_exists_resolvent_operator hg j 0
    ((3 : ℝ) ^ M.val) nu lam
  refine ⟨R, hR, fun S hS => ?_⟩
  ext f : 1
  exact (hS f).trans (hR f).symm

/-- At every positive discount on the common closed-cube event, the signed
resolvent has a unique strong limit. The event already supplies the dense
set of continuous loads, so this statement needs no second shell-law premise. -/
theorem current_existsUnique_inviscid_operator {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {Acc : Set (ShellSequence d)}
    (hAcc : Closed.isClosedCubeEvent hd hg P Acc) (j : OmegaReg d gamma) (hj : j.1 ∈ Acc)
    (reverse : Bool) (M : ℕ+) (lam : Ioi (0 : ℝ)) :
    let sample := if reverse then killedNegateSample j else j
    let H := ScalarL2 (triadicCube d M : Set (Vec d))
    ∃! R : H →L[ℝ] H, Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) lam R := by
  intro sample H
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
  have hconv (f : KilledBoundedLoad Q) (v : C(closure Q, ℝ))
      (_ : ∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0)
      (hf : f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension v) :
      ∃ u, Closed.isClosedCubeIterateLimit hd hg j reverse 0 (pow_pos zero_lt_three M.val)
        lam f [] u := by
    have he := hAcc.2.2.2 j hj (M.val : ℤ) (fun _ => 0) 0
    have hz : (fun _ : Fin d => (3 : ℝ) ^ ((M.val : ℤ) - 2) * ((0 : ℤ) : ℝ)) = (0 : Vec d) := by
      funext i
      simp only [Int.cast_zero, mul_zero]
      rfl
    dsimp only at he
    rw [hz] at he
    simp only [zpow_natCast] at he
    obtain ⟨u, hu⟩ := (he lam Fin.elim0 f Fin.elim0 ⟨v, hf⟩ (fun i => nomatch i) reverse).exists
    rw [List.ofFn_zero] at hu
    exact ⟨u, hu⟩
  obtain ⟨R, ⟨_, hR, _⟩, _⟩ := Closed.closedCubeStrongL2Stmt_cond d hd gamma hg j reverse M lam hconv
  let := current_viscosity_neBot
  refine ⟨R, hR, fun S hS => ?_⟩
  ext f : 1
  exact tendsto_nhds_unique (X := ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ M.val))) (hS f) (hR f)

private theorem current_mem_closed_event {d : ℕ} {gamma : ℝ}
    {cells : ℕ+ → Set (ShellSequence d)} {Acc Aop Astar Adiss : Set (ShellSequence d)}
    (hsub : Aop ⊆ Acc) {j : OmegaReg d gamma}
    (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) : j.1 ∈ Acc :=
  hsub hj.1.1.2

/-- The signed strong-limit operator in the interface characterizes
the equality case of the relaxation (`sections/02-ideas.tex:320`). -/
theorem currentsIiiStmt_cond : currentsIiiStmt := by
  intro d _ hd gamma hg P cells Acc Aop Astar Adiss hAcc hsub j hj reverse M lam hlam sample H
    R hR u w
  classical
  have hjAcc := current_mem_closed_event hsub hj
  obtain ⟨S, hS, _⟩ := current_existsUnique_inviscid_operator hd hg hAcc j hjAcc (!reverse) M
    ⟨lam, hlam⟩
  let Rpos (nu : Ioi (0 : ℝ)) :=
    Classical.choose (current_existsUnique_viscous_operator hg sample M ⟨lam, hlam⟩ nu)
  have hpos nu : isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu) :=
    (Classical.choose_spec (current_existsUnique_viscous_operator hg sample M ⟨lam, hlam⟩ nu)).1
  have hS' : Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
      ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S := by
    change Closed.isStrongKilledResolventLimit hg
      (killedNegateSample (if reverse then killedNegateSample j else j)) _ _ _ _
    rw [current_negate_signed_sample]
    exact hS
  exact currents_equal_load_graph_cond SpontaneousStochasticity.Twoform.loadsFormStmt_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS' u w

end SpontaneousStochasticity.Current
