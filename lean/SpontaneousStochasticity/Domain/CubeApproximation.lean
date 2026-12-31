module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Invariance.InviscidMeasure
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Killedgraph.Resolvent
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.PathModulus.FutureLaw
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Unit viscous Dirichlet resolvents on centered cubes -/

public section

namespace SpontaneousStochasticity.Domain

open DivergenceFormProcess.Form Filter Homogenization MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Closed Interfaces.Event Interfaces.Killedgraph Interfaces.Oplimit
open ZeroTraceSobolev
open scoped Topology

/-- On the common closed-cube event, the viscous Dirichlet resolvents converge
strongly to the unit path generator resolvent and have the two bounds in
sections/10-currents.tex:459–464. The weak equation is in the positive
Dirichlet form convention with source `f - v`. -/
theorem domain_approx_cube {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (M : ℕ+) (f u : ScalarL2 (triadicCube d M : Set (Vec d)))
    (hu : isKilledGraphResolvent (L j) (triadicCube d M) 1 f u) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
    let k : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
    let v := fun ν : Ioi (0 : ℝ) =>
      killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 zero_le_one f
    Tendsto (fun ν => toL2 (v ν)) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
    ∀ ν, ∃ w : H10Function Q, ofH10Function w = v ν ∧
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x) Q
        (fun x => f x - w.toH1Function.toFun x) w.toH1Function ∧
      ‖toL2 (v ν)‖ ≤ ‖f‖ ∧ 2 * ν.1 * ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  intro Q k v
  let lam : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let Astar := A ∩ Acc
  let hStarReg : Astar ⊆ OmegaReg d gamma := inter_subset_left.trans hAreg
  let Lstar (s : Astar) := L ⟨s.1, s.2.1⟩
  let s : Astar := ⟨j.1, j.2, hj⟩
  have hsign : SignInvariant Astar := fun p => and_congr (hL.1 p) (hAccSign p)
  have hsel : selectedOnEvent hd hg hStarReg Lstar := by
    intro w
    exact LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg
      (Viscous.livePathLawFor_isViscousPathFamily hd hg) hL ⟨w.1, w.2.1⟩
  have hcompact (w : Astar) :
      Interfaces.Markov.selectedCompactUniform hd hg ⟨w.1, hStarReg w.2⟩ (Lstar w) :=
    hL.2.2.2 ⟨w.1, w.2.1⟩
  have hcur : s.1 ∈ omegaCur gamma (fun _ => univ) Acc Astar univ :=
    ⟨⟨⟨⟨k.2, mem_iInter.mpr fun _ => mem_univ _⟩, hj⟩, s.2⟩, mem_univ _⟩
  obtain ⟨R, _, hR, _⟩ := Killedgraph.killedgraph_dirichlet_limit hd hg hAcc k hj M lam
  have hgraph := Killedgraph.killedGraphResolventStmt_cond Invariance.dissInvarianceStmt_cond
    PathModulus.limitMarkovFutureLawStmt_cond d hd gamma hg P (fun _ => univ)
      Acc Acc Astar univ hStarReg Lstar hsign hsel hcompact hAcc inter_subset_right
      s hcur false M 1 one_pos R hR
  have huR : u = R f := (hgraph.2.2.2 f u).mp hu
  refine ⟨huR ▸ hR f, fun ν => ?_⟩
  obtain ⟨w, hw, hweak⟩ := killedResolvent_exists_weak_lift hg k 0 ((3 : ℝ) ^ M.val)
    ν.2 zero_le_one f
  simp only [one_mul] at hweak
  have hbounds := killedWeak_l2_bounds (Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val))
    ν.2 (lam := 1) one_pos (.of_forall (Viscous.anchoredStream_skew hg k)) f w (by simpa only [one_mul] using hweak)
  have hEq : ofH10Function w = v ν := hw
  refine ⟨w, hEq, hweak, ?_, ?_⟩
  · rw [← hEq, toL2_ofH10Function]
    simpa only [inv_one, one_mul] using! hbounds.1
  · have h := hbounds.2
    norm_num at h
    calc
      2 * ν.1 * ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2 =
          2 * (ν.1 * ‖w.toH1Function.gradToHilbertVectorL2‖ ^ 2) := mul_assoc _ _ _
      _ ≤ 2 * (1 / 4 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ ‖f‖ ^ 2 := by nlinarith only [sq_nonneg ‖f‖]

end SpontaneousStochasticity.Domain
