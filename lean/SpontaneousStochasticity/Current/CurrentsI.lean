module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.ArbitraryViscosities
import SpontaneousStochasticity.Current.BoundedRecovery
import SpontaneousStochasticity.Current.DistributionLimit
import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Current.ResolventInputs
import SpontaneousStochasticity.Current.Variational
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Legendre
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.TwoLoads

/-! # The weak liminf bound and the intrinsic limit current -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Filter Homogenization Interfaces Interfaces.Current Interfaces.Occupation Interfaces.Oplimit Interfaces.Twoform
open MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

/-- A finite-form potential component determines exactly one intrinsic
distribution, constructed by the bounded dyadic recovery
(`sections/10-currents.tex:313–324`). -/
theorem current_existsUnique_intrinsic_current_of_finite_form {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {indices : ℕ → ℕ} (hmono : StrictMono indices) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
    (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
    Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ u w : H, twoLoadConjugate (twoLoadOperator lam R S) (WithLp.toLp 2 (u, lam⁻¹ • w)) < ⊤ →
      ∃! J, isLimitCurrent hg sample u J := by
  intro sample Q H Rpos R S hpos hR hS u w hfin
  obtain ⟨recov, B, hB, hv, hw, henergy, hres⟩ := current_recover_bounded_dyadic hg
    cells Aop Astar Adiss j hj reverse M lam hlam hmono Rpos R S hpos hR hS u w hfin
  obtain ⟨J, hJ, _⟩ := current_exists_intrinsic_current hg j reverse M indices hKbar hindices
    u w recov B hB hv hw henergy hres
  refine ⟨J, hJ, fun J' hJ' => ?_⟩
  funext i
  apply ContinuousLinearMap.ext
  intro psi
  exact tendsto_nhds_unique
    (hJ' i psi current_bump (fun _ he => current_bump_rOut he))
    (hJ i psi current_bump (fun _ he => current_bump_rOut he))

private theorem current_limit_at_bounded_energy {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {indices : ℕ → ℕ} (hmono : StrictMono indices) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
    (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
    Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ (u w : H) (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
      IsBoundedEnergyTrialSequence hg sample u w nu trial →
      ∃! J, isLimitCurrent hg sample u J := by
  intro sample Q H Rpos R S hpos hR hS u w nu trial htrial
  have hfin := current_limit_form_finite hg cells Aop Astar Adiss j hj reverse M lam hlam
    Rpos R S hpos hR hS u w nu trial htrial
  exact current_existsUnique_intrinsic_current_of_finite_form hg cells Aop Astar Adiss j hj
    reverse M lam hlam hmono hKbar hindices Rpos R S hpos hR hS u w hfin

/-- Bounded energy determines exactly one intrinsic limit current. -/
theorem limitCurrentExistsUniqueStmt_proved : limitCurrentExistsUniqueStmt := by
  intro d _ hd gamma hg P kappa _ cells Acc Aop Astar Adiss hAcc hAop hCell j hj reverse sample
    M u w nu trial htrial
  classical
  have hjAcc : j.1 ∈ Acc := hAop.2.2.1 hj.1.1.2
  have hjCell : j.1 ∈ cells M := Set.mem_iInter.mp hj.1.1.1.2 M
  obtain ⟨_, hliminf, _, _⟩ := hCell M j hjCell
  obtain ⟨Kbar, indices, hKbar, hmono, hindices⟩ := cellprob_bounded_dyadic_subsequence hliminf
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨R, hR, _⟩ := current_existsUnique_inviscid_operator hd hg hAcc j hjAcc reverse M ⟨1, hlam⟩
  obtain ⟨S, hS, _⟩ := current_existsUnique_inviscid_operator hd hg hAcc j hjAcc (!reverse) M ⟨1, hlam⟩
  let Rpos (v : {r : ℝ // 0 < r}) :=
    Classical.choose (current_existsUnique_viscous_operator hg sample M ⟨1, hlam⟩ v)
  have hpos v : isViscousKilledOperator hg sample M 1 hlam.le v (Rpos v) :=
    (Classical.choose_spec (current_existsUnique_viscous_operator hg sample M ⟨1, hlam⟩ v)).1
  have hS' : Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
      ((3 : ℝ) ^ M.val) ⟨1, hlam⟩ S := by
    change Closed.isStrongKilledResolventLimit hg
      (killedNegateSample (if reverse then killedNegateSample j else j)) _ _ _ _
    rw [current_negate_signed_sample]
    exact hS
  exact current_limit_at_bounded_energy hg cells Aop Astar Adiss j hj
    reverse M 1 hlam hmono hKbar hindices Rpos R S hpos hR hS' u w nu trial htrial

/-- The weak liminf and distributional convergence in
`sections/02-ideas.tex:310–318`. Conditional on `e.operator.rate`. -/
theorem currentsIStmt_cond (h_operatorRate : operatorRateLemmaStmt) : currentsIStmt := by
  intro d _ hd gamma hg P kappa hkappa cells Acc Aop Astar Adiss hAcc hAop hCell j hj reverse sample
    M lam hlam Q H nu trial u w hnu hweak energy
  classical
  have hjAcc : j.1 ∈ Acc := hAop.2.2.1 hj.1.1.2
  let pos (a : ℝ) : {r : ℝ // 0 < r} := if h : 0 < a then ⟨a, h⟩ else ⟨1, zero_lt_one⟩
  let Rpos (a : ℝ) (v : {r : ℝ // 0 < r}) : H →L[ℝ] H :=
    Classical.choose (current_existsUnique_viscous_operator hg sample M (pos a) v)
  let Rzero (a : ℝ) : H →L[ℝ] H :=
    Classical.choose (current_existsUnique_inviscid_operator hd hg hAcc j hjAcc reverse M (pos a))
  have hpos (a : ℝ) (ha : 0 < a) (v : {r : ℝ // 0 < r}) :
      isViscousKilledOperator hg sample M a ha.le v (Rpos a v) := by
    have hh := (Classical.choose_spec (current_existsUnique_viscous_operator hg sample M (pos a) v)).1
    simp only [pos, dite_eq_left ha] at hh
    simpa only [Rpos, pos, dite_eq_left ha] using hh
  have hzero (a : ℝ) (ha : 0 < a) :
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨a, ha⟩ (Rzero a) := by
    have hh : Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) (pos a) (Rzero a) :=
      (Classical.choose_spec
        (current_existsUnique_inviscid_operator hd hg hAcc j hjAcc reverse M (pos a))).1
    rwa [show pos a = ⟨a, ha⟩ by simp only [pos, dite_eq_left ha]] at hh
  obtain ⟨S, hS, _⟩ := current_existsUnique_inviscid_operator hd hg hAcc j hjAcc (!reverse) M ⟨lam, hlam⟩
  have hS' : Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
      ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S := by
    change Closed.isStrongKilledResolventLimit hg
      (killedNegateSample (if reverse then killedNegateSample j else j)) _ _ _ _
    rw [current_negate_signed_sample]
    exact hS
  refine ⟨currents_variational_liminf_cond SpontaneousStochasticity.Twoform.loadsFormStmt_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond hg cells Aop Astar Adiss j hj reverse M lam hlam
    (Rpos lam) (Rzero lam) S (hpos lam hlam) (hzero lam hlam) hS' nu trial u w hnu hweak, ?_⟩
  intro henergy
  have htrial : IsBoundedEnergyTrialSequence hg sample u w nu trial := ⟨hnu, henergy, hweak⟩
  have hjCell : j.1 ∈ cells M := Set.mem_iInter.mp hj.1.1.1.2 M
  obtain ⟨_, hliminf, _, _⟩ := hCell M j hjCell
  obtain ⟨Kbar, indices, hKbar, hmono, hindices⟩ := cellprob_bounded_dyadic_subsequence hliminf
  obtain ⟨J, hJ, _⟩ := current_limit_at_bounded_energy hg cells Aop Astar Adiss j hj reverse M lam hlam
    hmono hKbar hindices (Rpos lam) (Rzero lam) S (hpos lam hlam) (hzero lam hlam) hS' u w nu trial htrial
  exact ⟨J, hJ, currents_arbitrary_limit_cond h_operatorRate hd hg P hkappa cells Acc Aop Astar Adiss
    hAcc hAop hCell j hj reverse M lam hlam hmono hKbar hindices Rpos Rzero hpos hzero S hS'
    u w nu trial htrial J hJ⟩

end SpontaneousStochasticity.Current
