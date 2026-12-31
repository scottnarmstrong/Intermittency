module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Current.BoundedRecovery
import SpontaneousStochasticity.Current.Divergence
import SpontaneousStochasticity.Current.RecoveryLimits
import SpontaneousStochasticity.Current.ResolventInputs
import SpontaneousStochasticity.Current.TestPairing

/-! # The negative divergence of the intrinsic limit current -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Homogenization Interfaces Interfaces.Current Interfaces.Occupation
open Interfaces.Oplimit MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal

/-- The intrinsic current has negative divergence equal to the weak source
limit (`sections/10-currents.tex:344`). The divergence can be identified
using recovery at the bounded dyadic viscosities for the same limit pair. -/
theorem currentsLimitDivergenceStmt_cond : currentsLimitDivergenceStmt := by
  intro d _ hd gamma hg P kappa _ cells Acc Aop Astar Adiss hAcc hAop hCell j hj reverse sample
    M Q u w nu given hgiven J hJ phi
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
  have hfin := current_limit_form_finite hg cells Aop Astar Adiss j hj reverse M 1 hlam
    Rpos R S hpos hR hS' u w nu given hgiven
  obtain ⟨trial, B, hB, hv, hw, henergy, hres⟩ := current_recover_bounded_dyadic hg
    cells Aop Astar Adiss j hj reverse M 1 hlam hmono Rpos R S hpos hR hS' u w hfin
  have hcurrent := current_bounded_dyadic_isCurrentLimit hg j reverse M indices
    hKbar hindices u w trial B hB hv hw henergy hres J hJ
  apply current_limit_negativeDivergence hcurrent _ phi
  intro f
  exact current_pairing_tendsto (Lp.memLp f) hw

end SpontaneousStochasticity.Current
