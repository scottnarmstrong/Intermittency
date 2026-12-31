module

public import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Smoothrate.Event
import SpontaneousStochasticity.Smoothrate.UnitDiscount
import SpontaneousStochasticity.Smoothrate.Discount

/-! # The common-event operator rate used by the smoothing upgrade -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set
open Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev

/-- The conditional operator rate of lines 560–568, conditional on `l.strong.rate` (signed pairing),
`p.closed.cube`, `p.closed.cube` (strong operator), and `p.rate`. The latter three inputs supply the
closed-cube event, the strong limits, and the admissible exponent, respectively, over which the
statement on the operator rate quantifies. -/
theorem operatorRateStmt_cond
    (h_signed : Interfaces.Strongrate.strongRateSignedPairingStmt)
    (_h_closed : Interfaces.Closed.closedCubeStmt)
    (_h_strong : Interfaces.Closed.closedCubeStrongOperatorStmt)
    (_h_rate : Interfaces.Bilinear.rateStmt) :
    operatorRateStmt := by
  intro d hd cstar hcstar kappa hk
  let inst : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨gamma0, hgamma0, hcap, hevent⟩ := operatorRateEventStmt_cond h_signed d hd cstar hcstar kappa hk
  refine ⟨gamma0, hgamma0, hcap, ?_⟩
  intro gamma hg hsmall P hP Ecc hEcc
  obtain ⟨Eop, hEop⟩ := hevent gamma hg hsmall P hP Ecc hEcc
  refine ⟨Eop, hEop, ?_⟩
  intro j hj M adjoint j' z r Q R hR hSmooth lam S hS
  have hd' := Nat.zero_lt_two.trans_le hd
  obtain ⟨C, hC, hunit⟩ :=
    smoothrate_unit_discount hd' hg P kappa hk.1 hEop j hj M adjoint R hR hSmooth
  let a := 1 + |1 - (lam : ℝ)| * (lam : ℝ)⁻¹
  refine ⟨a ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro nu hnu f
  let T := smoothrateViscousOperator hg j' z r nu lam
  let U := smoothrateViscousOperator hg j' z r nu ⟨1, one_pos⟩
  have hother : ‖T - S‖ ≤ a ^ 2 * ‖U - R‖ :=
    (smoothrate_discount_transfer hg j' z r lam R S hR hS nu).2.2.2
  rw [← smoothrateViscousOperator_apply hg j' z r nu lam f]
  change ‖(T - S) f‖ ≤ _
  refine (T - S).le_of_opNorm_le ?_ f
  exact hother.trans ((mul_le_mul_of_nonneg_left (hunit nu hnu) (sq_nonneg a)).trans_eq (by ring))

end SpontaneousStochasticity.Smoothrate
