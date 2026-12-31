module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.CurrentOperatorLimit.Smoothing
import SpontaneousStochasticity.Closed.StrongL2
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Smoothrate.Discount
import SpontaneousStochasticity.Smoothrate.UnitDiscount

/-! # The two signed killed operator rates on the current event -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter Homogenization MeasureTheory Resolvent Smoothrate
open Interfaces.Closed Interfaces.Oplimit Interfaces.Occupation Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Topology

private theorem existsUnique_oplimit_centered_strong_limit {d : ℕ} [NeZero d] {gamma : ℝ}
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {Acc : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc) (j : OmegaReg d gamma) (hj : j.1 ∈ Acc)
    (M : ℕ+) (rev : Bool) (lam : Set.Ioi (0 : ℝ)) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
    ∃! R : ScalarL2 Q →L[ℝ] ScalarL2 Q,
      isStrongKilledResolventLimit hg (if rev then killedNegateSample j else j)
        0 ((3 : ℝ) ^ M.val) lam R := by
  intro Q
  let r := (3 : ℝ) ^ M.val
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  have hc (f : KilledBoundedLoad Q) (v : C(closure Q, ℝ))
      (_ : ∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0)
      (hf : f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension v) :
      ∃ u, isClosedCubeIterateLimit hd hg j rev 0 (pow_pos zero_lt_three M.val) lam f [] u := by
    have he := hAcc.2.2.2 j hj ((M : ℕ) : ℤ) (fun _ => 0) 0
    have hz : (fun _ : Fin d => (3 : ℝ) ^ (((M : ℕ) : ℤ) - 2) * ((0 : ℤ) : ℝ)) = 0 := by
      funext i
      simp only [Int.cast_zero, mul_zero]
      rfl
    dsimp only at he
    rw [hz] at he
    simp only [zpow_natCast] at he
    obtain ⟨u, hu⟩ := (he lam Fin.elim0 f Fin.elim0 ⟨v, hf⟩ (fun i => nomatch i) rev).exists
    rw [List.ofFn_zero] at hu
    exact ⟨u, hu⟩
  obtain ⟨R, ⟨_, hR, _⟩, _⟩ := Closed.closedCubeStrongL2Stmt_cond d hd gamma hg j rev M lam hc
  refine ⟨R, hR, fun S hS => ?_⟩
  let : (comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  ext f : 1
  exact tendsto_nhds_unique (hS f) (hR f)

/-- Smoothing and the signed operator-norm rate on the common current
event. The smoothing constant works for both signs at unit discount.
The rate holds for every positive discount and every viscosity up to one. -/
theorem oplimit_smoothing_and_rate {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (kappa : ℝ) (hk : 0 < kappa)
    {cells : ℕ+ → Set (ShellSequence d)} {Acc Aop Astar Adiss : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc) (hOp : isOperatorRateEvent hg P kappa Acc Aop)
    (hcells : ∀ M, isCurrentsCellEvent hg M (cells M))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (M : ℕ+) :
    let r := (3 : ℝ) ^ M.val
    let Q := openCube (0 : Vec d) r
    ∃ (R : Bool → ScalarL2 Q →L[ℝ] ScalarL2 Q) (A : ℝ), 0 ≤ A ∧
      ∀ rev : Bool,
        let k := if rev then killedNegateSample j else j
        isStrongKilledResolventLimit hg k 0 r ⟨1, one_pos⟩ (R rev) ∧
        operatorSmoothingAt hg k M (R rev) A ∧
        ∀ (lam : Set.Ioi (0 : ℝ)) (S : ScalarL2 Q →L[ℝ] ScalarL2 Q),
          isStrongKilledResolventLimit hg k 0 r lam S →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ (nu : Set.Ioi (0 : ℝ)), nu.1 ≤ 1 →
            ‖smoothrateViscousOperator hg k 0 r nu lam - S‖ ≤
              C * nu.1 ^ (kappa / (24 * (d : ℝ))) := by
  intro r Q
  have hjOp : j.1 ∈ Aop := hj.1.1.2
  have hjAcc : j.1 ∈ Acc := hOp.2.2.1 hjOp
  have hUnique (rev : Bool) := existsUnique_oplimit_centered_strong_limit hd hg
    hAcc j hjAcc M rev ⟨1, one_pos⟩
  let R (rev : Bool) : ScalarL2 Q →L[ℝ] ScalarL2 Q := Classical.choose (hUnique rev).exists
  have hR (rev : Bool) : isStrongKilledResolventLimit hg (if rev then killedNegateSample j else j)
      0 r ⟨1, one_pos⟩ (R rev) := Classical.choose_spec (hUnique rev).exists
  obtain ⟨A, hA, hsmooth⟩ := exists_oplimit_operatorSmoothingAt hg hcells j hj M R hR
  refine ⟨R, A, hA, fun rev => ⟨hR rev, hsmooth rev, ?_⟩⟩
  intro lam S hS
  have hdpos : 0 < d := Nat.zero_lt_two.trans_le hd
  obtain ⟨C, hC, hunit⟩ := smoothrate_unit_discount hdpos hg P kappa hk hOp j hjOp M rev
    (R rev) (hR rev) ⟨A, hA, hsmooth rev⟩
  let k := if rev then killedNegateSample j else j
  let a := 1 + |1 - lam.1| * lam.1⁻¹
  refine ⟨a ^ 2 * C, mul_nonneg (sq_nonneg _) hC, fun nu hnu => ?_⟩
  have h := (smoothrate_discount_transfer hg k 0 r lam (R rev) S (hR rev) hS nu).2.2.2
  exact h.trans ((mul_le_mul_of_nonneg_left (hunit nu hnu) (sq_nonneg a)).trans_eq (by ring))

/-- The operator-norm statement at lines 216–219, read on the supplied
positive-viscosity Sobolev operators and strong limits. -/
theorem operatorRateLemmaStmt_cond : operatorRateLemmaStmt := by
  intro d inst hd gamma hg P kappa hk cells Acc Aop Astar Adiss hAcc hOp hcells j hj
    rev M k H Rpos Rzero hPos hZero lam hlam
  obtain ⟨R, A, _, hrate⟩ := oplimit_smoothing_and_rate hd hg P kappa hk hAcc hOp hcells j hj M
  obtain ⟨C, _, hC⟩ := (hrate rev).2.2 ⟨lam, hlam⟩ (Rzero lam) (hZero lam hlam)
  refine ⟨C, fun nu hn => ?_⟩
  have he : Rpos lam nu = smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) nu ⟨lam, hlam⟩ := by
    ext f : 1
    exact (hPos lam hlam nu f).trans (smoothrateViscousOperator_apply hg k 0 _ nu ⟨lam, hlam⟩ f).symm
  rw [he]
  exact hC nu hn

end SpontaneousStochasticity.CurrentOperatorLimit
