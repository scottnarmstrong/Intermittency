module

public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Mosco
import SpontaneousStochasticity.Current.RangeDensity
import SpontaneousStochasticity.Current.SquareRoot
import SpontaneousStochasticity.Current.SquareRootEstimate
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.Twoform.Legendre
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.TwoLoads

/-! # Comparison of bounded-energy trials with finite limit-form potentials -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Filter Homogenization Interfaces Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform MeasureTheory Resolvent
open scoped ENNReal Topology

/-- Move a bounded lift from the viscous square root to the limit square root.
Conditional on `e.legendre`. -/
theorem current_transfer_lift_cond (h_legendre : legendreStmt.{0})
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B C : H →L[ℝ] H} (hB : B.IsPositive) (hC : C.IsPositive)
    {X : H} {bound : ℝ≥0∞} (hbound : bound < ⊤)
    (hX : twoLoadConjugate C X ≤ (bound : EReal)) :
    ∃ Z : H, twoLoadConjugate B Z ≤ (bound : EReal) ∧
      ‖X - Z‖ ≤ Real.sqrt ‖C - B‖ * Real.sqrt bound.toReal := by
  obtain ⟨rootC, hrootC, _⟩ := current_exists_unique_positiveSquareRoot C hC
  obtain ⟨rootB, hrootB, _⟩ := current_exists_unique_positiveSquareRoot B hB
  have hXfin := hX.trans_lt (lt_top_iff_ne_top.mpr (fun he =>
    hbound.ne (EReal.coe_ennreal_eq_top_iff.mp he)))
  obtain ⟨Y, hY, _, hq⟩ := current_exists_minimal_lift_cond h_legendre hC hrootC hXfin
  have hYle : ‖Y‖ ≤ Real.sqrt bound.toReal := by
    apply Real.le_sqrt_of_sq_le
    rw [hq, ← EReal.coe_toReal (mt EReal.coe_ennreal_eq_top_iff.mp hbound.ne) (EReal.coe_ennreal_ne_bot bound),
      EReal.toReal_coe_ennreal] at hX
    exact EReal.coe_le_coe_iff.mp hX
  refine ⟨rootB Y, ?_, ?_⟩
  · rw [h_legendre H B hB rootB hrootB]
    exact (sInf_le (show ((‖Y‖ ^ 2 : ℝ) : EReal) ∈ {a : EReal |
      ∃ V : H, rootB V = rootB Y ∧ a = ((‖V‖ ^ 2 : ℝ) : EReal)} from ⟨Y, rfl, rfl⟩)).trans
        (hq ▸ hX)
  · rw [← hY]
    calc
      ‖(rootC - rootB) Y‖ ≤ ‖rootC - rootB‖ * ‖Y‖ := (rootC - rootB).le_opNorm Y
      _ ≤ _ := mul_le_mul (current_positive_sqrt_norm_sub_le hrootC hrootB) hYle
        (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Comparison potentials for actual bounded-energy trials have bounded
limit-form values and the approximation rate `ν^(ρ/2)`.
Conditional on `e.operator.rate`. -/
theorem currents_comparison_potentials_cond
    (h_operatorRate : operatorRateLemmaStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {kappa : ℝ} (hkappa : 0 < kappa)
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
    (hAcc : Closed.isClosedCubeEvent hd hg P Acc) (hAop : Smoothrate.isOperatorRateEvent hg P kappa Acc Aop)
    (hcell : ∀ M, isCurrentsCellEvent hg M (cells M))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+)
    : let sample := if reverse then killedNegateSample j else j
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
      (∀ lam, ∀ h : 0 < lam, ∀ nu, isViscousKilledOperator hg sample M lam h.le nu (Rpos lam nu)) →
      (∀ lam, ∀ h : 0 < lam,
        Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, h⟩ (Rzero lam)) →
      ∀ (lam : ℝ) (hlam : 0 < lam) (S : H →L[ℝ] H),
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      let Xseq := fun n => (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2,
        lam⁻¹ • (trial n).2.1.2) : LoadPair (Q : Set (Vec d)))
      let q := fun X => twoLoadConjugate (twoLoadOperator lam (Rzero lam) S) X
      let bound := ⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
        currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
      bound < ⊤ →
      ∃ (C : ℝ) (comparison : ℕ → LoadPair (Q : Set (Vec d))),
        (∀ n, q (comparison n) ≤ (bound : EReal)) ∧
        ∀ᶠ n in atTop, ‖Xseq n - comparison n‖ ≤ C * Real.sqrt bound.toReal *
          (nu n).1 ^ ((kappa / (24 * (d : ℝ))) / 2) := by
  intro sample Q H Rpos Rzero hpos hzero lam hlam S hS nu trial hnu Xseq q bound hbound
  let B := twoLoadOperator lam (Rzero lam) S
  let Cseq n := twoLoadOperator lam (Rpos lam (nu n)) (Rpos lam (nu n)).adjoint
  obtain ⟨hB, _, hdiff⟩ := SpontaneousStochasticity.Twoform.loadsRateStmt_cond d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam (Rpos lam) (Rzero lam) S (hpos lam hlam) (hzero lam hlam) hS
  have hform n := ((SpontaneousStochasticity.Twoform.twoLoadsStmt_cond d gamma hg sample M (nu n) lam hlam).2.2.2.2
    (Rpos lam (nu n)) (hpos lam hlam (nu n)))
  have hq n : twoLoadConjugate (Cseq n) (Xseq n) ≤ (bound : EReal) := by
    rw [← (hform n).2.2.2 (Xseq n)]
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    have hz : lam • (WithLp.ofLp (Xseq n)).2 = (trial n).2.1.2 := by
      change lam • (lam⁻¹ • (trial n).2.1.2) = _
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact (current_loadsForm_le_trial hg sample (nu n) lam (Xseq n) (trial n)
      rfl hz.symm).trans (le_iSup (fun k => ENNReal.ofReal (lam * ‖Xseq k‖ ^ 2) +
        currentEnergy hg sample (nu k) (trial k).1.toH1Function (trial k).2) n)
  choose comparison henergy hclose using fun n =>
    current_transfer_lift_cond SpontaneousStochasticity.Twoform.legendreStmt_cond hB (hform n).2.1 hbound (hq n)
  obtain ⟨constant, hrate⟩ := h_operatorRate d hd gamma hg P kappa hkappa cells Acc Aop Astar Adiss
    hAcc hAop hcell j hj reverse M Rpos Rzero hpos hzero lam hlam
  refine ⟨Real.sqrt (2 * max constant 0), comparison, henergy, ?_⟩
  filter_upwards [hnu.eventually (gt_mem_nhds zero_lt_one)] with n hn
  let rate := (nu n).1 ^ (kappa / (24 * (d : ℝ)))
  have hrate0 : 0 ≤ rate := Real.rpow_nonneg (nu n).2.le _
  have hnorm : ‖Cseq n - B‖ ≤ (2 * max constant 0) * rate := by
    calc
      ‖Cseq n - B‖ ≤ 2 * ‖Rpos lam (nu n) - Rzero lam‖ :=
        ((hdiff (nu n)).1).trans_eq (hdiff (nu n)).2
      _ ≤ 2 * (constant * rate) := mul_le_mul_of_nonneg_left (hrate (nu n) hn.le) (by norm_num)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) hrate0)
          (by norm_num)
  refine (hclose n).trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnorm)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * max constant 0)]
  have hsqrt : Real.sqrt rate = (nu n).1 ^ ((kappa / (24 * (d : ℝ))) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (nu n).2.le, mul_one_div]
  rw [hsqrt, mul_right_comm]

end SpontaneousStochasticity.Current
