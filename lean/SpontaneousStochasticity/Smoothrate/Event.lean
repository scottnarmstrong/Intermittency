module

public import SpontaneousStochasticity.Smoothrate.MatrixExpectation
import SpontaneousStochasticity.Smoothrate.MatrixTails

/-! # The common operator-rate event before the smoothing premise -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Filter
open Interfaces.Smoothrate Interfaces.Closed
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal BigOperators

private theorem signed_operatorPairing_le_envelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (M : ℕ+) (adjoint : Bool) :
    let j' := if adjoint then killedNegateSample j else j
    let r := (3 : ℝ) ^ (M : ℕ)
    let Q := openCube (0 : Vec d) r
    ∀ (R : ScalarL2 Q →L[ℝ] ScalarL2 Q),
      isStrongKilledResolventLimit hg j' 0 r ⟨1, one_pos⟩ R →
        ∀ (f g : ScalarL2 Q) (nu : Ioi (0 : ℝ)) (a : ℝ), (nu : ℝ) ≤ a →
          ENNReal.ofReal |inner ℝ g
              (toL2 (killedResolvent hg j' 0 r nu.property zero_le_one f) - R f)| ≤
            operatorPairingEnvelope hg (0 : Vec d) r adjoint a f g j.1 := by
  cases adjoint
  · exact operatorPairing_le_envelope hg j M
  · exact operatorPairing_le_envelope hg (killedNegateSample j) M

private theorem measurable_operator_matrix_event {X : Type*} [MeasurableSpace X]
    (Z : ℕ → X → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i)) (a : ℕ → ℝ) :
    MeasurableSet {x | (∀ᶠ i : ℕ in atTop, Z i x ≤ ENNReal.ofReal (a i)) ∧ ∀ i, Z i x < ⊤} := by
  have hm : MeasurableSet
      ((⋃ n : ℕ, ⋂ i : ℕ, ⋂ _ : n ≤ i, {x | Z i x ≤ ENNReal.ofReal (a i)}) ∩
        ⋂ i : ℕ, {x | Z i x < ⊤}) :=
    (MeasurableSet.iUnion fun n : ℕ =>
      MeasurableSet.iInter fun i : ℕ =>
        MeasurableSet.iInter fun _ : n ≤ i =>
          measurableSet_le (hZ i) (measurable_const (a := ENNReal.ofReal (a i)))).inter
        (MeasurableSet.iInter fun i : ℕ =>
          measurableSet_lt (hZ i) (measurable_const (a := ⊤)))
  convert hm using 1
  ext x
  simp only [eventually_atTop, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]

/-- The probability-one subevent of lines 573–587. The signed-pairing input is
`l.strong.rate` (signed pairing). The two closed-cube inputs used to supply the event and the strong
limits are already parameters of this interface. -/
theorem operatorRateEventStmt_cond
    (h_signed : Interfaces.Strongrate.strongRateSignedPairingStmt) :
    operatorRateEventStmt := by
  intro d hd cstar hcstar kappa hk
  let inst : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨gamma0, hgamma0, hcap, hrate⟩ :=
    smoothrateMatrixEnvelope_lintegral_cond h_signed d hd cstar hcstar kappa hk
  refine ⟨gamma0, hgamma0, hcap, ?_⟩
  intro gamma hg hsmall P hP Ecc hEcc
  let a (i : ℕ) := (2 : ℝ) ^ (-kappa * (i : ℝ) / 4)
  have ha (i : ℕ) : 0 < a i := Real.rpow_pos_of_pos (by norm_num) _
  let Y (M : ℕ+) (adjoint : Bool) (i : ℕ) :=
    smoothrateMatrixEnvelope (d := d) hg M adjoint kappa hk.1.le i
  let A (M : ℕ+) (adjoint : Bool) : Set (ShellSequence d) :=
    {j | (∀ᶠ i : ℕ in atTop, Y M adjoint i j ≤ ENNReal.ofReal (a i)) ∧
      ∀ i, Y M adjoint i j < ⊤}
  have hm (M) (adjoint) (i) : Measurable (Y M adjoint i) :=
    measurable_smoothrateMatrixEnvelope hg M adjoint kappa hk.1.le i
  have hA (M : ℕ+) (adjoint : Bool) : A M adjoint ∈ ae P.toMeasure := by
    obtain ⟨C, hC, hbound⟩ := hrate gamma hg hsmall M
    exact ae_smoothrate_matrix_tails P.toMeasure hk.1 hC.le (Y M adjoint)
      (hm M adjoint) (hbound P hP adjoint)
  let Eop := Ecc ∩ ⋂ M : ℕ+, ⋂ adjoint : Bool, A M adjoint
  have hEm : MeasurableSet Eop :=
    hEcc.1.inter (MeasurableSet.iInter fun M => MeasurableSet.iInter fun adjoint =>
      measurable_operator_matrix_event (Y M adjoint) (hm M adjoint) a)
  have hEae : Eop ∈ ae P.toMeasure :=
    inter_mem ((mem_ae_iff_prob_eq_one hEcc.1).2 hEcc.2.1)
      (countable_iInter_mem.mpr fun M => countable_iInter_mem.mpr (hA M))
  refine ⟨Eop, hEm, (mem_ae_iff_prob_eq_one hEm).1 hEae, inter_subset_left, ?_⟩
  intro j hj M adjoint j' z r Q R hR Z
  have hjA : j.1 ∈ A M adjoint := mem_iInter.mp (mem_iInter.mp hj.2 M) adjoint
  have hdom (i : ℕ) : Z i ≤ Y M adjoint i j.1 := by
    dsimp only [Z]
    refine iSup_le fun ell => iSup_le fun hell₁ => iSup_le fun hell₂ =>
      iSup_le fun nu => iSup_le fun hnu => ?_
    have hell := smoothrateMesh_spec d kappa hk.1.le i
    have heq := operator_mesh_unique d kappa i ell _ hell₁ hell₂ hell.1 hell.2
    subst ell
    dsimp only [Y, smoothrateMatrixEnvelope]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      signed_operatorPairing_le_envelope hg j M adjoint R hR
        (operatorCellIndicator M _ q) (operatorCellIndicator M _ p) nu _ hnu
  obtain ⟨B, hB, hBY⟩ := exists_smoothrate_matrix_constant _ a ha hjA.1 hjA.2
  exact ⟨hjA.1.mono fun i hi => (hdom i).trans hi, B, hB, fun i => (hdom i).trans (hBY i)⟩

end SpontaneousStochasticity.Smoothrate
