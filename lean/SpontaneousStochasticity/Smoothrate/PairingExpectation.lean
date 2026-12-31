module

public import SpontaneousStochasticity.Smoothrate.PairingCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # The expectation of the viscosity-uniform envelope -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- A single nonnegative random variable dominates the pairing at every
positive viscosity up to `a`. -/
@[expose] noncomputable def operatorPairingEnvelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (adjoint : Bool) (a : ℝ) (f g : ScalarL2 (openCube z r)) (j : ShellSequence d) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal
    (operatorPairingDensity hg z r (if adjoint then ShellField.negateSequence j else j) f g t)

private theorem measurable_operatorSign {d : ℕ} (adjoint : Bool) :
    Measurable (fun j : ShellSequence d =>
      if adjoint then ShellField.negateSequence j else j) := by
  cases adjoint
  · exact measurable_id
  · exact ShellField.measurable_negateSequence

private theorem measurable_operatorPairingIntegrand {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (adjoint : Bool) (f g : ScalarL2 (openCube z r)) :
    Measurable (fun p : ShellSequence d × ℝ => ENNReal.ofReal
      (operatorPairingDensity hg z r (if adjoint then ShellField.negateSequence p.1 else p.1)
        f g p.2)) :=
  (operatorPairingDensity_measurable hg z r f g).ennreal_ofReal.comp
    (f := fun p : ShellSequence d × ℝ =>
      (if adjoint then ShellField.negateSequence p.1 else p.1, p.2))
    (((measurable_operatorSign adjoint).comp measurable_fst).prodMk measurable_snd)

theorem measurable_operatorPairingEnvelope {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (adjoint : Bool) (a : ℝ) (f g : ScalarL2 (openCube z r)) :
    Measurable (operatorPairingEnvelope hg z r adjoint a f g) :=
  (measurable_operatorPairingIntegrand hg z r adjoint f g).lintegral_prod_right'

private theorem lintegral_operator_power {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (k - 1))) =
      ENNReal.ofReal (a ^ k / k) := by
  have hexp : -1 < k - 1 := by linarith only [hk]
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (k - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] (fun t : ℝ => t ^ (k - 1)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hp,
    ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hexp),
    sub_add_cancel, Real.zero_rpow hk.ne', sub_zero]

private theorem operator_density_scale {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (j : ShellSequence d) (f g : ScalarL2 (openCube z r))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * ENNReal.ofReal (operatorPairingDensity hg z r j f g t) =
      ENNReal.ofReal |t * inner ℝ
        (gradient (killedResolventOnSamples hg (ShellField.negateSequence j) z r ht zero_le_one g))
        (gradient (killedResolventOnSamples hg j z r ht zero_le_one f))| := by
  rw [← ENNReal.ofReal_mul ht.le, operatorPairingDensity, dite_eq_left ht,
    abs_mul, abs_of_pos ht]

/-- Tonelli and the signed annealed gradient bound give the uniform pairing
rate in lines 575–582. The conditional hypothesis is `l.strong.rate` (signed pairing). -/
theorem operatorPairingEnvelope_lintegral_cond
    (h_signed : Interfaces.Strongrate.strongRateSignedPairingStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Interfaces.Common.isResolventRateExponent d cstar kappa →
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
        ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ 1 / 32), gamma ≤ gamma0 →
          ∀ M : ℕ+, ∃ C : ℝ, 0 < C ∧
            ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
              ∀ (adjoint : Bool) (a : ℝ), 0 < a → a ≤ 1 →
                let z : Vec d := 0
                let r := (3 : ℝ) ^ (M : ℕ)
                let Q := openCube z r
                ∀ (f g : KilledBoundedLoad Q),
                  (∫⁻ j, operatorPairingEnvelope hg z r adjoint a f.1 g.1 j ∂P.toMeasure) ≤
                    ENNReal.ofReal (C * a ^ kappa *
                      (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
                      (eLpNorm g.1 ∞ (volume.restrict Q)).toReal) := by
  let inst : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  intro kappa hk
  have hkpos : 0 < kappa := hk.1
  obtain ⟨gamma0, hgamma0, hcap, hrate⟩ := h_signed d cstar hd hcstar kappa hk
  refine ⟨gamma0, hgamma0, hcap, ?_⟩
  intro gamma hg hsmall M
  let lam : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  obtain ⟨C, hC, hCbound⟩ := hrate gamma hg.1 hsmall M lam
  refine ⟨C / kappa, div_pos hC hkpos, ?_⟩
  intro P hP adjoint a ha ha₁ z r Q f g
  let Cs := C * (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
    (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
  have hCs : 0 ≤ Cs := by
    exact mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  let m := volume.restrict (Ioc (0 : ℝ) a)
  let K (j : ShellSequence d) (t : ℝ) := ENNReal.ofReal
    (operatorPairingDensity hg z r (if adjoint then ShellField.negateSequence j else j) f.1 g.1 t)
  have hK : Measurable (Function.uncurry K) :=
    measurable_operatorPairingIntegrand hg z r adjoint f.1 g.1
  have hsection (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) a) :
      ∫⁻ j, K j t ∂P.toMeasure ≤ ENNReal.ofReal Cs * ENNReal.ofReal (t ^ (kappa - 1)) := by
    let v : Ioi (0 : ℝ) := ⟨t, ht.1⟩
    obtain ⟨_, _, hpair⟩ := hCbound P hP adjoint f g v v le_rfl (ht.2.trans ha₁)
    have hpos : 0 < t := ht.1
    have hprod : ENNReal.ofReal t * (∫⁻ j, K j t ∂P.toMeasure) ≤
        ENNReal.ofReal (Cs * t ^ kappa) := by
      have hKt : Measurable (fun j => K j t) :=
        hK.comp (measurable_id.prodMk (measurable_const (a := t)))
      rw [← lintegral_const_mul _ hKt]
      simp_rw [K, operator_density_scale hg z r _ f.1 g.1 hpos]
      have h := hpair
      dsimp only [v, lam] at h
      rw [show Cs * t ^ kappa =
        C * t ^ kappa * (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
          (eLpNorm g.1 ∞ (volume.restrict Q)).toReal by dsimp only [Cs]; ring]
      exact le_trans le_self_add h
    have hscale : ENNReal.ofReal t *
        (ENNReal.ofReal Cs * ENNReal.ofReal (t ^ (kappa - 1))) =
        ENNReal.ofReal (Cs * t ^ kappa) := by
      rw [← ENNReal.ofReal_mul hCs, ← ENNReal.ofReal_mul hpos.le]
      congr 1
      have ht_pow : t * t ^ (kappa - 1) = t ^ kappa := by
        conv_lhs => lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add hpos, show 1 + (kappa - 1) = kappa by ring]
      rw [mul_left_comm, ht_pow]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top).mp (hprod.trans_eq hscale.symm)
  change (∫⁻ j, ∫⁻ t, K j t ∂m ∂P.toMeasure) ≤ _
  rw [lintegral_lintegral_swap hK.aemeasurable]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal Cs * ENNReal.ofReal (t ^ (kappa - 1)) ∂m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact hsection t ht
    _ = _ := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (kappa - 1)) volume 0 a :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith only [hkpos])
      rw [lintegral_const_mul'' _ hi.1.aemeasurable.ennreal_ofReal,
        lintegral_operator_power hkpos ha, ← ENNReal.ofReal_mul hCs]
      congr 1
      dsimp only [Cs]
      ring

end SpontaneousStochasticity.Smoothrate
