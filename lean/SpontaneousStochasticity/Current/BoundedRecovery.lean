module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Mosco
import SpontaneousStochasticity.Current.RelaxationLower
import SpontaneousStochasticity.Current.ResolventInputs
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Current.Variational
import SpontaneousStochasticity.Twoform.TwoLoads
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Legendre

/-! # Recovery on the dyadic sequence with bounded cell factors -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Filter Homogenization Interfaces Interfaces.Current Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

/-- Bounded-energy weak trials give a finite value of the limit form at
the limiting pair. -/
theorem current_limit_form_finite {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ (u w : H) (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
      IsBoundedEnergyTrialSequence hg sample u w nu trial →
      twoLoadConjugate (twoLoadOperator lam R S) (WithLp.toLp 2 (u, lam⁻¹ • w)) < ⊤ := by
  intro sample Q H Rpos R S hpos hR hS u w nu trial htrial
  let Xseq (n : ℕ) : LoadPair (Q : Set (Vec d)) :=
    WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2, lam⁻¹ • (trial n).2.1.2)
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  let energy n := ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
    currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
  have hbound : (⨆ n, energy n) < ⊤ := current_bounded_trial_mass_energy hg sample lam hlam htrial
  have hlow := currents_mosco_liminf_cond SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS nu htrial.1 Xseq X
    (current_weak_loadPair lam trial u w htrial.2.2)
  have hevery n : loadsForm hg sample (nu n) lam (Xseq n) ≤ ⨆ k, energy k := by
    have hz : lam • (WithLp.ofLp (Xseq n)).2 = (trial n).2.1.2 := by
      change lam • (lam⁻¹ • (trial n).2.1.2) = _
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact (current_loadsForm_le_trial hg sample (nu n) lam (Xseq n) (trial n) rfl hz.symm).trans
      (le_iSup energy n)
  refine (hlow.trans ?_).trans_lt (lt_top_iff_ne_top.mpr (fun he =>
    hbound.ne (EReal.coe_ennreal_eq_top_iff.mp he)))
  have hconst : liminf (fun _ : ℕ => ((⨆ k, energy k : ℝ≥0∞) : EReal)) atTop =
      ((⨆ k, energy k : ℝ≥0∞) : EReal) := liminf_const _
  rw [← hconst]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hevery n))

/-- At the predetermined bounded dyadic viscosities, finite-form data
admit minimizing trials converging in the two scalar (L^2) components
with bounded energy and vanishing residual. -/
theorem current_recover_bounded_dyadic {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {indices : ℕ → ℕ} (hindices : StrictMono indices)
    : let sample := if reverse then killedNegateSample j else j
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ (u w : H),
      twoLoadConjugate (twoLoadOperator lam R S) (WithLp.toLp 2 (u, lam⁻¹ • w)) < ⊤ →
      ∃ (trial : ℕ → DirichletTrial Q) (B : ℝ≥0∞), B < ⊤ ∧
        Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 u) ∧
        Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) ∧
        (∀ᶠ n in atTop, currentEnergy hg sample (cellDyadicViscosity (indices n))
          (trial n).1.toH1Function (trial n).2 ≤ B) ∧
        Tendsto (fun n => eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
          2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) := by
  intro sample Q H Rpos R S hpos hR hS u w hX
  let nu n := cellDyadicViscosity (indices n)
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  let q := twoLoadConjugate (twoLoadOperator lam R S) X
  have hν : Tendsto (fun n => (nu n).1) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    change Tendsto (fun n => ((2 : ℝ) ^ indices n)⁻¹) atTop (𝓝 0)
    simpa only [Function.comp_def, inv_pow] using hgeo.comp hindices.tendsto_atTop
  obtain ⟨Xseq, trial, hconv, htrials, hval⟩ := currents_minimizing_recovery_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS nu hν X hX
  have hq : q.toENNReal < ⊤ := lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mpr hX.ne)
  obtain ⟨B, hqB, hB⟩ := exists_between hq
  have hbound : ∀ᶠ n in atTop, loadsForm hg sample (nu n) lam (Xseq n) ≤ B :=
    hval.eventually (gt_mem_nhds hqB) |>.mono fun _ hn => hn.le
  let e (n : ℕ) := currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
  have he n : e n ≤ loadsForm hg sample (nu n) lam (Xseq n) := by
    change e n ≤ loadsForm hg (if reverse then killedNegateSample j else j) (nu n) lam (Xseq n)
    rw [(htrials n).2.2]
    exact le_add_self
  refine ⟨trial, B, hB, ?_, ?_, hbound.mono (fun n hn => (he n).trans hn), ?_⟩
  · have hh : Tendsto (fun n => (WithLp.ofLp (Xseq n)).1) atTop (𝓝 u) :=
      (WithLp.fstL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv
    exact hh.congr fun n => (htrials n).1.symm
  · have hh : Tendsto (fun n => (WithLp.ofLp (Xseq n)).2) atTop (𝓝 (lam⁻¹ • w)) :=
      (WithLp.sndL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv
    have h := (hh.const_smul lam).congr fun n => (htrials n).2.1.symm
    rwa [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] at h
  · let r n := eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
        2 (volume.restrict (Q : Set (Vec d)))
    have hν' : Tendsto (fun n => ENNReal.ofReal (nu n).1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hν
    have hlim : Tendsto (fun n => ENNReal.ofReal (nu n).1 * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul hν' (Or.inr hB.ne) tendsto_const_nhds
        (Or.inr ENNReal.zero_ne_top)
    refine ENNReal.tendsto_nhds_zero.mpr fun eps heps => ?_
    have heps' : 0 < eps ^ 2 := pos_iff_ne_zero.mpr (pow_ne_zero _ heps.ne')
    filter_upwards [hbound, ENNReal.tendsto_nhds_zero.mp hlim (eps ^ 2) heps'] with n hn hsmall
    apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
    have hres := current_trial_residual_sq_le hg sample (nu n) (trial n).1.toH1Function (trial n).2
    exact (hres.trans (mul_le_mul_right ((he n).trans hn) _)).trans hsmall

end SpontaneousStochasticity.Current
