module

public import SpontaneousStochasticity.Interfaces.Twoform
public import SpontaneousStochasticity.Frozen.Defs.CurrentRelaxation
import SpontaneousStochasticity.Current.Recovery
import SpontaneousStochasticity.Current.SquareRoot
import SpontaneousStochasticity.Current.TrialForm
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Minimizing recovery trials and the lower comparison with the relaxation -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces Interfaces.Occupation Interfaces.Oplimit
open Interfaces.Twoform MeasureTheory Resolvent
open scoped ENNReal Topology

/-- At every prescribed sequence of viscosities a finite limit-form value
has recovery trials minimizing the current energy at each index.
Conditional on `e.loads.form`, `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_minimizing_recovery_cond
    (h_loadsForm : loadsFormStmt) (h_legendre : legendreStmt.{0})
    (h_loadsRate : loadsRateStmt) (h_twoLoads : twoLoadsStmt)
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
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
      ∀ (nu : ℕ → {r : ℝ // 0 < r}),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∀ X : LoadPair (Q : Set (Vec d)),
      let q := twoLoadConjugate (twoLoadOperator lam R S) X
      q < ⊤ →
      ∃ (Xseq : ℕ → LoadPair (Q : Set (Vec d))) (trials : ℕ → DirichletTrial Q),
        Tendsto Xseq atTop (𝓝 X) ∧
        (∀ n, (trials n).1.toH1Function.toScalarL2 = (WithLp.ofLp (Xseq n)).1 ∧
          (trials n).2.1.2 = lam • (WithLp.ofLp (Xseq n)).2 ∧
          loadsForm hg sample (nu n) lam (Xseq n) = ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
            currentEnergy hg sample (nu n) (trials n).1.toH1Function (trials n).2) ∧
        Tendsto (fun n => loadsForm hg sample (nu n) lam (Xseq n)) atTop (𝓝 q.toENNReal) := by
  intro sample Q H Rpos R S hpos hR hS nu hnu X q hq
  have hB := (h_loadsRate d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS).1
  obtain ⟨root, hroot, _⟩ := current_exists_unique_positiveSquareRoot _ hB
  obtain ⟨Xseq, hconv, hfin, hval⟩ := currents_mosco_recovery_cond h_legendre h_loadsRate
    h_twoLoads hg cells Aop Astar Adiss j hj reverse M lam hlam
    Rpos R S hpos hR hS root hroot nu hnu X hq
  choose trials htrials using fun n => current_exists_trial_eq_loadsForm_cond h_loadsForm
    h_twoLoads hg sample M (nu n) lam hlam (Xseq n) (hfin n)
  refine ⟨Xseq, trials, hconv, htrials, ?_⟩
  simpa only [Function.comp_def, EReal.toENNReal_coe] using
    EReal.continuous_toENNReal.continuousAt.tendsto.comp hval

/-- The limit form bounds the relaxed product from below
(`sections/10-currents.tex:298`).
Conditional on `e.loads.form`, `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_relaxation_lower_cond
    (h_loadsForm : loadsFormStmt) (h_legendre : legendreStmt.{0})
    (h_loadsRate : loadsRateStmt) (h_twoLoads : twoLoadsStmt)
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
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
      ∀ X : LoadPair (Q : Set (Vec d)),
      ENNReal.ofReal (lam * ‖X‖ ^ 2) +
        2 * currentRelaxation hg sample (WithLp.ofLp X).1 (lam • (WithLp.ofLp X).2) ≤
          (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal := by
  intro sample Q H Rpos R S hpos hR hS X
  let q := twoLoadConjugate (twoLoadOperator lam R S) X
  change _ ≤ q.toENNReal
  by_cases hq : q = ⊤
  · rw [hq, EReal.toENNReal_top]
    exact le_top
  let nu (n : ℕ) : {r : ℝ // 0 < r} := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨Xseq, trials, hconv, htrials, hval⟩ := currents_minimizing_recovery_cond
    h_loadsForm h_legendre h_loadsRate h_twoLoads hg cells Aop Astar Adiss j hj reverse M lam hlam
    Rpos R S hpos hR hS nu hnu X (lt_top_iff_ne_top.mpr hq)
  let m (x : LoadPair (Q : Set (Vec d))) := ENNReal.ofReal (lam * ‖x‖ ^ 2)
  let e (n : ℕ) := currentEnergy hg sample (nu n) (trials n).1.toH1Function (trials n).2
  let mu := volume.restrict (Q : Set (Vec d))
  let a (n : ℕ) := eLpNorm (fun x => WithLp.toLp 2 ((trials n).1.toH1Function.grad x)) 2 mu
  let b (n : ℕ) := eLpNorm (currentResidual hg sample (trials n).1.toH1Function (trials n).2) 2 mu
  have hmass : Tendsto (fun n => m (Xseq n)) atTop (𝓝 (m X)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hconv.norm.pow 2).const_mul lam)
  have he : Tendsto e atTop (𝓝 (q.toENNReal - m X)) := by
    have := (ENNReal.tendsto_sub (Or.inr (ENNReal.ofReal_ne_top : m X ≠ ⊤))).comp
      (hval.prodMk_nhds hmass)
    refine this.congr fun n => ?_
    change loadsForm hg sample (nu n) lam (Xseq n) - m (Xseq n) = e n
    rw [(htrials n).2.2, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hb : Tendsto b atTop (𝓝 0) := by
    have hν' : Tendsto (fun n => ENNReal.ofReal (nu n).1) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnu
    have hfin : q.toENNReal - m X ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (tsub_le_self ..) (lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mpr hq)))
    have hprod : Tendsto (fun n => ENNReal.ofReal (nu n).1 * e n) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul hν' (Or.inr hfin) he (Or.inr ENNReal.zero_ne_top)
    have hsq : Tendsto (fun n => b n ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod (fun _ => bot_le)
        (fun n => current_trial_residual_sq_le hg sample (nu n) (trials n).1.toH1Function (trials n).2)
    refine ENNReal.tendsto_nhds_zero.mpr fun eps heps => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hsq (eps ^ 2) (pos_iff_ne_zero.mpr (pow_ne_zero _ heps.ne'))] with n hn
    exact (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp hn
  let u := (WithLp.ofLp X).1
  let w := lam • (WithLp.ofLp X).2
  have hvLp : Tendsto (fun n => (trials n).1.toH1Function.toScalarL2) atTop (𝓝 u) := by
    apply ((WithLp.fstL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv).congr
    exact fun n => (htrials n).1.symm
  have hv : Tendsto (fun n => eLpNorm (fun x => (trials n).1.toH1Function.toFun x - u x) 2 mu)
      atTop (𝓝 0) := by
    exact (tendsto_iff_edist_tendsto_0.mp hvLp).congr fun n =>
      current_potential_edist (Q := Q) (trials n).1.toH1Function u
  have hw : Tendsto (fun n => (trials n).2.1.2) atTop (𝓝 w) := by
    apply (((WithLp.sndL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv).const_smul lam).congr
    exact fun n => (htrials n).2.1.symm
  have hPhi : currentRelaxation hg sample u w ≤ liminf (fun n => a n * b n) atTop := by
    apply sInf_le
    exact ⟨trials, hv, hw, hb, rfl⟩
  have hlim : 2 * liminf (fun n => a n * b n) atTop ≤ q.toENNReal - m X := by
    have htwo : liminf (fun _ : ℕ => (2 : ℝ≥0∞)) atTop = 2 := liminf_const 2
    rw [← htwo]
    exact ENNReal.le_liminf_mul.trans (he.liminf_eq ▸
      liminf_le_liminf (Eventually.of_forall fun n => current_trial_product_le_energy
        hg sample (nu n) (trials n).1.toH1Function (trials n).2))
  have hmle : m X ≤ q.toENNReal :=
    le_of_tendsto_of_tendsto hmass hval (Eventually.of_forall fun n => by
      change m (Xseq n) ≤ loadsForm hg (if reverse then killedNegateSample j else j) (nu n) lam (Xseq n)
      rw [(htrials n).2.2]
      exact le_self_add)
  calc
    m X + 2 * currentRelaxation hg sample u w ≤ m X + (q.toENNReal - m X) :=
      add_le_add_right ((mul_le_mul_right hPhi (2 : ℝ≥0∞)).trans hlim) _
    _ = _ := add_tsub_cancel_of_le hmle

end SpontaneousStochasticity.Current
