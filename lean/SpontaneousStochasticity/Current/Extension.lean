module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Current.RelaxationLower
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Legendre
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.TwoLoads

/-! # The bound for the extended limit gradient pairing -/

public section

namespace SpontaneousStochasticity.Current

open Cellprob Filter Homogenization Interfaces Interfaces.Current Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

/-- Smooth compactly supported fields satisfy the uniform bound on the
limit gradient functional in `sections/10-currents.tex:316`. The bound is
fixed before the finite-form load is chosen. -/
theorem currents_gradient_extension_bound {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {beta : ℝ} (hbeta : 5 * gamma / 8 < beta) (hbeta1 : beta ≤ 1)
    {indices : ℕ → ℕ} (hmono : StrictMono indices)
    {Kbar : ℝ≥0∞} (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ X : LoadPair (Q : Set (Vec d)),
      let q := twoLoadConjugate (twoLoadOperator lam R S) X
      q < ⊤ →
      ∀ (G : Vec d → Vec d), ContinuousOn G (closure (Q : Set (Vec d))) →
      (∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x k) ∧ HasCompactSupport (fun x => G x k)) →
      ∀ A L : ℝ, 0 ≤ A → 0 ≤ L →
      (∀ x ∈ (Q : Set (Vec d)), ‖HilbertVec.ofVec (G x)‖ ≤ A) →
      (∀ x ∈ (Q : Set (Vec d)), ∀ y ∈ (Q : Set (Vec d)), ‖HilbertVec.ofVec (G x - G y)‖ ≤
        L * ‖HilbertVec.ofVec (x - y)‖ ^ beta) →
      |∫ x in (Q : Set (Vec d)), (WithLp.ofLp X).1 x *
        ∑ k : Fin d, fderiv ℝ (fun y => G y k) x (basisVec k)| ≤ C * Real.sqrt q.toReal * (A + L) := by
  intro sample Q H
  obtain ⟨C, hC, hbound⟩ := current_exists_gradient_pairing_bound (d := d) hg M hbeta hbeta1
  let C' := C * (Real.sqrt Kbar.toReal + Kbar.toReal * Real.sqrt lam)
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro Rpos R S hpos hR hS X q hq G hGc hG A L hA hL hsup hosc
  let nu n := cellDyadicViscosity (indices n)
  have hν : Tendsto (fun n => (nu n).1) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    change Tendsto (fun n => ((2 : ℝ) ^ indices n)⁻¹) atTop (𝓝 0)
    simpa only [Function.comp_def, inv_pow] using hgeo.comp hmono.tendsto_atTop
  obtain ⟨Xseq, trial, hconv, htrials, hval⟩ := currents_minimizing_recovery_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS nu hν X hq
  let qseq n := loadsForm hg sample (nu n) lam (Xseq n)
  have hmass n : ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) ≤ qseq n :=
    le_trans le_self_add ((htrials n).2.2.symm.le)
  have hmasslim : ENNReal.ofReal (lam * ‖X‖ ^ 2) ≤ q.toENNReal := by
    exact le_of_tendsto_of_tendsto
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hconv.norm.pow 2).const_mul lam))
      hval (Eventually.of_forall hmass)
  have hqT : q.toENNReal ≠ ⊤ := EReal.toENNReal_ne_top_iff.mpr hq.ne
  have hql : 0 ≤ q := by
    change 0 ≤ twoLoadConjugate (twoLoadOperator lam R S) X
    unfold twoLoadConjugate
    simpa only [inner_zero_left, mul_zero, sub_zero, EReal.coe_zero] using
      le_iSup (fun F : LoadPair (Q : Set (Vec d)) =>
        ((2 * inner ℝ F X - inner ℝ F (twoLoadOperator lam R S F) : ℝ) : EReal)) 0
  have hqval : Tendsto (fun n => (qseq n).toReal) atTop (𝓝 q.toReal) := by
    rw [← EReal.toReal_toENNReal hql]
    exact (ENNReal.tendsto_toReal hqT).comp hval
  have hw : Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 (lam • (WithLp.ofLp X).2)) := by
    have h : Tendsto (fun n => (WithLp.ofLp (Xseq n)).2) atTop (𝓝 (WithLp.ofLp X).2) :=
      (WithLp.sndL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv
    exact (h.const_smul lam).congr fun n => (htrials n).2.1.symm
  have hv : Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 (WithLp.ofLp X).1) := by
    have h : Tendsto (fun n => (WithLp.ofLp (Xseq n)).1) atTop (𝓝 (WithLp.ofLp X).1) :=
      (WithLp.fstL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv
    exact h.congr fun n => (htrials n).1.symm
  have hle : ‖lam • (WithLp.ofLp X).2‖ ≤ Real.sqrt lam * Real.sqrt q.toReal := by
    have h := ENNReal.toReal_mono hqT hmasslim
    rw [ENNReal.toReal_ofReal (mul_nonneg hlam.le (sq_nonneg _)), EReal.toReal_toENNReal hql] at h
    have hn' : ‖(WithLp.ofLp X).2‖ ≤ ‖X‖ := by
      have hh := WithLp.prod_norm_sq_eq_of_L2 X
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖X.snd‖ ^ 2 ≤ ‖X‖ ^ 2
      rw [hh]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    refine (mul_le_mul_of_nonneg_left hn' hlam.le).trans ?_
    have ht := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul hlam.le, Real.sqrt_sq (norm_nonneg X)] at ht
    have hh := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg lam)
    rwa [← mul_assoc, Real.mul_self_sqrt hlam.le] at hh
  have ht := (current_smooth_gradient_pairing_tendsto Q.isOpen.measurableSet hG hv).abs
  have ht' : Tendsto (fun n => C * (Real.sqrt Kbar.toReal * Real.sqrt (qseq n).toReal +
      Kbar.toReal * ‖(trial n).2.1.2‖) * (A + L)) atTop
      (𝓝 (C * (Real.sqrt Kbar.toReal * Real.sqrt q.toReal +
        Kbar.toReal * ‖lam • (WithLp.ofLp X).2‖) * (A + L))) :=
    (((Real.continuous_sqrt.continuousAt.tendsto.comp hqval).const_mul _).add
      (hw.norm.const_mul _)).const_mul C |>.mul_const (A + L)
  have hcomparison := le_of_tendsto_of_tendsto ht ht' (by
    have hfin : ∀ᶠ n in atTop, qseq n < ⊤ := hval.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hqT))
    filter_upwards [hfin] with n hn
    let K := (cellDyadicFactor hg j (originCube d M.val) (indices n)).toReal
    have hK : K ≤ Kbar.toReal := ENNReal.toReal_mono hKbar.ne (hindices n)
    have hnu : (nu n).1 / 2 ≤ (nu n).1 := div_le_self (nu n).2.le (by norm_num)
    have hb := hbound j reverse (indices n) ((hindices n).trans_lt hKbar) (nu n)
      hnu le_rfl (trial n) G hGc A L hA hL hsup hosc
    have henergy : currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤ qseq n :=
      le_trans le_add_self ((htrials n).2.2.symm.le)
    refine hb.trans ?_
    have h₁ := mul_le_mul (Real.sqrt_le_sqrt hK)
      (Real.sqrt_le_sqrt (ENNReal.toReal_mono hn.ne henergy)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right hK (norm_nonneg (trial n).2.1.2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC) (add_nonneg hA hL))
  rw [abs_neg] at hcomparison
  refine hcomparison.trans ?_
  calc
    _ ≤ C * (Real.sqrt Kbar.toReal * Real.sqrt q.toReal +
        Kbar.toReal * (Real.sqrt lam * Real.sqrt q.toReal)) * (A + L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg) _) hC)
        (add_nonneg hA hL)
    _ = _ := by dsimp only [C']; ring

end SpontaneousStochasticity.Current
