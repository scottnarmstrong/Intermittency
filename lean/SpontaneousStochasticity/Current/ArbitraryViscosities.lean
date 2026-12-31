module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Current.Comparison
import SpontaneousStochasticity.Current.Extension
import SpontaneousStochasticity.Current.LimitSmoothing
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.VariableSmoothing
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Current.Variational
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The distributional current limit along arbitrary positive viscosities -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Cellprob Filter Homogenization
open Interfaces Interfaces.Current Interfaces.Occupation Interfaces.Oplimit Interfaces.Twoform
open MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

private theorem current_weak_potential_comparison {d : ℕ} {U : Set (Vec d)}
    {X Z : ℕ → LoadPair U} {v : LoadPair U}
    (hX : ∀ F, Tendsto (fun n => inner ℝ F (X n)) atTop (𝓝 (inner ℝ F v)))
    (hclose : Tendsto (fun n => ‖X n - Z n‖) atTop (𝓝 0)) :
    ∀ f : ScalarL2 U, Tendsto (fun n => inner ℝ (WithLp.ofLp (Z n)).1 f) atTop
      (𝓝 (inner ℝ (WithLp.ofLp v).1 f)) := by
  intro f
  let F : LoadPair U := WithLp.toLp 2 (f, 0)
  have he : Tendsto (fun n => |inner ℝ F (Z n - X n)|) atTop (𝓝 0) := by
    have hh := hclose.const_mul ‖F‖
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => abs_nonneg _) (fun n => by
        simpa only [Real.norm_eq_abs, norm_sub_rev] using (norm_inner_le_norm (𝕜 := ℝ) F (Z n - X n)))
  have ht := (hX F).add (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using he))
  rw [add_zero] at ht
  simp only [inner_sub_right, add_sub_cancel] at ht
  have hinner (x : LoadPair U) : inner ℝ F x = inner ℝ (WithLp.ofLp x).1 f := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ f (WithLp.ofLp x).1 + inner ℝ (0 : ScalarL2 U) (WithLp.ofLp x).2 = _
    simp only [inner_zero_left, add_zero, real_inner_comm]
  simpa only [hinner] using ht

private theorem current_weak_source_bounded {d : ℕ} {U : Set (Vec d)}
    (z : ℕ → ScalarL2 U) (w : ScalarL2 U)
    (hz : ∀ f : ScalarL2 U, Tendsto (fun n => ∫ x in U, z n x * f x) atTop (𝓝 (∫ x in U, w x * f x))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖z n‖ ≤ B := by
  apply current_weak_norm_bounded z w
  intro f
  have hinner (y : ScalarL2 U) : inner ℝ f y = ∫ x in U, y x * f x := by
    rw [real_inner_comm, L2.inner_def]
    simp only [Real.inner_apply]
  simpa only [hinner] using hz f

/-- Shares the intrinsic distribution's limit with every bounded-energy sequence.
Conditional on `e.operator.rate` (`sections/10-currents.tex:326–343`). -/
theorem currents_arbitrary_limit_cond (h_operatorRate : operatorRateLemmaStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {kappa : ℝ} (hkappa : 0 < kappa)
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
    (hAcc : Closed.isClosedCubeEvent hd hg P Acc) (hAop : Smoothrate.isOperatorRateEvent hg P kappa Acc Aop)
    (hcell : ∀ M, isCurrentsCellEvent hg M (cells M))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {indices : ℕ → ℕ} (hmono : StrictMono indices) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
    (∀ a, ∀ h : 0 < a, ∀ v, isViscousKilledOperator hg sample M a h.le v (Rpos a v)) →
    (∀ a, ∀ h : 0 < a, Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨a, h⟩ (Rzero a)) →
    ∀ S : H →L[ℝ] H,
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ (u w : H) (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
      IsBoundedEnergyTrialSequence hg sample u w nu trial →
      ∀ J, isLimitCurrent hg sample u J → IsCurrentLimit trial J := by
  intro sample Q H Rpos Rzero hpos hzero S hS u w nu trial htrial J hJ
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) :=
    (killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  have hjcell : j.1 ∈ cells M := Set.mem_iInter.mp hj.1.1.1.2 M
  let beta := 3 * gamma / 4
  let alpha := 7 * gamma / 8
  let rho := (kappa / (24 * (d : ℝ))) / 4
  have hb : 0 ≤ beta := by dsimp only [beta]; linarith only [hg.1]
  have hb' : 5 * gamma / 8 < beta := by dsimp only [beta]; linarith only [hg.1]
  have hb1 : beta ≤ 1 := by dsimp only [beta]; linarith only [hg.2]
  have hba : beta < alpha := by dsimp only [beta, alpha]; linarith only [hg.1]
  have hα := lt_of_le_of_lt hb hba
  have hrho : 0 < rho := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (NeZero.pos d)
    dsimp only [rho]
    positivity
  let Xseq (n : ℕ) : LoadPair (Q : Set (Vec d)) :=
    WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2, lam⁻¹ • (trial n).2.1.2)
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  let q := twoLoadConjugate (twoLoadOperator lam (Rzero lam) S)
  let e (n : ℕ) := currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
  let B : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) + e n
  have hB : B < ⊤ := current_bounded_trial_mass_energy hg sample lam hlam htrial
  obtain ⟨C, Z, hq, hclose⟩ := currents_comparison_potentials_cond h_operatorRate hd hg P hkappa cells
    Acc Aop Astar Adiss hAcc hAop hcell j hj reverse M Rpos Rzero hpos hzero lam hlam S hS nu trial htrial.1 hB
  have hclose' : ∀ᶠ n in atTop, ‖Xseq n - Z n‖ ≤
      (max C 0 * Real.sqrt B.toReal) * (nu n).1 ^ (2 * rho) := by
    filter_upwards [hclose] with n hn
    have he : (kappa / (24 * (d : ℝ))) / 2 = 2 * rho := by dsimp only [rho]; ring
    rw [he] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (nu n).2.le _))
  have hclose0 : Tendsto (fun n => ‖Xseq n - Z n‖) atTop (𝓝 0) := by
    have hh := (htrial.1.rpow_const_nhds_zero (show 0 < 2 * rho by positivity)).const_mul
      (max C 0 * Real.sqrt B.toReal)
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => norm_nonneg _) hclose'
  have hZ := current_weak_potential_comparison (X := Xseq) (Z := Z) (v := X)
    (current_weak_loadPair lam trial u w htrial.2.2) hclose0
  obtain ⟨Cgrad, hCgrad, hgrad⟩ := currents_gradient_extension_bound hg cells Aop Astar Adiss j hj
    reverse M lam hlam hb' hb1 hmono hKbar hindices
  have hBT : (B : EReal) < ⊤ := lt_top_iff_ne_top.mpr (fun he =>
    hB.ne (EReal.coe_ennreal_eq_top_iff.mp he))
  have hqreal (n : ℕ) : (q (Z n)).toReal ≤ B.toReal := by
    by_cases h : q (Z n) = ⊥
    · simp [h, ENNReal.toReal_nonneg]
    exact (EReal.toReal_le_toReal (hq n) h hBT.ne).trans_eq EReal.toReal_coe_ennreal
  have henergy (n : ℕ) : e n ≤ B := (le_add_left le_rfl).trans (le_iSup
    (fun m => ENNReal.ofReal (lam * ‖Xseq m‖ ^ 2) + e m) n)
  obtain ⟨W, hW, hw⟩ := current_weak_source_bounded (fun n => (trial n).2.1.2) w
    (fun f => (htrial.2.2 f).2)
  have hres := current_trial_residual_tendsto_zero hg sample nu htrial.1 trial hB henergy
  intro i psi
  let G := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
  obtain ⟨hG, hGc, K, hK, hHolder⟩ := current_streamTest_holder hg hα
    (by dsimp only [alpha]; linarith only [hg.1]) sample i psi
  let eps n := (nu n).1 ^ rho
  let F (e : ℝ) := convolutionVec ((current_bump e).normed volume) G
  let div (e : ℝ) (x : Vec d) := ∑ k : Fin d, fderiv ℝ (fun y => F e y k) x (basisVec k)
  have hval : Tendsto (fun e => -(∫ x in (Q : Set (Vec d)), u x * div e x)) (𝓝[>] (0 : ℝ)) (𝓝 (J i psi)) := by
    have h := hJ i psi current_bump (fun _ he => current_bump_rOut he)
    simpa only [div, F, G, current_convolutionVec_apply] using h
  have hmoll := current_limit_variable_smoothing hZ hG hGc hb hba hK
    hHolder
    (fun n F' hF' a b ha hb' hs hl => by
      have hh := hgrad (Rpos lam) (Rzero lam) S (hpos lam hlam) (hzero lam hlam) hS (Z n)
        ((hq n).trans_lt hBT) F' (continuous_pi fun k => (hF' k).1.continuous).continuousOn
        hF' a b ha hb' hs hl
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hqreal n)) hCgrad) (add_nonneg ha hb')))
    eps (fun n => Real.rpow_pos_of_pos (nu n).2 _) (htrial.1.rpow_const_nhds_zero hrho) hval
  have hptest : ∀ᶠ n in atTop,
      ‖(trial n).1.toH1Function.toScalarL2 - (WithLp.ofLp (Z n)).1‖ ≤
        (max C 0 * Real.sqrt B.toReal) * (nu n).1 ^ (2 * rho) :=
    hclose'.mono fun n hn => (WithLp.norm_fst_le (α := H) (β := H) (Xseq n - Z n)).trans hn
  have hcomp := current_mollified_potential_comparison hG hGc hα.le hK hrho
    (show 0 ≤ max C 0 * Real.sqrt B.toReal by positivity) hHolder
    nu htrial.1 (fun n => (trial n).1.toH1Function.toScalarL2) (fun n => (WithLp.ofLp (Z n)).1) hptest
  let T (v : ScalarL2 (Q : Set (Vec d))) (n : ℕ) :=
    -(∫ x in (Q : Set (Vec d)), v x * div (eps n) x)
  let v (n : ℕ) := (trial n).1.toH1Function.toScalarL2
  let z (n : ℕ) := (WithLp.ofLp (Z n)).1
  change Tendsto (fun n => T (z n) n) atTop (𝓝 (J i psi)) at hmoll
  change Tendsto (fun n => T (v n) n - T (z n) n) atTop (𝓝 0) at hcomp
  have hsm := hmoll.add hcomp
  have hvs : Tendsto (fun n => T (v n) n) atTop (𝓝 (J i psi)) := by
    rw [add_zero] at hsm
    refine hsm.congr fun n => ?_
    abel
  let A (G' : Vec d → Vec d) (n : ℕ) :=
    ∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (G' x)
  have hgradsm : Tendsto (fun n => A (F (eps n)) n) atTop (𝓝 (J i psi)) :=
    hvs.congr fun n => (current_smooth_gradient_pairing Q.isOpen.measurableSet (trial n).1
      (fun k => current_convolutionVec_component_smooth hG hGc (current_bump (eps n)) k)).symm
  have hdiff := current_variable_smoothing_error hg j reverse M (hcell M) hjcell hb' hb1 hba hK hrho
    hG hGc hHolder nu htrial.1 trial B W hB hW henergy hw
  change Tendsto (fun n => A (F (eps n)) n - A G n) atTop (𝓝 0) at hdiff
  have hgradG : Tendsto (A G) atTop (𝓝 (J i psi)) := by
    have hh := hgradsm.sub hdiff
    rw [sub_zero] at hh
    exact hh.congr fun n => sub_sub_cancel _ _
  let target (n : ℕ) := ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x
  have hres' : Tendsto (fun n => target n - A G n) atTop (𝓝 0) :=
    current_residual_pairing_tendsto_zero hg sample trial hres i psi
  have hfinal := hgradG.add hres'
  rw [add_zero] at hfinal
  exact hfinal.congr fun n => by change A G n + (target n - A G n) = target n; abel

end SpontaneousStochasticity.Current
