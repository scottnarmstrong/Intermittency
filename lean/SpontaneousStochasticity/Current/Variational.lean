module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Mosco
import SpontaneousStochasticity.Current.RelaxationLower
import SpontaneousStochasticity.Current.RelaxationUpper
import SpontaneousStochasticity.Current.TrialForm

/-! # The relaxed limit form and the weak trial lower bound -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces Interfaces.Occupation Interfaces.Oplimit
open Interfaces.Twoform MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

/-- Weak scalar pairings on the potential and on the source give weak
convergence in the two-load Hilbert space. -/
theorem current_weak_loadPair {d : ℕ} {Q : Opens (Vec d)} (lam : ℝ)
    (trial : ℕ → DirichletTrial Q) (u w : ScalarL2 (Q : Set (Vec d)))
    (hw : ∀ f : ScalarL2 (Q : Set (Vec d)),
      Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).1.toH1Function.toFun x * f x)
        atTop (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
      Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x)
        atTop (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))) :
    ∀ F : LoadPair (Q : Set (Vec d)), Tendsto (fun n => inner ℝ F
      (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2, lam⁻¹ • (trial n).2.1.2)))
      atTop (𝓝 (inner ℝ F (WithLp.toLp 2 (u, lam⁻¹ • w)))) := by
  intro F
  let f := (WithLp.ofLp F).1
  let g := (WithLp.ofLp F).2
  have hscalar (a b : ScalarL2 (Q : Set (Vec d))) :
      inner ℝ a b = ∫ x in (Q : Set (Vec d)), b x * a x := by
    rw [← real_inner_comm a b]
    simp only [L2.inner_def, Real.inner_apply]
  have hpot (n : ℕ) : inner ℝ f (trial n).1.toH1Function.toScalarL2 =
      ∫ x in (Q : Set (Vec d)), (trial n).1.toH1Function.toFun x * f x := by
    rw [hscalar]
    exact integral_congr_ae ((trial n).1.toH1Function.coeFn_toScalarL2.mono
      fun x hx => congrArg (· * f x) hx)
  simp only [WithLp.prod_inner_apply, real_inner_smul_right]
  change Tendsto (fun n => inner ℝ f (trial n).1.toH1Function.toScalarL2 +
    lam⁻¹ * inner ℝ g (trial n).2.1.2) atTop (𝓝 (inner ℝ f u + lam⁻¹ * inner ℝ g w))
  simp_rw [hpot, hscalar g, hscalar f u]
  exact (hw f).1.add (((hw g).2).const_mul lam⁻¹)

private theorem current_norm_loadPair_scaled {d : ℕ} {Q : Set (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) (u w : ScalarL2 Q) :
    lam * ‖(WithLp.toLp 2 (u, lam⁻¹ • w) : LoadPair Q)‖ ^ 2 =
      lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change lam * (‖u‖ ^ 2 + ‖lam⁻¹ • w‖ ^ 2) = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  field_simp

/-- The limit two-load form equals the mass plus twice the relaxed product.
Conditional on `e.loads.form`, `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_limit_form_cond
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
        (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal =
          ENNReal.ofReal (lam * ‖X‖ ^ 2) +
            2 * currentRelaxation hg sample (WithLp.ofLp X).1 (lam • (WithLp.ofLp X).2) := by
  intro sample Q H Rpos R S hpos hR hS X
  apply le_antisymm
  · exact currents_relaxation_upper_cond h_loadsRate h_twoLoads hg cells Aop Astar Adiss j hj
      reverse M lam hlam Rpos R S hpos hR hS X
  · exact currents_relaxation_lower_cond h_loadsForm h_legendre h_loadsRate
      h_twoLoads hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS X

/-- Weak liminf bound for the energy of the given currents and potentials,
with the unscaled negative divergence in the mass term.
Conditional on `e.loads.form`, `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_variational_liminf_cond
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
      ∀ (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q) (u w : H),
        Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
        (∀ f : H,
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
            (trial n).1.toH1Function.toFun x * f x) atTop
            (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x) atTop
            (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))) →
        let energy := fun n => currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
        ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2) + 2 * currentRelaxation hg sample u w ≤
          liminf (fun n => ENNReal.ofReal
            (lam * ‖(trial n).1.toH1Function.toScalarL2‖ ^ 2 + lam⁻¹ * ‖(trial n).2.1.2‖ ^ 2) +
              energy n) atTop := by
  intro sample Q H Rpos R S hpos hR hS nu trial u w hnu hweak energy
  let Xseq (n : ℕ) : LoadPair (Q : Set (Vec d)) :=
    WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2, lam⁻¹ • (trial n).2.1.2)
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  have hlim := currents_mosco_liminf_cond h_loadsRate h_twoLoads hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS nu hnu Xseq X (current_weak_loadPair lam trial u w hweak)
  rw [← current_coe_ennreal_liminf] at hlim
  have hform := currents_limit_form_cond h_loadsForm h_legendre h_loadsRate h_twoLoads hg
    cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS X
  have hw (z : H) : lam • (lam⁻¹ • z) = z := by
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hlim' := EReal.toENNReal_le_toENNReal hlim
  rw [EReal.toENNReal_coe, hform] at hlim'
  change ENNReal.ofReal (lam * ‖X‖ ^ 2) + 2 * currentRelaxation hg sample u (lam • (lam⁻¹ • w)) ≤
    _ at hlim'
  rw [hw, show lam * ‖X‖ ^ 2 = _ from current_norm_loadPair_scaled hlam u w] at hlim'
  refine hlim'.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  have hmin := current_loadsForm_le_trial hg sample (nu n) lam (Xseq n) (trial n)
    rfl (hw _).symm
  have hn := current_norm_loadPair_scaled hlam (trial n).1.toH1Function.toScalarL2 (trial n).2.1.2
  change lam * ‖Xseq n‖ ^ 2 = _ at hn
  rwa [hn] at hmin

end SpontaneousStochasticity.Current
