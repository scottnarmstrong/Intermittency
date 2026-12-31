module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.EqualLoad
import SpontaneousStochasticity.Current.Mosco
import SpontaneousStochasticity.Current.RangeDensity
import SpontaneousStochasticity.Current.Recovery
import SpontaneousStochasticity.Current.RelaxationLower
import SpontaneousStochasticity.Current.RelaxationUpper
import SpontaneousStochasticity.Current.Variational
import SpontaneousStochasticity.Twoform.Form
import SpontaneousStochasticity.Twoform.Legendre
import SpontaneousStochasticity.Twoform.Rate
import SpontaneousStochasticity.Twoform.SquareRoot
import SpontaneousStochasticity.Twoform.TwoLoads

/-! # The relaxed energy results using the proved two-load formulas -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces Interfaces.Occupation Interfaces.Oplimit
open Interfaces.Twoform MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Ring Topology

universe u

/-- Weak liminf inequality for the minimized two-load forms. -/
theorem currents_mosco_liminf
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ (nu : ℕ → {r : ℝ // 0 < r}),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∀ (Xseq : ℕ → LoadPair (triadicCube d M : Set (Vec d)))
        (X : LoadPair (triadicCube d M : Set (Vec d))),
      (∀ F, Tendsto (fun n => inner ℝ F (Xseq n)) atTop (𝓝 (inner ℝ F X))) →
      twoLoadConjugate (twoLoadOperator lam R S) X ≤
        liminf (fun n => (loadsForm hg sample (nu n) lam (Xseq n) : EReal)) atTop :=
  currents_mosco_liminf_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam

/-- Finite-form loads are approximated by range elements in value and in norm. -/
theorem currents_range_density {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : H →L[ℝ] H} (hB : B.IsPositive)
    {X : H} (hX : twoLoadConjugate B X < ⊤) :
    let T := fun delta : ℝ => B * (B + delta • 1)⁻¹ʳ
    (∀ delta > 0, T delta X ∈ B.range) ∧
    Tendsto (fun delta => T delta X) (𝓝[>] 0) (𝓝 X) ∧
    Tendsto (fun delta => twoLoadConjugate B (T delta X)) (𝓝[>] 0)
      (𝓝 (twoLoadConjugate B X)) := by
  obtain ⟨S, hS, _⟩ := SpontaneousStochasticity.Twoform.positiveSquareRootExistsUniqueStmt_cond H B hB
  exact currents_range_density_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond hB hS hX

/-- Strong recovery for the minimized two-load forms at prescribed viscosities. -/
theorem currents_mosco_recovery
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      let K := LoadPair (triadicCube d M : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      let B := twoLoadOperator lam R S
      ∀ (nu : ℕ → {r : ℝ // 0 < r}),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∀ X : K, twoLoadConjugate B X < ⊤ →
      ∃ Xseq : ℕ → K, Tendsto Xseq atTop (𝓝 X) ∧
        (∀ n, loadsForm hg sample (nu n) lam (Xseq n) < ⊤) ∧
        Tendsto (fun n => (loadsForm hg sample (nu n) lam (Xseq n) : EReal)) atTop
          (𝓝 (twoLoadConjugate B X)) := by
  intro sample H K Rpos R S hpos hR hS B
  have hB := (SpontaneousStochasticity.Twoform.loadsRateStmt_cond d gamma hg
    cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS).1
  obtain ⟨root, hroot, _⟩ := SpontaneousStochasticity.Twoform.positiveSquareRootExistsUniqueStmt_cond K B hB
  exact currents_mosco_recovery_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS root hroot

/-- Optimizing the viscosity gives the upper bound by the relaxed product. -/
theorem currents_relaxation_upper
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
        (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal ≤
          ENNReal.ofReal (lam * ‖X‖ ^ 2) +
            2 * currentRelaxation hg sample (WithLp.ofLp X).1 (lam • (WithLp.ofLp X).2) :=
  currents_relaxation_upper_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam

/-- Recovery of the minimizing trials gives the lower bound by the relaxed product. -/
theorem currents_relaxation_lower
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
          (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal :=
  currents_relaxation_lower_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam

/-- The limiting two-load form is the mass plus twice the relaxed product. -/
theorem currents_limit_form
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
            2 * currentRelaxation hg sample (WithLp.ofLp X).1 (lam • (WithLp.ofLp X).2) :=
  currents_limit_form_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam

/-- Completion of the square in the equal-load case. -/
theorem currents_equal_load_square
    {d : ℕ} {Q : Set (Vec d)} {lam : ℝ} (hlam : 0 < lam)
    (R T : ScalarL2 Q →L[ℝ] ScalarL2 Q) (u w f : ScalarL2 Q)
    : let B := twoLoadOperator lam R T
      let F : LoadPair Q := WithLp.toLp 2 (f, f)
      let X : LoadPair Q := WithLp.toLp 2 (u, lam⁻¹ • w)
      ∀ root, B.IsPositive → isPositiveSquareRoot B root →
      ∀ Y ∈ B.kerᗮ, root Y = X →
        ‖Y - root F‖ ^ 2 =
          (twoLoadConjugate B X).toReal - lam * ‖X‖ ^ 2 - 2 * inner ℝ u w +
            lam⁻¹ * ‖lam • u + w - f‖ ^ 2 :=
  currents_equal_load_square_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond hlam R T u w f

/-- The equal-load identity in terms of the relaxed product
(`sections/10-currents.tex:304–309`). -/
theorem currents_equal_load_identity {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
    (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
    Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ u w f : H,
      let B := twoLoadOperator lam R S
      let F : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (f, f)
      let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
      ∀ root, isPositiveSquareRoot B root → ∀ Y ∈ B.kerᗮ, root Y = X →
      (1 / 2 : ℝ) * ‖Y - root F‖ ^ 2 =
        (currentRelaxation hg sample u w).toReal - inner ℝ u w + ‖lam • u + w - f‖ ^ 2 / (2 * lam) := by
  intro sample Q H Rpos R S hpos hR hS u w f B F X root hroot Y hY hX
  have hB := (SpontaneousStochasticity.Twoform.loadsRateStmt_cond d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS).1
  have hq := current_conjugate_eq_norm_sq_cond SpontaneousStochasticity.Twoform.legendreStmt_cond hB hroot hY
  rw [hX] at hq
  have hform := currents_limit_form hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS X
  change (twoLoadConjugate B X).toENNReal = ENNReal.ofReal (lam * ‖X‖ ^ 2) +
    2 * currentRelaxation hg sample u (lam • (lam⁻¹ • w)) at hform
  rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] at hform
  have hphi : currentRelaxation hg sample u w ≠ ⊤ := by
    intro ht
    rw [hq, EReal.real_coe_toENNReal, ht, ENNReal.mul_top (by norm_num), add_top] at hform
    exact ENNReal.ofReal_ne_top hform
  have hreal := congrArg ENNReal.toReal hform
  rw [hq, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hphi),
    ENNReal.toReal_ofReal (mul_nonneg hlam.le (sq_nonneg _)), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have hsq := currents_equal_load_square hlam R S u w f root hB hroot Y hY hX
  change ‖Y - root F‖ ^ 2 = (twoLoadConjugate B X).toReal - lam * ‖X‖ ^ 2 - 2 * inner ℝ u w +
    lam⁻¹ * ‖lam • u + w - f‖ ^ 2 at hsq
  rw [hq, EReal.toReal_coe, hreal] at hsq
  rw [hsq]
  field_simp
  ring

/-- The unscaled trial energy satisfies the weak liminf bound. -/
theorem currents_variational_liminf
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
              energy n) atTop :=
  currents_variational_liminf_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond
    SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond
    SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam

/-- Part (ii) of the potentials and currents proposition
(`sections/02-ideas.tex:319`). For every prescribed vanishing sequence, trials
recover the finite relaxed energy and converge strongly in both scalar components. -/
theorem currents_variational_recovery {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
    (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
    Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ (u w : H), currentRelaxation hg sample u w < ⊤ →
    ∀ (nu : ℕ → {r : ℝ // 0 < r}), Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      ∃ trial : ℕ → DirichletTrial Q,
        Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 u) ∧
        Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) ∧
        Tendsto (fun n => ENNReal.ofReal
          (lam * ‖(trial n).1.toH1Function.toScalarL2‖ ^ 2 + lam⁻¹ * ‖(trial n).2.1.2‖ ^ 2) +
          currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2) atTop
            (𝓝 (ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2) + 2 * currentRelaxation hg sample u w)) := by
  intro sample Q H Rpos R S hpos hR hS u w hphi nu hnu
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  let q := twoLoadConjugate (twoLoadOperator lam R S) X
  have hw : lam • (lam⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hmass (Y : LoadPair (Q : Set (Vec d))) :
      lam * ‖Y‖ ^ 2 = lam * ‖(WithLp.ofLp Y).1‖ ^ 2 + lam⁻¹ * ‖lam • (WithLp.ofLp Y).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change lam * (‖(WithLp.ofLp Y).1‖ ^ 2 + ‖(WithLp.ofLp Y).2‖ ^ 2) = _
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    field_simp
  have hq : q.toENNReal = ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2) +
      2 * currentRelaxation hg sample u w := by
    have hh := currents_limit_form hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS X
    rw [hmass] at hh
    change q.toENNReal = ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖lam • (lam⁻¹ • w)‖ ^ 2) +
      2 * currentRelaxation hg sample u (lam • (lam⁻¹ • w)) at hh
    rwa [hw] at hh
  have hfin : q < ⊤ := lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mp
    (by rw [hq]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by norm_num) hphi.ne⟩))
  obtain ⟨Y, trial, hconv, htrial, hval⟩ := currents_minimizing_recovery_cond
    SpontaneousStochasticity.Twoform.loadsFormStmt_cond SpontaneousStochasticity.Twoform.legendreStmt_cond
    SpontaneousStochasticity.Twoform.loadsRateStmt_cond SpontaneousStochasticity.Twoform.twoLoadsStmt_cond
    hg cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS nu hnu X hfin
  refine ⟨trial, ?_, ?_, ?_⟩
  · have hh : Tendsto (fun n => (WithLp.ofLp (Y n)).1) atTop (𝓝 u) :=
      (WithLp.fstL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv
    exact hh.congr fun n => (htrial n).1.symm
  · have hh : Tendsto (fun n => lam • (WithLp.ofLp (Y n)).2) atTop (𝓝 (lam • (lam⁻¹ • w))) :=
      ((WithLp.sndL 2 ℝ H H).continuous.continuousAt.tendsto.comp hconv).const_smul lam
    rw [hw] at hh
    exact hh.congr fun n => (htrial n).2.1.symm
  · rw [← hq]
    apply hval.congr
    intro n
    rw [(htrial n).2.2, hmass, (htrial n).1, (htrial n).2.1]

end SpontaneousStochasticity.Current
