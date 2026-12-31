module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Frozen.Defs.CurrentEnergy
public import SpontaneousStochasticity.Frozen.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function

/-! # The two-load quadratic form and its resolvent representation -/

public section

namespace SpontaneousStochasticity.Interfaces.Twoform

open Filter Homogenization MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology
open Occupation Oplimit

universe u

/-- The real Hilbert space of the potential and the scaled source (`sections/10-currents.tex:230`). -/
abbrev LoadPair {d : ℕ} (Q : Set (Vec d)) :=
  WithLp 2 (ScalarL2 Q × ScalarL2 Q)

/-- The minimized energy of a potential and a scaled source (`sections/10-currents.tex:230–235`).
An empty admissible set has infimum infinity. -/
@[expose] noncomputable def loadsForm {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (X : LoadPair (Q : Set (Vec d))) : ℝ≥0∞ :=
  ENNReal.ofReal (lam * ‖X‖ ^ 2) +
    sInf {e | ∃ trial : DirichletTrial Q,
      trial.1.toH1Function.toScalarL2 = (WithLp.ofLp X).1 ∧
      trial.2.1.2 = lam • (WithLp.ofLp X).2 ∧
      e = currentEnergy hg j nu trial.1.toH1Function trial.2}

/-- The statement of `e.loads.form` (`sections/10-currents.tex:230–235`). The form takes the indicated value
on H¹₀ and infinity off H¹₀. -/
@[expose] def loadsFormStmt : Prop :=
  ∀ (d : ℕ) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) (nu : {r : ℝ // 0 < r}) (lam : ℝ), 0 < lam →
    let Q := triadicCube d M
    ∀ X : LoadPair (Q : Set (Vec d)),
      (∀ v : H10Function (Q : Set (Vec d)),
        v.toH1Function.toScalarL2 = (WithLp.ofLp X).1 →
        loadsForm hg j nu lam X =
          ENNReal.ofReal (lam * ‖X‖ ^ 2) +
            sInf {e | ∃ current : CurrentWithDivergence Q,
              current.1.2 = lam • (WithLp.ofLp X).2 ∧
              e = currentEnergy hg j nu v.toH1Function current}) ∧
      ((¬ ∃ v : H10Function (Q : Set (Vec d)),
        v.toH1Function.toScalarL2 = (WithLp.ofLp X).1) →
          loadsForm hg j nu lam X = ⊤)

/-- The inverse on the two-load space given by the forward and adjoint operators
(`sections/10-currents.tex:239–243,279`). -/
@[expose] noncomputable def twoLoadOperator {d : ℕ} {Q : Set (Vec d)} (lam : ℝ)
    (R S : ScalarL2 Q →L[ℝ] ScalarL2 Q) : LoadPair Q →L[ℝ] LoadPair Q :=
  let fst := WithLp.fstL 2 ℝ (ScalarL2 Q) (ScalarL2 Q)
  let snd := WithLp.sndL 2 ℝ (ScalarL2 Q) (ScalarL2 Q)
  let plus := R.comp (fst + snd)
  let minus := S.comp (fst - snd)
  let v := (1 / 2 : ℝ) • (plus + minus)
  let h := (1 / 2 : ℝ) • (plus - minus)
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 Q) (ScalarL2 Q)).symm.toContinuousLinearMap.comp
    (v.prod (lam⁻¹ • snd - h))

/-- The real quadratic conjugate, with positive infinity allowed
(`sections/10-currents.tex:244,269`). -/
@[expose] noncomputable def twoLoadConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : H →L[ℝ] H) (X : H) : EReal :=
  ⨆ F : H, ((2 * inner ℝ F X - inner ℝ F (B F) : ℝ) : EReal)

/-- The nonnegative square root in the Legendre formula
(`sections/10-currents.tex:266–271`). -/
@[expose] def isPositiveSquareRoot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B S : H →L[ℝ] H) : Prop :=
  S.IsPositive ∧ S.comp S = B

/-- Each nonnegative bounded operator on a real Hilbert space has a unique nonnegative root. -/
@[expose] def positiveSquareRootExistsUniqueStmt : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    ∀ B : H →L[ℝ] H, B.IsPositive → ∃! S, isPositiveSquareRoot B S

/-- The statement of `e.legendre` (`sections/10-currents.tex:266–271`). The quadratic conjugate is the least
squared norm of a square-root preimage. -/
@[expose] def legendreStmt : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    ∀ B : H →L[ℝ] H, B.IsPositive →
    ∀ S : H →L[ℝ] H, isPositiveSquareRoot B S →
      ∀ X : H, twoLoadConjugate B X = sInf {a : EReal |
        ∃ Y : H, S Y = X ∧ a = ((‖Y‖ ^ 2 : ℝ) : EReal)}

/-- The source objective for the two-load minimization, scaled by two. -/
@[expose] noncomputable def loadsObjective {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (F X : LoadPair (Q : Set (Vec d))) : EReal :=
  (loadsForm hg j nu lam X : EReal) - ((2 * inner ℝ F X : ℝ) : EReal)

/-- The Poisson equation for the least residual and its associated current
(`sections/10-currents.tex:239,248–250`). -/
@[expose] def isTwoLoadPoissonCurrent {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (lam : ℝ)
    (v : H10Function (Q : Set (Vec d))) (z : ScalarL2 (Q : Set (Vec d)))
    (psi : H10Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q) : Prop :=
  current.1.2 = lam • z ∧
    ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), ∀ i : Fin d,
      current.1.1 x i =
        matVecMul (anchoredStream hg j x) (v.toH1Function.grad x) i +
          psi.toH1Function.grad x i

/-- The two-load formula on a fixed cube at positive viscosity
(`sections/10-currents.tex:239–264`). -/
@[expose] def isTwoLoadFormula {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ)
    (R : ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d))) : Prop :=
  let H := ScalarL2 (Q : Set (Vec d))
  ∀ F : LoadPair (Q : Set (Vec d)),
      let (f₁, f₂) := WithLp.ofLp F
      let X := twoLoadOperator lam R R.adjoint F
      ∃ v h : H10Function (Q : Set (Vec d)),
        v.toH1Function.toScalarL2 + h.toH1Function.toScalarL2 = R (f₁ + f₂) ∧
        v.toH1Function.toScalarL2 - h.toH1Function.toScalarL2 = R.adjoint (f₁ - f₂) ∧
        X = WithLp.toLp 2 (v.toH1Function.toScalarL2, lam⁻¹ • f₂ - h.toH1Function.toScalarL2) ∧
        (∀ Y, loadsObjective hg j nu lam F X ≤ loadsObjective hg j nu lam F Y) ∧
        (∀ Y, (∀ Z, loadsObjective hg j nu lam F Y ≤ loadsObjective hg j nu lam F Z) → Y = X) ∧
        (∃ current : CurrentWithDivergence Q,
          isTwoLoadPoissonCurrent hg j lam v (WithLp.ofLp X).2 (nu.1 • h) current) ∧
        ∀ test : H10Function (Q : Set (Vec d)),
          let grad := fun a : H10Function (Q : Set (Vec d)) => a.toH1Function.grad
          let vL2 := v.toH1Function.toScalarL2
          let hL2 := h.toH1Function.toScalarL2
          let testL2 := test.toH1Function.toScalarL2
          (lam * inner ℝ vL2 testL2 +
            (∫ x in (Q : Set (Vec d)),
              vecDot (nu.1 • grad v x + matVecMul (anchoredStream hg j x) (grad h x))
                (grad test x)) = inner ℝ f₁ testL2) ∧
          (lam * inner ℝ hL2 testL2 +
            (∫ x in (Q : Set (Vec d)),
              vecDot (nu.1 • grad h x + matVecMul (anchoredStream hg j x) (grad v x))
                (grad test x)) = inner ℝ f₂ testL2) ∧
          ∀ (z' : H) (psi' : H10Function (Q : Set (Vec d))) (current' : CurrentWithDivergence Q),
            isTwoLoadPoissonCurrent hg j lam test z' psi' current' →
            let X' := WithLp.toLp 2 (testL2, z')
            lam * inner ℝ X X' + nu.1 * (∫ x in (Q : Set (Vec d)), vecDot (grad v x) (grad test x)) +
              (∫ x in (Q : Set (Vec d)), vecDot (grad h x) (grad psi' x)) = inner ℝ F X'

/-- The statement of `e.loads.formula` (`sections/10-currents.tex:239–243`). The unique minimizing pair and
its two Dirichlet potentials. -/
@[expose] def loadsFormulaStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam),
    let H := ScalarL2 (triadicCube d M : Set (Vec d))
    ∀ R : H →L[ℝ] H, isViscousKilledOperator hg j M lam hlam.le nu R →
      isTwoLoadFormula (Q := triadicCube d M) hg j nu lam R

/-- The statement of `l.two.loads` (`sections/10-currents.tex:237–245`). The minimized form is closed, attains
its current infimum and is the quadratic conjugate of the positive two-load operator. -/
@[expose] def twoLoadsStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam),
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    let form := fun X : LoadPair (Q : Set (Vec d)) => loadsForm hg j nu lam X
    LowerSemicontinuous form ∧
    (∀ (a : ℝ) X, form (a • X) = ENNReal.ofReal (a ^ 2) * form X) ∧
    (∀ X Y, form (X + Y) + form (X - Y) = 2 * form X + 2 * form Y) ∧
    (∀ (v : H10Function (Q : Set (Vec d))) (z : H),
      ∃ (psi : H10Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q),
        isTwoLoadPoissonCurrent hg j lam v z psi current ∧
        ∀ other : CurrentWithDivergence Q, other.1.2 = lam • z →
          currentEnergy hg j nu v.toH1Function current ≤
            currentEnergy hg j nu v.toH1Function other) ∧
    ∀ R : H →L[ℝ] H, isViscousKilledOperator hg j M lam hlam.le nu R →
      let B := twoLoadOperator lam R R.adjoint
      isTwoLoadFormula (Q := Q) hg j nu lam R ∧
      B.IsPositive ∧ (lam⁻¹ • (1 : LoadPair (Q : Set (Vec d)) →L[ℝ]
        LoadPair (Q : Set (Vec d))) - B).IsPositive ∧
      ∀ X : LoadPair (Q : Set (Vec d)), (loadsForm hg j nu lam X : EReal) = twoLoadConjugate B X

/-- The statement of `p.closed.cube` (strong adjoint) (`sections/10-currents.tex:207`). Reversal gives the
adjoint of the strong limit. -/
@[expose] def closedCubeStrongAdjointStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (Acc : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc →
    ∀ (sample : OmegaReg d gamma), sample.1 ∈ Acc → ∀ (M : ℕ+) (lam : ℝ) (hlam : 0 < lam),
    let H := ScalarL2 (triadicCube d M : Set (Vec d))
    ∀ R S : H →L[ℝ] H,
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
          ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
        R.adjoint = S

/-- The statement of `e.loads.rate` (`sections/10-currents.tex:279–283`). Strong convergence and the
operator-norm comparison for the two-load operators. -/
@[expose] def loadsRateStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam),
      let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
        (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
        Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
        Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
          ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
        let B := twoLoadOperator lam R S
        let Bpos := fun nu => twoLoadOperator lam (Rpos nu) (Rpos nu).adjoint
        B.IsPositive ∧
        (∀ F, Tendsto (fun nu => Bpos nu F) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (B F))) ∧
        ∀ nu, ‖Bpos nu - B‖ ≤ ‖Rpos nu - R‖ + ‖(Rpos nu).adjoint - S‖ ∧
          ‖Rpos nu - R‖ + ‖(Rpos nu).adjoint - S‖ = 2 * ‖Rpos nu - R‖

end SpontaneousStochasticity.Interfaces.Twoform
