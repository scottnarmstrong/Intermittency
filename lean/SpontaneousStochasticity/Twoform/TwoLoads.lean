module

public import SpontaneousStochasticity.Twoform.Formula
import SpontaneousStochasticity.Twoform.ClosedForm
import SpontaneousStochasticity.Twoform.Bounds
import SpontaneousStochasticity.Twoform.LiftedRange

/-! # The quadratic form at positive viscosity -/

public section

namespace SpontaneousStochasticity.Twoform

open Homogenization TopologicalSpace MeasureTheory Interfaces.Twoform
open scoped ENNReal

/-- A fixed admissible trial bounds the minimized energy at its two loads. -/
theorem twoform_loadsForm_le_trial {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (trial : DirichletTrial Q) :
    let X : LoadPair (Q : Set (Vec d)) :=
      WithLp.toLp 2 (trial.1.toH1Function.toScalarL2, lam⁻¹ • trial.2.1.2)
    loadsForm hg j nu lam X ≤ ENNReal.ofReal (lam * ‖X‖ ^ 2) +
      currentEnergy hg j nu trial.1.toH1Function trial.2 := by
  intro X
  have he : trial.2.1.2 = lam • (WithLp.ofLp X).2 := by
    change trial.2.1.2 = lam • (lam⁻¹ • trial.2.1.2)
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [twoform_loadsForm_at_potential hg j nu lam X trial.1 rfl]
  have hmem : currentEnergy hg j nu trial.1.toH1Function trial.2 ∈
      {e | ∃ current : CurrentWithDivergence Q, current.1.2 = lam • (WithLp.ofLp X).2 ∧
        e = currentEnergy hg j nu trial.1.toH1Function current} := ⟨trial.2, he, rfl⟩
  exact add_le_add_right (sInf_le hmem) _

/-- Closedness, minimality, explicit inversion and quadratic duality on a
triadic cube at positive viscosity. -/
theorem twoLoadsStmt_cond : twoLoadsStmt := by
  intro d _ gamma hg j M nu lam hlam
  dsimp only
  let Q := triadicCube d M
  let hQ := twoform_triadic_domain (d := d) M
  let K := twoform_streamMultiplier (Q := Q) hg j hQ
  refine ⟨twoform_loadsForm_lowerSemicontinuous hg j hQ nu lam hlam,
    twoform_loadsForm_smul hg j hQ nu lam hlam, twoform_loadsForm_parallelogram hg j hQ nu lam hlam,
    ?_, ?_⟩
  · intro v z
    obtain ⟨psi, current, hc, _⟩ := twoform_exists_poisson_current hg j hQ lam v z
    exact ⟨psi, current, hc, twoform_currentEnergy_minimal hg j hQ nu lam hc⟩
  · intro R hR
    have hb := twoform_viscous_operator_eq_comp_adjoint hg j M lam hlam nu R hR
    change twoLoadOperator lam R R.adjoint = twoform_energyOperator hQ K nu lam hlam at hb
    refine ⟨loadsFormulaStmt_cond d gamma hg j M nu lam hlam R hR, ?_⟩
    rw [hb]
    exact ⟨twoform_energyOperator_positive hQ K nu lam hlam,
      twoform_energyOperator_le_discount hQ K nu lam hlam,
      twoform_loadsForm_conjugate hg j hQ nu lam hlam⟩

/-- The square-root range for the explicit viscous forward-adjoint formula. -/
theorem twoform_viscous_squareRoot_range
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam) (nu : {r : ℝ // 0 < r})
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : Interfaces.Occupation.isViscousKilledOperator hg j M lam hlam.le nu R)
    (S : LoadPair (triadicCube d M : Set (Vec d)) →L[ℝ] LoadPair (triadicCube d M : Set (Vec d)))
    (hS : isPositiveSquareRoot (twoLoadOperator lam R R.adjoint) S)
    (X : LoadPair (triadicCube d M : Set (Vec d))) :
    (X ∈ Set.range S ↔ ∃ v : H10Function (triadicCube d M : Set (Vec d)),
      v.toH1Function.toScalarL2 = X.ofLp.1) ∧
      ∀ Y : LoadPair (triadicCube d M : Set (Vec d)),
        S Y = X → loadsForm hg j nu lam X = ENNReal.ofReal (‖Y‖ ^ 2) := by
  let hQ := twoform_triadic_domain (d := d) M
  have he := twoform_viscous_operator_eq_comp_adjoint hg j M lam hlam nu R hR
  exact twoform_squareRoot_range hg j hQ nu lam hlam S (he ▸ hS) X

end SpontaneousStochasticity.Twoform
