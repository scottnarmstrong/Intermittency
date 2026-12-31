module

public import SpontaneousStochasticity.Interfaces.Twoform
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The two-load energy on and off the form domain -/

public section

namespace SpontaneousStochasticity.Twoform

open Homogenization MeasureTheory TopologicalSpace Interfaces.Twoform
open scoped ENNReal

/-- Changing the representative of the scalar (L^2) load preserves its weak gradient. -/
theorem twoform_grad_ae_of_value_eq {d : ℕ} {Q : Opens (Vec d)}
    {u v : H1Function (Q : Set (Vec d))} (h : u.toScalarL2 = v.toScalarL2) :
    u.grad =ᵐ[volume.restrict (Q : Set (Vec d))] v.grad := by
  have huv : u.toFun =ᵐ[volume.restrict (Q : Set (Vec d))] v.toFun :=
    u.coeFn_toScalarL2.symm.trans (h ▸ v.coeFn_toScalarL2)
  have hc : ∀ i : Fin d, (fun x => u.grad x i) =ᵐ[volume.restrict (Q : Set (Vec d))]
      fun x => v.grad x i := by
    intro i
    refine HasWeakPartialDerivOn.ae_eq Q.isOpen ?_ ?_ (u.hasWeakGradient i) ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((u.gradMemL2 i).locallyIntegrable (by norm_num))
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((v.gradMemL2 i).locallyIntegrable (by norm_num))
    · intro phi hphi hcompact hsupport
      exact (integral_congr_ae (huv.mono fun x hx =>
        congrArg (fun t => t * fderiv ℝ phi x (basisVec i)) hx)).trans
        (v.hasWeakGradient i phi hphi hcompact hsupport)
  exact (ae_all_iff.2 hc).mono fun _ hx => funext hx

private theorem twoform_currentEnergy_congr {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (current : CurrentWithDivergence Q)
    {u v : H1Function (Q : Set (Vec d))} (h : u.toScalarL2 = v.toScalarL2) :
    currentEnergy hg j nu u current = currentEnergy hg j nu v current := by
  have he := twoform_grad_ae_of_value_eq (Q := Q) h
  have hgrad := eLpNorm_congr_ae (p := 2) (he.mono fun _ hx => congrArg (WithLp.toLp 2) hx)
  have hres : currentResidual hg j u current =ᵐ[volume.restrict (Q : Set (Vec d))]
      currentResidual hg j v current := by
    filter_upwards [he] with x hx
    simp only [currentResidual, hx]
  simp only [currentEnergy, hgrad, eLpNorm_congr_ae hres]

/-- At a zero-trace potential the form is exactly the infimum over currents
with the prescribed negative divergence. -/
theorem twoform_loadsForm_at_potential {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (X : LoadPair (Q : Set (Vec d)))
    (v : H10Function (Q : Set (Vec d))) (hv : v.toH1Function.toScalarL2 = (WithLp.ofLp X).1) :
    loadsForm hg j nu lam X =
      ENNReal.ofReal (lam * ‖X‖ ^ 2) +
        sInf {e | ∃ current : CurrentWithDivergence Q,
          current.1.2 = lam • (WithLp.ofLp X).2 ∧
          e = currentEnergy hg j nu v.toH1Function current} := by
  unfold loadsForm
  congr 2
  ext e
  constructor
  · rintro ⟨trial, hv', hz, rfl⟩
    exact ⟨trial.2, hz, twoform_currentEnergy_congr hg j nu trial.2 (hv'.trans hv.symm)⟩
  · rintro ⟨current, hz, rfl⟩
    exact ⟨(⟨v, current⟩ : DirichletTrial Q), hv, hz, rfl⟩

/-- The extension is infinite when the potential has no zero-trace representative. -/
theorem twoform_loadsForm_off_domain {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (X : LoadPair (Q : Set (Vec d)))
    (hv : ¬ ∃ v : H10Function (Q : Set (Vec d)), v.toH1Function.toScalarL2 = (WithLp.ofLp X).1) :
    loadsForm hg j nu lam X = ⊤ := by
  have hempty : {e | ∃ trial : DirichletTrial Q,
      trial.1.toH1Function.toScalarL2 = (WithLp.ofLp X).1 ∧
      trial.2.1.2 = lam • (WithLp.ofLp X).2 ∧
      e = currentEnergy hg j nu trial.1.toH1Function trial.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro e ⟨trial, hv', _, _⟩
    exact hv ⟨trial.1, hv'⟩
  simp only [loadsForm, hempty, sInf_empty, add_top]

/-- The two clauses of the form definition on a triadic cube. -/
theorem loadsFormStmt_cond : loadsFormStmt := by
  intro d gamma hg j M nu lam _
  dsimp only
  intro X
  exact ⟨twoform_loadsForm_at_potential hg j nu lam X, twoform_loadsForm_off_domain hg j nu lam X⟩

end SpontaneousStochasticity.Twoform
