module

public import QuenchedIntermittency.Flat.Analytic.Step1.Solution
public import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.HomogDet.Transport
import IntermittentField.Inviscid.Bridge.Continuity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import SpontaneousStochasticity.CutoffRegularity.EquationData

/-! # `u_g` is a weak solution in the Sobolev carriers of SS (`07-flat.tex`, Step 1)

The solution `F(D, 0, g; a)` of AZ, an element of the completion `ZeroTraceSobolev D`, has a
representative in `H10Function D` which solves `-∇·a∇u = ∇·g` in the sense of
`IsDivFormWeakSolutionOn` (the carrier of the estimate [SS, (2.4)]). -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

theorem qiflatS1_exists_h10 (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (g : Fin d → qiLittleHolder d) :
    ∃ ψ : H10Function (cube (0 : Vec d) 0),
      ψ.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] qiflatS1_sol a ha g ∧
      IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) ψ.toH1Function (qiflatS1_field g) := by
  have hD := cube_isDomain (0 : Vec d) 0
  have hDom : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    rw [cube_zero_eq]; exact isOpenBoundedConvexDomain_openCubeSet _
  have hw := (eq_solution_iff _ hD a ha 0 (l2OnUnitCube (qiflatS1_field g))
    (solutionZeroTrace _ hD a ha 0 (l2OnUnitCube (qiflatS1_field g)))).1 rfl
  obtain ⟨u, ⟨ψ, hψ⟩, hval, hgrad, hsol⟩ := Weighted.exists_h1_of_isWeakSolution hDom hw
  have hfun : ψ.toFun = u.toFun := by
    rw [hψ]; funext x; simp [vecDot]
  have hg : ψ.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u.grad :=
    Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hDom.isOpen (.of_forall (congrFun hfun))
  refine ⟨ψ, ?_, fun φ ↦ ?_⟩
  · refine (Filter.EventuallyEq.of_eq hfun).trans (hval.trans ?_)
    exact Filter.Eventually.of_forall fun x ↦ by simp [qiflatS1_sol, TwoLevel.solutionFun, vecDot]
  · refine (integral_congr_ae ?_).trans ((hsol φ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hg] with x hx
      rw [hx]
    · filter_upwards [sodir_ae_eq (qiflatS1_memLp g)] with x hx
      rw [hx]

end QuenchedIntermittency.Flat
