module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Weighted.Basic.Homogeneity
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.HomogenizationP3
import AnomalousScaling.Frozen.eq_solution_iff
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-!
# The solutions with affine data as functions in `H¹`

Section 11, Step 6h (`12-order.tex:394–398`). `affineSolution` is the function `ℓ_e + ψ` in `H¹(x + □_s)` for
`ψ ∈ H¹₀`. `exists_affineSolution` gives `ψ` such that this function solves the equation of the field `a_m`; its
values and gradient are those of the solution map, and for `m = s` its averages on the cells are given by the cell
matrices.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

/-- The function `ℓ_e + ψ` on `x + □_s`. -/
@[expose] noncomputable def affineSolution {x : Vec d} {s : ℤ} (e : Vec d) (ψ : H10Function (cube x s)) :
    H1Function (cube x s) :=
  haveI : IsFiniteMeasure (volumeMeasureOn (cube x s)) :=
    (compare_cube_domain x s).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  H1Function.affineOnIsSobolevRegularDomain (compare_cube_domain x s).1.isSobolevRegularDomain e +
    ψ.toH1Function

theorem affineSolution_toFun {x : Vec d} {s : ℤ} (e : Vec d) (ψ : H10Function (cube x s)) :
    (affineSolution e ψ).toFun = fun p ↦ vecDot e p + ψ.toH1Function.toFun p := by
  have : IsFiniteMeasure (volumeMeasureOn (cube x s)) :=
    (compare_cube_domain x s).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  funext p
  have h := H1Function.affineOnIsSobolevRegularDomain_apply
    (compare_cube_domain x s).1.isSobolevRegularDomain e p
  exact congrArg (· + ψ.toH1Function.toFun p) h

/-- Two such functions with the same slope differ by a function in `H¹₀`. -/
theorem exists_affineSolution_sub {x : Vec d} {s : ℤ} (e : Vec d) (ψ ψ' : H10Function (cube x s)) :
    ∃ w : H10Function (cube x s), w.toH1Function = affineSolution e ψ - affineSolution e ψ' := by
  refine ⟨ψ - ψ', ?_⟩
  have : IsFiniteMeasure (volumeMeasureOn (cube x s)) :=
    (compare_cube_domain x s).1.isBoundedDomain.isFiniteMeasure_restrict_volume
  exact (add_sub_add_left_eq_sub ψ.toH1Function ψ'.toH1Function
    (H1Function.affineOnIsSobolevRegularDomain (compare_cube_domain x s).1.isSobolevRegularDomain e)).symm

/-- **The solution with affine data.** -/
theorem exists_affineSolution [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    (s : ℤ) (e : Vec d) :
    ∃ ψ : H10Function (cube x s),
      IsDivFormWeakSolutionOn (coeffField ν m ω) (cube x s) (affineSolution e ψ) 0 ∧
      (affineSolution e ψ).toFun =ᵐ[volume.restrict (cube x s)]
        solutionFun (cube x s) (cube_isDomain x s) (coeffField ν m ω)
          (coeffField_isUniformlyElliptic hν m ω (cube_isDomain x s).2.1) e 0 ∧
      (m = s → ∀ Q : Set (Vec d), Q ⊆ cube x s → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix hν s x Q ω) e = volumeAverageVec Q (affineSolution e ψ).grad) := by
  have hU := (compare_cube_domain x s).1
  have ha := coeffField_isUniformlyElliptic hν m ω (cube_isDomain x s).2.1
  obtain ⟨u, ⟨ψ, hψ⟩, hf, hg, hu⟩ :=
    exists_h1_of_isWeakSolution hU ((eq_solution_iff _ (cube_isDomain x s) _ ha e 0 _).1 rfl)
  have h1 : (affineSolution e ψ).toFun = u.toFun := (affineSolution_toFun e ψ).trans hψ.symm
  have h2 : (affineSolution e ψ).grad =ᵐ[volume.restrict (cube x s)] u.grad := by
    have h (i : Fin d) := gradCoord_ae_eq_of_toFun_eq hU.isOpen _ _ h1 i
    filter_upwards [ae_all_iff.2 h] with p hp
    exact funext hp
  refine ⟨ψ, fun φ ↦ ?_, h1 ▸ hf, ?_⟩
  · refine (integral_congr_ae ?_).trans ((hu φ).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [h2] with p hp
      rw [hp]
    · filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x s))] with p hp
      rw [hp, Pi.zero_apply]
  · rintro rfl Q hQU hQ
    rw [(eq_cubeMatrix_iff hν m x Q hQ hQU ω _).1 rfl e, AnomalousScaling.cubeAverage]
    ext i
    unfold volumeAverageVec volumeAverage
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQU (h2.trans hg)] with p hp
    exact (congrFun hp i).symm

end QuenchedIntermittency.OrderLowerFinal
