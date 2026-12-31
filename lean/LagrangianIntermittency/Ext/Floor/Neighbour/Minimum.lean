module

public import LagrangianIntermittency.Ext.Floor.Neighbour.PositiveDifference
import SpontaneousStochasticity.Resolvent.Energy
public import SpontaneousStochasticity.Localexit.PoissonComparison
import AnomalousScaling.Exports.HomogenizationP3
import AnomalousScaling.Fresh.Cov.Gradient

/-! # The indicator-load minimum principle on a test cube

The test from `sections/06-floor.tex:137–139` has zero forcing integral.
Its energy is therefore zero, and zero-trace Poincaré gives the comparison. -/

public section

open MeasureTheory Homogenization
open SpontaneousStochasticity.Resolvent DivergenceFormProcess.Form

namespace LagrangianIntermittency.Floor.Neighbour

variable {d : ℕ}

/-- An indicator-forced difference with nonpositive values on the load set is
nonpositive throughout the domain when its positive part has zero trace by
the nonnegativity of the comparison function. -/
theorem indicator_le [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty) {k : CoeffField d} {ν : ℝ} (hν : 0 < ν)
    (hk : ∀ᵐ x ∂volume.restrict U, matTranspose (k x) = -k x)
    (u : H1Function U) (w : H10Function U)
    (hu : ∀ᵐ x ∂volume.restrict U, 0 ≤ u x)
    {E : Set (Vec d)} (hE : MeasurableSet E)
    (hle : ∀ᵐ x ∂volume.restrict E, w.toH1Function x ≤ u x) (c : ℝ)
    (hy : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) U
      (E.indicator (fun _ => c)) (w.toH1Function - u)) :
    ∀ᵐ x ∂volume.restrict U, w.toH1Function x ≤ u x := by
  let y := w.toH1Function - u
  obtain ⟨φ, hφ, hload⟩ := floor_positiveDifference_test hU hne u w hu hE hle c
  have hval : φ.toH1Function.toFun = fun x => max (y.toFun x - 0) 0 := by
    simpa only [y, H1Function.sub_toFun, sub_zero] using hφ
  obtain ⟨p, hp, hpg⟩ := exists_h1_max_sub_const hU y 0
  have hgrad := (h1grad_ae_eq_of_toFun_ae_eq hU.isOpen
    (u := φ.toH1Function) (v := p)
    (Filter.Eventually.of_forall (congrFun (hval.trans hp.symm)))).trans hpg
  have he := killedWeak_gradient_energy (nu := ν) hk φ.toH1Function
  have htest := hy.2 φ
  rw [hload] at htest
  have hzero : ν * ‖φ.toH1Function.gradToHilbertVectorL2‖ ^ 2 = 0 := by
    rw [← he, ← htest]
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    by_cases h : x ∈ {x | 0 < y.toFun x}
    · simp only [hx, Set.indicator_of_mem h, y]
    · simp only [hx, Set.indicator_of_notMem h, vecDot_zero_right]
  have hgzero : ‖φ.toH1Function.gradToHilbertVectorL2‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hν.ne')
  have hg : φ.toH1Function.gradToVectorL2 = 0 := by
    have h := congrArg (hilbertVectorL2ToVectorL2 (U := U)) (norm_eq_zero.mp hgzero)
    simpa only [H1Function.gradToHilbertVectorL2, H1Function.gradToVectorL2,
      hilbertVectorL2ToVectorL2_toHilbertVectorL2, map_zero] using h
  have hφzero := H10Function.toScalarL2_eq_zero_of_gradToVectorL2_eq_zero_of_exists_poincare_constant
    (H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU) φ hg
  filter_upwards [φ.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volume.restrict U)]
    with x hrep hzero
  have hmax : max (w.toH1Function x - u x) 0 = 0 := by
    rw [← congrFun hφ x, ← hrep, hφzero]
    exact hzero
  exact sub_nonpos.mp (le_max_left _ _ |>.trans_eq hmax)

end LagrangianIntermittency.Floor.Neighbour
