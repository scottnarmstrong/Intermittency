module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction

/-!
# Affine-trace potentials and the weak maximum principle

The potential of sections/05-contraction.tex:399 is the existing affine
Dirichlet value as an L² class.
-/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Interfaces.Dirmean

variable {d : ℕ} [NeZero d] {Q : Set (Vec d)} {A : CoeffField d} {ν L : ℝ}

omit [NeZero d] in
private theorem scalar_weak_zero {u : H1Function Q}
    (hu : IsDivFormWeakSolutionOn A Q u 0) :
    IsScalarForcedWeakSolution A Q (fun _ => (0 : ℝ)) u := by
  refine ⟨MemLp.zero, fun φ => ?_⟩
  simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, zero_mul] using hu φ

private theorem dirichlet_ae_le_of_trace_le (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (ha : IsEllipticFieldOn ν L Q A) {u h : H1Function Q} {M : ℝ}
    (hu : IsScalarForcedWeakSolution A Q (fun _ => (0 : ℝ)) u)
    (ht : MemH10 Q (fun x => u.toFun x - h.toFun x))
    (hM : ∀ᵐ x ∂volumeMeasureOn Q, h.toFun x ≤ M) :
    ∀ᵐ x ∂volumeMeasureOn Q, u.toFun x ≤ M := by
  obtain ⟨v, hv, -⟩ := exists_h1_max_sub_const hQ h M
  let q := h - v
  have hq (x : Vec d) : q.toFun x = h.toFun x - max (h.toFun x - M) 0 := by
    change (h - v).toFun x = _
    simp only [H1Function.sub_toFun, hv]
  have hb (x : Vec d) : q.toFun x ≤ M := by
    rw [hq]
    linarith only [le_max_left (h.toFun x - M) 0]
  obtain ⟨W, hW⟩ := ht
  have hWq : (u - q).toFun =ᵐ[volumeMeasureOn Q] W.toH1Function.toFun := by
    filter_upwards [hM] with x hx
    rw [H1Function.sub_toFun, hW]
    change u.toFun x - q.toFun x = u.toFun x - h.toFun x
    rw [hq, max_eq_right (sub_nonpos.mpr hx), sub_zero]
  have htq : MemH10 Q (fun x => u.toFun x - q.toFun x) := by
    simpa only [H1Function.sub_toFun] using memH10_of_ae_eq_h10 hQ (u - q) W hWq
  exact ae_le_of_isScalarForcedWeakSolution_zero hQ hν ha hu htq hb

/-- Zero-shift weak maximum principle with bounded matching boundary data
(sections/05-contraction.tex:426,502). -/
theorem dirichlet_abs_le_of_matched_trace (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (ha : IsEllipticFieldOn ν L Q A) {u h : H1Function Q}
    (hu : IsDivFormWeakSolutionOn A Q u 0) (ht : HasZeroTraceDifferenceOn Q u h)
    {M : ℝ} (hM : ∀ᵐ x ∂volumeMeasureOn Q, |h.toFun x| ≤ M) :
    ∀ᵐ x ∂volumeMeasureOn Q, |u.toFun x| ≤ M := by
  obtain ⟨W, hW, -⟩ := ht
  have ht' : MemH10 Q (fun x => u.toFun x - h.toFun x) := by
    refine ⟨W, funext fun x => ?_⟩
    rw [hW x, add_sub_cancel_left]
  have hplus := dirichlet_ae_le_of_trace_le hQ hν ha (scalar_weak_zero hu) ht'
    (hM.mono fun x hx => (le_abs_self (h.toFun x)).trans hx)
  have htneg : MemH10 Q (fun x => (-u).toFun x - (-h).toFun x) := by
    have heq : (fun x => (-u).toFun x - (-h).toFun x) =
        fun x => -(u.toFun x - h.toFun x) := by
      funext x
      simp only [H1Function.neg_toFun]
      ring
    rw [heq]
    exact memH10_neg ht'
  have huNeg : IsScalarForcedWeakSolution A Q (fun _ => (0 : ℝ)) (-u) := by
    simpa only [neg_zero] using (scalar_weak_zero hu).neg
  have hminus := dirichlet_ae_le_of_trace_le hQ hν ha huNeg htneg
    (hM.mono fun x hx => by
      rw [H1Function.neg_toFun]
      exact (neg_le_abs (h.toFun x)).trans hx)
  filter_upwards [hplus, hminus] with x hx hx'
  rw [H1Function.neg_toFun] at hx'
  exact abs_le.mpr ⟨neg_le.mp hx', hx⟩

private theorem dirichlet_cell_value_eq (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (ha : IsEllipticFieldOn ν L Q A)
    {e : Vec d} {u w : H1Function Q} (hu : isDirichletCellPotential Q A e u)
    (hw : isDirichletCellPotential Q A e w) :
    u.toScalarL2 = w.toScalarL2 := by
  obtain ⟨⟨h, hf, _, U, hU, _⟩, hweakU⟩ := hu
  obtain ⟨⟨g, hg, _, W, hW, _⟩, hweakW⟩ := hw
  have ht : MemH10 Q (fun x => (u - w).toFun x - (0 : H1Function Q).toFun x) := by
    refine ⟨U - W, funext fun x => ?_⟩
    change (U.toH1Function - W.toH1Function).toFun x = _
    simp only [H1Function.sub_toFun, H1Function.zero_toFun, Pi.zero_apply, sub_zero]
    rw [hU x, hW x, hf x, hg x, add_sub_add_left_eq_sub]
  have hweak : IsScalarForcedWeakSolution A Q (fun _ => (0 : ℝ)) (u - w) := by
    simpa only [sub_self] using (scalar_weak_zero hweakU).sub ha (scalar_weak_zero hweakW)
  have h := ae_abs_le_of_isScalarForcedWeakSolution_zero hQ hν ha hweak ht
    (M := 0) (by simp only [H1Function.zero_toFun, Pi.zero_apply, abs_zero, le_refl,
      implies_true])
  apply Lp.ext
  filter_upwards [h, u.coeFn_toScalarL2, w.coeFn_toScalarL2] with x hx hu' hw'
  have hxzero := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  rw [H1Function.sub_toFun] at hxzero
  rw [hu', hw']
  exact sub_eq_zero.mp hxzero

/-- The canonical affine Dirichlet value has the unique potential class
required in sections/05-contraction.tex:399. -/
theorem dirichletCellPotentialExistsUnique : dirichletCellPotentialExistsUniqueStmt := by
  intro d hd n ν L hν Q A ha e _
  obtain ⟨h, u, hh, hgrad, ht, hu, hclass⟩ := Affine.affine_dirichlet_value_has_lift hν ha e
  have hpot : isDirichletCellPotential Q A e u := ⟨⟨h, hh, hgrad, ht⟩, hu⟩
  have hQ : IsOpenBoundedConvexDomain Q := by
    dsimp only [Q]
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
    exact isOpenBoundedConvexDomain_openCubeSet _
  refine ⟨Affine.affineDirichletValue hν ha e, ⟨u, hclass, hpot⟩, ?_⟩
  rintro _ ⟨w, rfl, hw⟩
  exact (dirichlet_cell_value_eq hQ hν ha hw hpot).trans hclass

end SpontaneousStochasticity.Dirmean
