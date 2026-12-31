module

public import Homogenization.Sobolev.Foundations.H1Graph.Graph
public import SpontaneousStochasticity.Interfaces.Scalar
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Whole-space spatial weak gradients and their closed graph -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MeasureTheory
open scoped ENNReal

private noncomputable def scalarLpCongrMeasure {d : ℕ} {μ ν : Measure (Vec d)}
    (h : μ = ν) : Lp (EuclideanSpace ℝ (Fin d)) 2 μ ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 ν :=
  h ▸ LinearIsometryEquiv.refl ℝ _

private theorem scalarLpCongrMeasure_apply {d : ℕ} {μ ν : Measure (Vec d)}
    (h : μ = ν) (D : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (x : Vec d) :
    scalarLpCongrMeasure h D x = D x := by
  subst ν
  rfl

/-- Regard a whole-space gradient as an `L²` class for volume restricted to `univ`. -/
noncomputable def scalarGradientRestrict {d : ℕ} :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) ≃ₗᵢ[ℝ]
      HilbertVectorL2 (Set.univ : Set (Vec d)) :=
  scalarLpCongrMeasure Measure.restrict_univ.symm

/-- The change of measure along `volume.restrict univ = volume` preserves representatives. -/
theorem scalarGradientRestrict_apply {d : ℕ}
    (D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (x : Vec d) :
    scalarGradientRestrict D x = D x :=
  scalarLpCongrMeasure_apply Measure.restrict_univ.symm D x

/-- The spatial weak-gradient graph with the gradient measured over all of space. -/
theorem scalar_mem_spatial_graph_iff {d : ℕ}
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (u, scalarGradientRestrict D) ∈ h1GraphClosedSubmodule (U := (Set.univ : Set (Vec d))) ↔
      HasWeakGradientOn Set.univ (⇑u) (fun x => WithLp.ofLp (D x)) := by
  rw [mem_h1GraphClosedSubmodule_iff]
  simp only [h1WeakConstraintCLM_apply_eq_integral, scalarGradientRestrict_apply]
  constructor
  · intro h i phi hphi hcomp hsub
    let psi : H1WeakTestFunction (Set.univ : Set (Vec d)) := ⟨phi, hphi, hcomp, hsub⟩
    exact eq_neg_of_add_eq_zero_left (h i psi)
  · intro h i phi
    change (∫ x in Set.univ, u x * fderiv ℝ phi.toFun x (basisVec i)) + _ = 0
    rw [h i phi phi.smooth phi.compactSupport phi.support_subset, neg_add_cancel]

/-- An `L²` spatial weak gradient is unique as an `L²` class. -/
theorem scalar_weak_gradient_unique {d : ℕ}
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {D E : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hD : HasWeakGradientOn Set.univ (⇑u) (fun x => WithLp.ofLp (D x)))
    (hE : HasWeakGradientOn Set.univ (⇑u) (fun x => WithLp.ofLp (E x))) : D = E := by
  have hloc (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (i : Fin d) :
      LocallyIntegrableOn (fun x => (WithLp.ofLp (F x) : Vec d) i) Set.univ volume := by
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp F).locallyIntegrable (by norm_num) |>.locallyIntegrableOn Set.univ
  have he (i : Fin d) :
      (fun x => (WithLp.ofLp (D x) : Vec d) i) =ᵐ[volume]
        (fun x => (WithLp.ofLp (E x) : Vec d) i) := by
    simpa only [Measure.restrict_univ] using
      HasWeakPartialDerivOn.ae_eq isOpen_univ (hloc D i) (hloc E i) (hD i) (hE i)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact WithLp.ofLp_injective 2 (funext hx)

end SpontaneousStochasticity.Scalar
