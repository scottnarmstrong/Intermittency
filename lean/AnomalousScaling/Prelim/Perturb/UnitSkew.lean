module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity
import AnomalousScaling.Prelim.Perturb.WeakDerivative
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.Mollification
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Unit-cube weak skew fields

The differentiable representative of a skew field with Lipschitz derivative
supplies ABK26's weak-derivative data on the unit cube.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
  (HasWeakPartialDerivOn.congr_deriv_ae)
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem lipschitzOnWith_exists_norm_bound {F : Type*} [NormedAddCommGroup F]
    {U : Set (Vec d)} (hb : Bornology.IsBounded U)
    {f : Vec d → F} {C : ℝ≥0} (hf : LipschitzOnWith C f U) :
    ∃ B : ℝ, ∀ x ∈ U, ‖f x‖ ≤ B := by
  obtain h | ⟨y, hy⟩ := Set.eq_empty_or_nonempty U
  · simp [h]
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall y).1 hb
  refine ⟨(C : ℝ) * B + ‖f y‖, fun x hx ↦ ?_⟩
  have hxy := (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 (hB hx)) C.coe_nonneg)
  rw [dist_eq_norm] at hxy
  calc
    ‖f x‖ = ‖(f x - f y) + f y‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f y‖ + ‖f y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left hxy _

theorem lipschitzOnWith_memLp_top {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    {U : Set (Vec d)} (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    {f : Vec d → F} {C : ℝ≥0} (hf : LipschitzOnWith C f U) :
    MemLp f ∞ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := lipschitzOnWith_exists_norm_bound hb hf
  refine memLp_top_of_bound (hf.continuousOn.aemeasurable hU).aestronglyMeasurable B ?_
  exact (ae_restrict_mem hU).mono fun x hx ↦ hB x hx

/-- A skew field with Lipschitz derivative on the unit cube has ABK26's
weak derivatives, with the Fréchet derivatives furnishing the representatives. -/
theorem exists_unitCubeSkewW2Infinity {K : Vec d → Mat d}
    (hK : IsSkewW2Infty (openCubeSet (originCube d 0)) K) :
    ∃ h : UnitCubeSkewW2Infinity d,
      h.toLInfSkewMatrixFieldOn.1.1 = K ∧ h.firstDeriv = fderiv ℝ K ∧
        h.secondDeriv = fderiv ℝ (fderiv ℝ K) := by
  let Q := originCube d 0
  let U := openCubeSet Q
  have hU : IsOpen U := isOpen_openCubeSet Q
  have hb : Bornology.IsBounded U := isBounded_openCubeSet Q
  obtain ⟨hsk, hdiff, L, hLip⟩ := hK
  obtain ⟨B, hB⟩ := lipschitzOnWith_exists_norm_bound hb hLip
  let C := Real.toNNReal B
  have hKLip : LipschitzOnWith C K U := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff (fun x hx ↦ ?_)
      (isOpenBoundedConvexDomain_openCubeSet Q).convex
    exact_mod_cast (hB x hx).trans (le_max_left B 0)
  let entry (i j : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i)
  let derivEntry (k i j : Fin d) : (Vec d →L[ℝ] Mat d) →L[ℝ] ℝ :=
    (entry i j).comp (ContinuousLinearMap.apply ℝ (Mat d) (basisVec k))
  have hlip₀ (i j : Fin d) : ∃ B, LipschitzOnWith B (fun x ↦ K x i j) U :=
    ⟨_, (entry i j).lipschitzWith.comp_lipschitzOnWith hKLip⟩
  have hlip₁ (k i j : Fin d) :
      ∃ B, LipschitzOnWith B (fun x ↦ fderiv ℝ K x (basisVec k) i j) U :=
    ⟨_, (derivEntry k i j).lipschitzWith.comp_lipschitzOnWith hLip⟩
  choose B₀ hentry using hlip₀
  choose B₁ hderivEntry using hlip₁
  have hae₁ (k i j : Fin d) :
      (fun x ↦ fderiv ℝ (fun y ↦ K y i j) x (basisVec k)) =ᵐ[volume.restrict U]
        fun x ↦ fderiv ℝ K x (basisVec k) i j := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact DFunLike.congr_fun
      (((entry i j).hasFDerivAt.comp x (hdiff x hx).hasFDerivAt).fderiv) (basisVec k)
  have hdiff₂ : ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ (fderiv ℝ K) x := by
    let : FiniteDimensional ℝ (Mat d) := by
      change FiniteDimensional ℝ (Fin d → Fin d → ℝ)
      infer_instance
    have hfd : FiniteDimensional ℝ (Vec d →L[ℝ] Mat d) :=
      ContinuousLinearMap.finiteDimensional
    filter_upwards [@LipschitzOnWith.ae_differentiableWithinAt (Vec d) _ _ _ _
      (Vec d →L[ℝ] Mat d) _ _ L U volume _ hfd _ (fderiv ℝ K) hLip hU.measurableSet,
      ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx.differentiableAt (hU.mem_nhds hxU)
  have hae₂ (l k i j : Fin d) :
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ K y (basisVec k) i j) x (basisVec l)) =ᵐ[volume.restrict U]
        fun x ↦ fderiv ℝ (fderiv ℝ K) x (basisVec l) (basisVec k) i j := by
    filter_upwards [hdiff₂] with x hx
    exact DFunLike.congr_fun
      (((derivEntry k i j).hasFDerivAt.comp x hx.hasFDerivAt).fderiv) (basisVec l)
  have hsym : ∀ᵐ x ∂volume.restrict U, symmPart (K x) = 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hh := hsk x hx
    ext i j
    have hij := congrFun (congrFun hh i) j
    simp [symmPart, matTranspose] at hij ⊢
    linarith
  refine ⟨{
    toLInfSkewMatrixFieldOn := ⟨⟨K, fun i j ↦
      lipschitzOnWith_memLp_top hU.measurableSet hb (hentry i j)⟩, hsym⟩
    firstDeriv := fderiv ℝ K
    secondDeriv := fderiv ℝ (fderiv ℝ K)
    firstDeriv_memLp := fun k i j ↦ lipschitzOnWith_memLp_top hU.measurableSet hb (hderivEntry k i j)
    secondDeriv_memLp := fun l k i j ↦ (memLp_congr_ae (hae₂ l k i j)).1
      (weakPartialDeriv_memLp_of_lipschitzOnWith hU (hderivEntry k i j) l).2
    hasWeakPartialDeriv_value := fun k i j ↦
      HasWeakPartialDerivOn.congr_deriv_ae
        (weakPartialDeriv_memLp_of_lipschitzOnWith hU (hentry i j) k).1 (hae₁ k i j)
    hasWeakPartialDeriv_firstDeriv := fun l k i j ↦
      HasWeakPartialDerivOn.congr_deriv_ae
        (weakPartialDeriv_memLp_of_lipschitzOnWith hU (hderivEntry k i j) l).1 (hae₂ l k i j)
  }, rfl, rfl, rfl⟩

end AnomalousScaling
