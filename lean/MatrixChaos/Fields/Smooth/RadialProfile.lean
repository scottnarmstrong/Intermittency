module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Lp.Matrix

/-! # A compact radial profile and its skew derivatives

The potential agrees with the squared Euclidean norm near the origin. Its gradient
is equivariant under orthogonal transformations, and its Hessian is symmetric.
-/

public section

open Set Metric Filter Matrix
open scoped ContDiff InnerProductSpace Topology

namespace MatrixChaos.Fields.Smooth

abbrev FieldSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev SkewCoordinates (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

private noncomputable def radialPotential (x : FieldSpace d) : ℝ :=
  ‖x‖ ^ 2 * Real.smoothTransition (2 - ‖x‖ ^ 2)

private theorem contDiff_radialPotential : ContDiff ℝ ∞ (radialPotential (d := d)) :=
  (contDiff_norm_sq ℝ).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ)))

private theorem radialPotential_support :
    tsupport (radialPotential (d := d)) ⊆ closedBall 0 2 := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! h
  have hn : 2 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (‖x‖ - 2)]
  exact hx (by simp only [radialPotential, Real.smoothTransition.zero_of_nonpos hn, mul_zero])

private theorem radialPotential_near_zero :
    radialPotential (d := d) =ᶠ[𝓝 0] fun x => ‖x‖ ^ 2 := by
  filter_upwards [ball_mem_nhds (0 : FieldSpace d) zero_lt_one] with x hx
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h : 1 ≤ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  simp only [radialPotential, Real.smoothTransition.one_of_one_le h, mul_one]

/-- Gradient of the radial potential. -/
noncomputable def radialGradient (x : FieldSpace d) : FieldSpace d :=
  gradient radialPotential x

theorem contDiff_radialGradient : ContDiff ℝ ∞ (radialGradient (d := d)) := by
  let L := (InnerProductSpace.toDual ℝ (FieldSpace d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ (fderiv ℝ (radialPotential (d := d))) :=
    contDiff_radialPotential.fderiv_right (by simp)
  unfold radialGradient gradient
  exact L.contDiff.comp hf

theorem radialGradient_support :
    tsupport (radialGradient (d := d)) ⊆ closedBall 0 2 := by
  refine (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ (FieldSpace d)).symm)
    (map_zero _) _).trans ((tsupport_fderiv_subset ℝ).trans radialPotential_support)

theorem radialGradient_rotate (U : FieldSpace d ≃ₗᵢ[ℝ] FieldSpace d) (x : FieldSpace d) :
    radialGradient (U x) = U (radialGradient x) := by
  have h : radialPotential ∘ U = radialPotential := by
    funext y
    simp only [Function.comp_apply, radialPotential, U.norm_map]
  have hder := (contDiff_radialPotential.differentiable (by simp) (U x)).hasFDerivAt.comp x
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hd : (fderiv ℝ radialPotential (U x)).comp U.toContinuousLinearEquiv.toContinuousLinearMap =
      fderiv ℝ radialPotential x := by rw [← hder.fderiv]; exact congrArg (fun f => fderiv ℝ f x) h
  apply U.symm.injective
  rw [U.symm_apply_apply]
  apply ext_inner_left ℝ
  intro v
  calc
    _ = ⟪U v, radialGradient (U x)⟫_ℝ := by rw [← U.inner_map_map, U.apply_symm_apply]
    _ = _ := by
      rw [real_inner_comm (radialGradient (U x)) (U v), real_inner_comm (radialGradient x) v]
      simp only [radialGradient, inner_gradient_left]
      exact congrArg (fun L : FieldSpace d →L[ℝ] ℝ => L v) hd

theorem fderiv_radialGradient_rotate (U : FieldSpace d ≃ₗᵢ[ℝ] FieldSpace d) (x v : FieldSpace d) :
    fderiv ℝ radialGradient (U x) (U v) = U (fderiv ℝ radialGradient x v) := by
  have h : radialGradient ∘ U = U ∘ radialGradient :=
    funext fun y => radialGradient_rotate U y
  have hd := (contDiff_radialGradient (d := d)).differentiable (by simp)
  have hl := (hd (U x)).hasFDerivAt.comp x
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hr := U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (hd x).hasFDerivAt
  exact congrArg (fun L : FieldSpace d →L[ℝ] FieldSpace d => L v)
    (hl.fderiv.symm.trans ((congrArg (fun f => fderiv ℝ f x) h).trans hr.fderiv))

theorem fderiv_radialGradient_zero (v : FieldSpace d) :
    fderiv ℝ radialGradient 0 v = (2 : ℝ) • v := by
  have he : radialGradient (d := d) =ᶠ[𝓝 0] fun x => (2 : ℝ) • x := by
    filter_upwards [radialPotential_near_zero.fderiv (𝕜 := ℝ)] with x hx
    apply (InnerProductSpace.toDual ℝ (FieldSpace d)).injective
    rw [radialGradient, toDual_gradient, hx, fderiv_norm_sq_apply, map_smul]
    ext y
    simp [two_smul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rw [he.fderiv_eq]
  have hh : HasFDerivAt (fun x : FieldSpace d => (2 : ℝ) • x)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (FieldSpace d)) 0 := by
    simpa only [Pi.smul_def, id_eq] using
      (hasFDerivAt_id (𝕜 := ℝ) (0 : FieldSpace d)).const_smul (2 : ℝ)
  rw [hh.fderiv, _root_.smul_apply, ContinuousLinearMap.id_apply]

theorem radialGradient_hessian_symm (x a b : FieldSpace d) :
    ⟪fderiv ℝ radialGradient x a, b⟫_ℝ = ⟪fderiv ℝ radialGradient x b, a⟫_ℝ := by
  let L := (InnerProductSpace.toDual ℝ (FieldSpace d)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x ((contDiff_radialGradient (d := d)).differentiable
    (by simp) x).hasFDerivAt
  have he : L ∘ radialGradient = fderiv ℝ radialPotential := toDual_comp_gradient
  have hd (v w : FieldSpace d) :
      ⟪fderiv ℝ radialGradient x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ radialPotential) x v w :=
    (congrArg (fun D : FieldSpace d →L[ℝ] (FieldSpace d →L[ℝ] ℝ) => D v w)
      ((congrArg (fun f => fderiv ℝ f x) he).symm.trans h.fderiv)).symm
  rw [hd, hd]
  exact ((contDiff_radialPotential (d := d)).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a b

/-- Antisymmetrization of the elementary tensor with first vector (u). -/
noncomputable def skewTensor (u : FieldSpace d) : FieldSpace d →L[ℝ] SkewCoordinates d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (.pi fun (p : Fin d × Fin d) =>
      u p.1 • PiLp.proj 2 (fun _ : Fin d => ℝ) p.2 -
        u p.2 • PiLp.proj 2 (fun _ : Fin d => ℝ) p.1)

theorem skewTensor_apply (u v : FieldSpace d) (i j : Fin d) :
    skewTensor u v (i, j) = u i * v j - u j * v i := by
  unfold skewTensor
  rfl

theorem skewTensor_inner (a b c e : FieldSpace d) :
    ⟪skewTensor a b, skewTensor c e⟫_ℝ =
      2 * (⟪a, c⟫_ℝ * ⟪b, e⟫_ℝ - ⟪a, e⟫_ℝ * ⟪b, c⟫_ℝ) := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, skewTensor_apply]
  have h (i j : Fin d) :
      (a i * b j - a j * b i) * (c i * e j - c j * e i) =
        (a i * c i) * (b j * e j) - (a i * e i) * (b j * c j) -
          (b i * c i) * (a j * e j) + (b i * e i) * (a j * c j) := by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The linear isometry represented by a real orthogonal matrix. -/
noncomputable def orthogonalFieldIso (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) : FieldSpace d ≃ₗᵢ[ℝ] FieldSpace d := by
  let L : FieldSpace d →ₗᵢ[ℝ] FieldSpace d :=
    { toLinearMap := R.toEuclideanLin
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
        rw [← Matrix.dotProduct_transpose_mulVec R x.ofLp (R *ᵥ x.ofLp), Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR, Matrix.one_mulVec] }
  refine LinearIsometryEquiv.ofLinearIsometry L Rᵀ.toEuclideanLin ?_ ?_
  · change (R.toEuclideanLin).comp (Rᵀ.toEuclideanLin) = _
    rw [← Matrix.toLpLin_mul_same, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hR, Matrix.toLpLin_one]
  · change (Rᵀ.toEuclideanLin).comp (R.toEuclideanLin) = _
    rw [← Matrix.toLpLin_mul_same, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR, Matrix.toLpLin_one]


theorem orthogonalFieldIso_symm_apply (R : Matrix (Fin d) (Fin d) ℝ) (hR) (x : FieldSpace d) :
    (orthogonalFieldIso R hR).symm x = Rᵀ.toEuclideanLin x := by
  unfold orthogonalFieldIso
  rfl

end MatrixChaos.Fields.Smooth
