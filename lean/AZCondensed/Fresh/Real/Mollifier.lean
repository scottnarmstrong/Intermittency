module

public import AZCondensed.Frozen.Defs.firstCoordVec
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating a radially symmetric mollifier

The primitive is constructed via its radial tail integral. Expressing it
through the squared radius proves differentiability also at the origin.
-/

public section

open MeasureTheory Set InnerProductSpace
open scoped Gradient Laplacian InnerProductSpace Topology ContDiff

namespace AZCondensed.Fresh.RealMoment

noncomputable section

variable {d : ℕ}

/-- The auxiliary radial kernel defined in the paper. -/
@[expose] def radialMollifierPrimitive (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi ‖x‖, t * φ (t • WithLp.toLp 2 (firstCoordVec d))

/-- The normalized dilation of a scalar kernel. -/
@[expose] def mollifierDilate (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r ^ (-(d : ℤ)) * f (r⁻¹ • x)

private theorem norm_firstCoord_toLp (hd : 0 < d) :
    ‖(WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  let i : Fin d := ⟨0, hd⟩
  have he : (WithLp.toLp 2 (firstCoordVec d) : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.basisFun (Fin d) ℝ i := by
    rw [EuclideanSpace.basisFun_apply]
    ext j
    simp only [PiLp.single_apply, firstCoordVec, Fin.ext_iff, i]
  rw [he]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i

private theorem hasFDerivAt_radialMollifierPrimitive (hd : 0 < d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous φ)
    (hs : tsupport φ ⊆ Metric.ball 0 (1 / 8))
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → φ x = φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialMollifierPrimitive φ) (-φ x • innerSL ℝ x) x := by
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (firstCoordVec d)
  have he : ‖e‖ = 1 := norm_firstCoord_toLp hd
  let f (t : ℝ) := t * φ (t • e)
  have hf : Continuous f := by fun_prop
  have hfi : Integrable f := by
    apply hf.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (1 / 8))
    intro t ht
    have hφt : φ (t • e) ≠ 0 := by
      intro hz
      exact ht (by simp [f, hz])
    have hm := hs (subset_tsupport φ hφt)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he, mul_one] at hm
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hm.le)
  let g (s : ℝ) := φ (Real.sqrt (2 * s) • e)
  have hg : Continuous g := by fun_prop
  let G (s : ℝ) := ∫ z in (0 : ℝ)..s, g z
  have hG (s : ℝ) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hsub (u : ℝ) (hu : 0 ≤ u) : G (u ^ 2 / 2) = ∫ t in (0 : ℝ)..u, f t := by
    have h (t : ℝ) (ht : t ∈ uIcc 0 u) :
        HasDerivAt (fun v => G (v ^ 2 / 2)) (f t) t := by
      have ht0 : 0 ≤ t := (by simpa [uIcc_of_le hu] using ht : t ∈ Icc 0 u).1
      refine ((hG (t ^ 2 / 2)).comp t ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      dsimp [g, f]
      rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq ht0]
      ring
    simpa [G] using (intervalIntegral.integral_eq_sub_of_hasDerivAt h (hf.intervalIntegrable 0 u)).symm
  have heq : radialMollifierPrimitive φ = fun y =>
      (∫ t in Ioi (0 : ℝ), f t) - G (‖y‖ ^ 2 / 2) := by
    funext y
    rw [hsub _ (norm_nonneg _), ← intervalIntegral.integral_Ioi_sub_Ioi hfi.integrableOn (norm_nonneg y)]
    unfold radialMollifierPrimitive
    change (∫ t in Ioi ‖y‖, f t) = _
    ring
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / 2)
      (innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ) using 1
    · funext y
      change ‖y‖ ^ 2 / 2 = (1 / 2 : ℝ) * ‖y‖ ^ 2
      ring
    · ext v
      simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
      ring
  have hcomp := (hG (‖x‖ ^ 2 / 2)).comp_hasFDerivAt x hsq
  rw [heq]
  refine (hcomp.const_sub _).congr_fderiv ?_
  have hval : g (‖x‖ ^ 2 / 2) = φ x := by
    dsimp [g]
    rw [show 2 * (‖x‖ ^ 2 / 2) = ‖x‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
    apply hrad
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hval, neg_smul]

private theorem hasFDerivAt_mollifierDilate {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f f' (r⁻¹ • x)) :
    HasFDerivAt (mollifierDilate f r) ((r ^ (-(d : ℤ)) * r⁻¹) • f') x := by
  have h := (hf.comp x ((hasFDerivAt_id x).const_smul r⁻¹)).const_mul (r ^ (-(d : ℤ)))
  refine h.congr_fderiv ?_
  ext v
  simp [mul_assoc]

private theorem laplacian_of_radial_fderiv {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (hf : ∀ x, fderiv ℝ f x = -g x • innerSL ℝ x)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = -((d : ℝ) * g x + fderiv ℝ g x x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  have hd := (hg x).hasFDerivAt.neg.smul (T.hasFDerivAt (x := x))
  have he : fderiv ℝ (fderiv ℝ f) x =
      (-g x) • T + (-fderiv ℝ g x).smulRight (T x) := by
    rw [show fderiv ℝ f = fun y => -g y • T y from funext hf]
    exact hd.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he,
    add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    T]
  change (∑ i, (-g x * ⟪b i, b i⟫_ℝ + -(fderiv ℝ g x) (b i) * ⟪x, b i⟫_ℝ)) = _
  have hb (i : Fin d) : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
  simp only [hb, mul_one, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i, fderiv ℝ g x (b i) * ⟪x, b i⟫_ℝ = fderiv ℝ g x x := by
    calc
      _ = ∑ i, fderiv ℝ g x (⟪b i, x⟫_ℝ • b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, real_inner_comm x (b i), mul_comm]
      _ = _ := by rw [← map_sum, b.sum_repr']
  linarith

/-- Equation (4.13). The auxiliary kernel has gradient `-φ(x) x`; differentiating the normalized
dilation with respect to the radius gives the radius times its Laplacian. The divergence in the
intermediate equality is the trace of the spatial Fréchet derivative. -/
theorem radial_mollifier_differentiation (hd : 0 < d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Metric.ball 0 (1 / 8))
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → φ x = φ y)
    (_hnormalized : ∫ x, φ x = 1) :
    (∀ x, HasGradientAt (radialMollifierPrimitive φ) (-φ x • x) x) ∧
    ∀ (r : ℝ), 0 < r → ∀ x,
      HasDerivAt (fun s => mollifierDilate φ s x)
        (r * Δ (mollifierDilate (radialMollifierPrimitive φ) r) x) r ∧
      r * Δ (mollifierDilate (radialMollifierPrimitive φ) r) x =
        -(d : ℝ) / r * mollifierDilate φ r x -
          1 / r * ⟪x, ∇ (mollifierDilate φ r) x⟫_ℝ ∧
      r * Δ (mollifierDilate (radialMollifierPrimitive φ) r) x =
        -(1 / r) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => mollifierDilate φ r y • y) x).toLinearMap := by
  have hψ := hasFDerivAt_radialMollifierPrimitive hd hφ.continuous hs hrad
  constructor
  · intro x
    change HasFDerivAt _ (toDual ℝ _ (-φ x • x)) x
    have he : toDual ℝ (EuclideanSpace ℝ (Fin d)) (-φ x • x) = -φ x • innerSL ℝ x := by
      ext v
      simp [toDual_apply_apply]
    rw [he]
    exact hψ x
  intro r hr x
  let F := mollifierDilate φ r
  let P := mollifierDilate (radialMollifierPrimitive φ) r
  let k := (r⁻¹) ^ 2
  have hD (y : EuclideanSpace ℝ (Fin d)) :=
    hasFDerivAt_mollifierDilate (r := r) (x := y) ((hφ.differentiable (by simp)) (r⁻¹ • y)).hasFDerivAt
  have hdF : Differentiable ℝ F := fun y => (hD y).differentiableAt
  have hP (y : EuclideanSpace ℝ (Fin d)) : fderiv ℝ P y = -(k * F y) • innerSL ℝ y := by
    rw [(hasFDerivAt_mollifierDilate (r := r) (x := y) (hψ (r⁻¹ • y))).fderiv]
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    dsimp [F, k, mollifierDilate]
    ring
  have hLap : Δ P x = -((d : ℝ) * (k * F x) + k * fderiv ℝ F x x) := by
    rw [laplacian_of_radial_fderiv (hdF.const_mul k) hP]
    rw [((hdF x).hasFDerivAt.const_mul k).fderiv]
    simp
  have hformula : r * Δ P x = -(d : ℝ) / r * F x - 1 / r * ⟪x, ∇ F x⟫_ℝ := by
    rw [hLap, real_inner_comm (∇ F x) x, inner_gradient_left]
    dsimp [k]
    field_simp
    ring
  have htrace : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun y => F y • y) x).toLinearMap = (d : ℝ) * F x + fderiv ℝ F x x := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (F • id) x).toLinearMap = _
    rw [((hdF x).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (F x • LinearMap.id + (fderiv ℝ F x).toLinearMap.smulRight x) = _
    rw [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, finrank_euclideanSpace_fin]
    simp [smul_eq_mul, mul_comm]
  refine ⟨?_, hformula, ?_⟩
  · have hscale : HasDerivAt (fun s : ℝ => s ^ (-(d : ℤ)))
        (-(d : ℝ) * r ^ (-(d : ℤ)) * r⁻¹) r := by
      refine (hasDerivAt_zpow (-(d : ℤ)) r (Or.inl hr.ne')).congr_deriv ?_
      rw [zpow_sub₀ hr.ne', zpow_one, Int.cast_neg, Int.cast_natCast, div_eq_mul_inv]
      ring
    have hline := (hasDerivAt_inv hr.ne').smul_const x
    have hradderiv := ((hφ.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt).comp_hasDerivAt r hline
    change HasDerivAt (fun s => s ^ (-(d : ℤ)) * φ (s⁻¹ • x)) (r * Δ P x) r
    refine (hscale.mul hradderiv).congr_deriv ?_
    rw [hLap, (hD x).fderiv]
    simp only [Function.comp_apply, map_smul, smul_eq_mul, smul_apply]
    dsimp [F, k, mollifierDilate]
    field_simp
    ring
  · change r * Δ P x = -(1 / r) * _
    rw [htrace, hLap]
    dsimp [k]
    field_simp

end
end AZCondensed.Fresh.RealMoment
