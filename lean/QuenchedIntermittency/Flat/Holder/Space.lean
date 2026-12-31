module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import QuenchedIntermittency.Frozen.Defs.Flat_instCoeFunQiHolderSpaceForallReal
public import QuenchedIntermittency.Frozen.Defs.Flat_instCompleteSpaceQiHolderSpace
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_seminorm

/-! # The Hölder space `C^{0,α}(K)` (`07-flat.tex`, before Proposition 9.2)

`qiHolderSpace K α` is the space of real functions `u` on a metric space `K` with finite norm
`‖u‖ = ‖u‖_∞ + [u]_{C^{0,α}}`. It is realised as the closed subspace of the `ℓ¹` product
`C_b(K) × C_b(pairs)` of the pairs `(u, q)` with `q (x, y) = (u x - u y) / dist x y ^ α` for
`x ≠ y`, so that it is a Banach space. Multiplication is a continuous bilinear map of norm at most
one. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

private theorem qiholder_val_prop (u : qiHolderSpace K α) (p : qiholder_Pairs K) :
    (qiholder_val u).snd p =
      ((qiholder_val u).fst p.1.1 - (qiholder_val u).fst p.1.2) / dist p.1.1 p.1.2 ^ α :=
  Subtype.property (p := (· ∈ qiholder_graph K α)) u p

theorem qiholder_seminorm_nonneg (u : qiHolderSpace K α) : 0 ≤ qiholder_seminorm u := norm_nonneg _

/-- The norm of `C^{0,α}(K)` is `‖u‖_∞ + [u]_α`. -/
theorem qiholder_norm_eq (u : qiHolderSpace K α) :
    ‖u‖ = ‖qiholder_toBCF u‖ + qiholder_seminorm u :=
  WithLp.prod_norm_eq_of_L1 (qiholder_val u)

theorem qiholder_norm_toBCF_le (u : qiHolderSpace K α) : ‖qiholder_toBCF u‖ ≤ ‖u‖ := by
  rw [qiholder_norm_eq]
  exact le_add_of_nonneg_right (qiholder_seminorm_nonneg u)

theorem qiholder_abs_le (u : qiHolderSpace K α) (x : K) : |u x| ≤ ‖u‖ :=
  ((qiholder_toBCF u).norm_coe_le_norm x).trans (qiholder_norm_toBCF_le u)

/-- `[u]_α ≤ C` as soon as `|u x - u y| ≤ C dist x y ^ α` for all `x, y`. -/
theorem qiholder_seminorm_le {u : qiHolderSpace K α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, |u x - u y| ≤ C * dist x y ^ α) : qiholder_seminorm u ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).2 fun p ↦ ?_
  have hd : 0 < dist p.1.1 p.1.2 ^ α := Real.rpow_pos_of_pos (dist_pos.2 p.2) α
  have e : (qiholder_val u).snd p = (u p.1.1 - u p.1.2) / dist p.1.1 p.1.2 ^ α :=
        qiholder_val_prop u p
  rw [e, norm_div, Real.norm_of_nonneg hd.le, Real.norm_eq_abs, div_le_iff₀ hd]
  exact h _ _

/-- The Hölder bound `|u x - u y| ≤ [u]_α dist x y ^ α`. -/
theorem qiholder_abs_sub_le (u : qiHolderSpace K α) (x y : K) :
    |u x - u y| ≤ qiholder_seminorm u * dist x y ^ α := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, abs_zero]
    exact mul_nonneg (qiholder_seminorm_nonneg u) (Real.rpow_nonneg dist_nonneg _)
  have hd : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.2 hxy) α
  have h := (qiholder_val u).snd.norm_coe_le_norm ⟨(x, y), hxy⟩
  have e : (qiholder_val u).snd ⟨(x, y), hxy⟩ = (u x - u y) / dist x y ^ α :=
    qiholder_val_prop u _
  rwa [e, norm_div, Real.norm_of_nonneg hd.le, Real.norm_eq_abs, div_le_iff₀ hd] at h

@[ext] theorem qiholder_ext {u v : qiHolderSpace K α} (h : ∀ x, u x = v x) : u = v := by
  have h1 : (qiholder_val u).fst = (qiholder_val v).fst := BoundedContinuousFunction.ext h
  have h2 : (qiholder_val u).snd = (qiholder_val v).snd := by
    ext p
    rw [qiholder_val_prop u p, qiholder_val_prop v p, h1]
  exact Subtype.val_injective (p := (· ∈ qiholder_graph K α))
    (WithLp.ofLp_injective 1 (Prod.ext h1 h2))

/-- The element of `C^{0,α}(K)` given by a bounded continuous function with a Hölder bound. -/
@[expose] def qiholder_ofBCF (f : K →ᵇ ℝ) {L : ℝ}
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) : qiHolderSpace K α :=
  ⟨WithLp.toLp 1 (f, BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : qiholder_Pairs K ↦ (f p.1.1 - f p.1.2) / dist p.1.1 p.1.2 ^ α)
      (by
        have h1 : Continuous fun p : qiholder_Pairs K ↦ p.1.1 :=
          continuous_fst.comp continuous_subtype_val
        have h2 : Continuous fun p : qiholder_Pairs K ↦ p.1.2 :=
          continuous_snd.comp continuous_subtype_val
        exact ((f.continuous.comp h1).sub (f.continuous.comp h2)).div
          ((h1.dist h2).rpow_const fun p ↦ Or.inl (dist_pos.2 p.2).ne')
          fun p ↦ (Real.rpow_pos_of_pos (dist_pos.2 p.2) α).ne')
      L fun p ↦ by
        have hd : 0 < dist p.1.1 p.1.2 ^ α := Real.rpow_pos_of_pos (dist_pos.2 p.2) α
        rw [norm_div, Real.norm_of_nonneg hd.le, Real.norm_eq_abs, div_le_iff₀ hd]
        exact hL _ _),
    fun _ ↦ rfl⟩

@[simp] theorem qiholder_toBCF_ofBCF (f : K →ᵇ ℝ) {L : ℝ}
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) :
    qiholder_toBCF (qiholder_ofBCF f hL) = f := rfl

/-- A function with `|f x - f y| ≤ L dist x y ^ α`, `α > 0`, is continuous. -/
theorem qiholder_continuous (hα : 0 < α) {f : K → ℝ} {L : ℝ}
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ hL x y) ?_
  have h : Tendsto (fun x ↦ dist x y) (𝓝 y) (𝓝 0) :=
    (continuous_id.dist continuous_const).tendsto' y 0 (dist_self y)
  simpa [Real.zero_rpow hα.ne'] using (h.rpow_const (Or.inr hα.le)).const_mul L

/-- The element of `C^{0,α}(K)`, `α > 0`, given by a bounded function with a Hölder bound. -/
@[expose] def qiholder_mk (hα : 0 < α) (f : K → ℝ) {M L : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) : qiHolderSpace K α :=
  qiholder_ofBCF (BoundedContinuousFunction.ofNormedAddCommGroup f (qiholder_continuous hα hL) M hM)
    hL


theorem qiholder_norm_mk_le (hα : 0 < α) (f : K → ℝ) {M L : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) :
    ‖qiholder_mk hα f hM hL‖ ≤ M + L := by
  rw [qiholder_norm_eq]
  exact add_le_add ((BoundedContinuousFunction.norm_le hM0).2 hM) (qiholder_seminorm_le hL0 hL)

/-- The product of two elements of `C^{0,α}(K)`. -/
private def qiholder_mulFun (u v : qiHolderSpace K α) : qiHolderSpace K α :=
  ⟨WithLp.toLp 1 (qiholder_toBCF u * qiholder_toBCF v,
    (qiholder_toBCF u).compContinuous ⟨fun p : qiholder_Pairs K ↦ p.1.1,
        continuous_fst.comp continuous_subtype_val⟩ * (qiholder_val v).snd +
      (qiholder_val u).snd * (qiholder_toBCF v).compContinuous ⟨fun p : qiholder_Pairs K ↦ p.1.2,
        continuous_snd.comp continuous_subtype_val⟩),
    fun p ↦ by
      change u p.1.1 * (qiholder_val v).snd p + (qiholder_val u).snd p * v p.1.2 =
        (u p.1.1 * v p.1.1 - u p.1.2 * v p.1.2) / dist p.1.1 p.1.2 ^ α
      have eu : (qiholder_val u).snd p = (u p.1.1 - u p.1.2) / dist p.1.1 p.1.2 ^ α :=
        qiholder_val_prop u p
      have ev : (qiholder_val v).snd p = (v p.1.1 - v p.1.2) / dist p.1.1 p.1.2 ^ α := v.2 p
      rw [eu, ev]
      ring⟩

private theorem qiholder_norm_mulFun_le (u v : qiHolderSpace K α) :
    ‖qiholder_mulFun u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hs : qiholder_seminorm (qiholder_mulFun u v) ≤
      ‖qiholder_toBCF u‖ * qiholder_seminorm v + qiholder_seminorm u * ‖qiholder_toBCF v‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((qiholder_toBCF u).norm_compContinuous_le _) (norm_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((qiholder_toBCF v).norm_compContinuous_le _) (norm_nonneg _))
  have h1 : ‖qiholder_toBCF (qiholder_mulFun u v)‖ ≤ ‖qiholder_toBCF u‖ * ‖qiholder_toBCF v‖ :=
    norm_mul_le (qiholder_toBCF u) (qiholder_toBCF v)
  rw [qiholder_norm_eq, qiholder_norm_eq u, qiholder_norm_eq v]
  nlinarith [mul_nonneg (qiholder_seminorm_nonneg u) (qiholder_seminorm_nonneg v)]

/-- Left multiplication by `u`, as a continuous linear map. -/
private def qiholder_mulLeft (u : qiHolderSpace K α) : qiHolderSpace K α →L[ℝ] qiHolderSpace K α :=
  LinearMap.mkContinuous
    { toFun := qiholder_mulFun u
      map_add' := fun b c ↦ qiholder_ext fun x ↦ by
        change u x * (b x + c x) = u x * b x + u x * c x
        ring
      map_smul' := fun r c ↦ qiholder_ext fun x ↦ by
        change u x * (r * c x) = r * (u x * c x)
        ring }
    ‖u‖ (qiholder_norm_mulFun_le u)

/-- Multiplication on `C^{0,α}(K)`, a continuous bilinear map with `‖u v‖ ≤ ‖u‖ ‖v‖`. -/
def qiholder_mul : qiHolderSpace K α →L[ℝ] qiHolderSpace K α →L[ℝ] qiHolderSpace K α :=
  LinearMap.mkContinuous
    { toFun := qiholder_mulLeft (K := K) (α := α)
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun c ↦ qiholder_ext fun x ↦ by
        change (a x + b x) * c x = a x * c x + b x * c x
        ring
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun c ↦ qiholder_ext fun x ↦ by
        change (r * a x) * c x = r * (a x * c x)
        ring }
    1 fun u ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u)
        (qiholder_norm_mulFun_le (K := K) (α := α) u)

@[simp] theorem qiholder_mul_apply (u v : qiHolderSpace K α) (x : K) :
    qiholder_mul u v x = u x * v x := (rfl)

theorem qiholder_norm_mul_le (u v : qiHolderSpace K α) :
    ‖qiholder_mul u v‖ ≤ ‖u‖ * ‖v‖ :=
  qiholder_norm_mulFun_le u v

end QuenchedIntermittency.Flat
