module

public import QuenchedIntermittency.Flat.Holder.Little
public import QuenchedIntermittency.Frozen.Defs.SkewC2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # The divergence of a field of `𝓑` as a vector of `h^{0,1/2}(D̄)` (`07-flat.tex`, Step 2)

For `h ∈ 𝓑 = SkewC2 d` and `j < d` the function `(∇·h)_j = ∑_i ∂_i h_{ij}` on `D̄` is Lipschitz with
constant `d² ‖h‖` (mean value inequality on the open cube, then closure), hence an element of
`X = h^{0,1/2}(D̄)`. The map `h ↦ ∇·h` is a continuous linear map `𝓑 → X^d`
(`qiflatA_div`) with `‖∇·h‖ ≤ (d + d²) ‖h‖`. -/

public noncomputable section

open Filter Topology

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The `j`-th component `(∇·h)_j = ∑_i ∂_i h_{ij}` of the divergence of `h ∈ 𝓑`, on `D̄`
(`h.1.2.1 x l i k = ∂_l h_{ik}(x)`). -/
@[expose] def qiflatA_divFun (h : SkewC2 d) (j : Fin d) : qiholder_Dbar d → ℝ :=
  fun x ↦ ∑ i, h.1.2.1 x i i j

private theorem qiflatA_norm_snd_fst_le (h : SkewC2 d) (x : qiholder_Dbar d) :
    ‖h.1.2.1 x‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_coe_le_norm _ x).trans ((norm_fst_le h.1.2).trans (norm_snd_le h.1))

private theorem qiflatA_norm_snd_snd_le (h : SkewC2 d) (x : qiholder_Dbar d) :
    ‖h.1.2.2 x‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_coe_le_norm _ x).trans ((norm_snd_le h.1.2).trans (norm_snd_le h.1))

private theorem qiflatA_abs_entry_le (h : SkewC2 d) (x : qiholder_Dbar d) (i j : Fin d) :
    |h.1.2.1 x i i j| ≤ ‖h‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (h.1.2.1 x i i) j).trans ((norm_le_pi_norm (h.1.2.1 x i) i).trans
    ((norm_le_pi_norm (h.1.2.1 x) i).trans (qiflatA_norm_snd_fst_le h x)))

/-- The sup bound `|(∇·h)_j| ≤ d ‖h‖`. -/
theorem qiflatA_abs_divFun_le (h : SkewC2 d) (j : Fin d) (x : qiholder_Dbar d) :
    |qiflatA_divFun h j x| ≤ d * ‖h‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ qiflatA_abs_entry_le h x i j).trans ?_
  simp

/-- The linear map `a ↦ ∑_i a_{iij}`, `(∇·)_j` on the first derivatives. -/
private noncomputable def qiflatA_ell (d : ℕ) (j : Fin d) :
    (Fin d → Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ∑ i, a i i j
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.mul_sum] }

private theorem qiflatA_ell_apply (j : Fin d) (a : Fin d → Fin d → Fin d → ℝ) :
    qiflatA_ell d j a = ∑ i, a i i j := rfl

private theorem qiflatA_extendCube_of_mem {E : Type*} [Zero E] {f : qiholder_Dbar d → E}
    {y : Fin d → ℝ} (hy : y ∈ qiholder_Dbar d) : extendCube f y = f ⟨y, hy⟩ := by
  simp only [extendCube, hy, ↓reduceDIte]

private theorem qiflatA_hasFDerivAt (h : SkewC2 d) (j : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin d → ℝ) (1 / 2)) :
    HasFDerivAt (fun y ↦ qiflatA_ell d j (extendCube h.1.2.1 y))
      ((qiflatA_ell d j).comp (gradOfPartials fun m l ↦ extendCube h.1.2.2 x l m)) x := by
  have e : extendCube h.1.2.2 x = h.1.2.2 ⟨x, Metric.ball_subset_closedBall hx⟩ :=
    qiflatA_extendCube_of_mem _
  rw [e]
  exact (qiflatA_ell d j).hasFDerivAt.comp x (h.2.2 x hx).2

private theorem qiflatA_norm_deriv_le (h : SkewC2 d) (j : Fin d) (x : qiholder_Dbar d) :
    ‖(qiflatA_ell d j).comp (gradOfPartials fun m l ↦ h.1.2.2 x l m)‖ ≤ d * d * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have e : ((qiflatA_ell d j).comp (gradOfPartials fun m l ↦ h.1.2.2 x l m)) v =
      ∑ m, v m * ∑ i, h.1.2.2 x i m i j := by
    simp [gradOfPartials, qiflatA_ell_apply]
  rw [e, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm : ∀ m : Fin d, |v m * ∑ i, h.1.2.2 x i m i j| ≤ ‖v‖ * (d * ‖h‖) := fun m ↦ by
    rw [abs_mul]
    refine mul_le_mul (by simpa using norm_le_pi_norm v m) ?_ (abs_nonneg _) (norm_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin d, |h.1.2.2 x i m i j| ≤ ‖h‖ := fun i ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (h.1.2.2 x i m i) j).trans ((norm_le_pi_norm (h.1.2.2 x i m) i).trans
        ((norm_le_pi_norm (h.1.2.2 x i) m).trans ((norm_le_pi_norm (h.1.2.2 x) i).trans
          (qiflatA_norm_snd_snd_le h x))))
    exact (Finset.sum_le_sum fun i _ ↦ hi i).trans (by simp)
  refine (Finset.sum_le_sum fun m _ ↦ hm m).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg v, norm_nonneg h]

/-- The mean value inequality: `(∇·h)_j` is `d² ‖h‖`-Lipschitz on `D̄`. -/
theorem qiflatA_abs_divFun_sub_le (h : SkewC2 d) (j : Fin d) (x y : qiholder_Dbar d) :
    |qiflatA_divFun h j x - qiflatA_divFun h j y| ≤ d * d * ‖h‖ * dist x y ^ (1 : ℝ) := by
  set φ : (Fin d → ℝ) → ℝ := fun y ↦ qiflatA_ell d j (extendCube h.1.2.1 y) with hφ
  have hball : LipschitzOnWith (Real.toNNReal (d * d * ‖h‖)) φ (Metric.ball 0 (1 / 2)) := by
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y ↦ (qiflatA_ell d j).comp (gradOfPartials fun m l ↦ extendCube h.1.2.2 y l m))
      (fun y hy ↦ (qiflatA_hasFDerivAt h j hy).hasFDerivWithinAt) (fun y hy ↦ ?_)
    have e : extendCube h.1.2.2 y = h.1.2.2 ⟨y, Metric.ball_subset_closedBall hy⟩ :=
      qiflatA_extendCube_of_mem _
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), e]
    exact qiflatA_norm_deriv_le h j _
  have hcl := hball.closure (s := Metric.ball 0 (1 / 2)) (by
    rw [closure_ball _ (by norm_num)]
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : (Metric.closedBall (0 : Fin d → ℝ) (1 / 2)).domRestrict φ =
        fun x : qiholder_Dbar d ↦ qiflatA_ell d j (h.1.2.1 x) := funext fun x ↦ by
      simp only [Set.domRestrict_apply, hφ]
      rw [qiflatA_extendCube_of_mem x.2]
    rw [this]
    exact (qiflatA_ell d j).continuous.comp h.1.2.1.continuous)
  rw [closure_ball _ (by norm_num)] at hcl
  have := hcl.dist_le_mul x.1 x.2 y.1 y.2
  simp only [hφ, qiflatA_extendCube_of_mem x.2, qiflatA_extendCube_of_mem y.2] at this
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq] at this
  rw [Real.rpow_one, Subtype.dist_eq]
  exact this

/-- Two elements of `h^{0,1/2}(D̄)` with the same values are equal. -/
theorem qiflatA_ext {u v : qiLittleHolder d} (h : ∀ x, u x = v x) : u = v :=
  Subtype.ext (qiholder_ext h)

/-- The component `(∇·h)_j` as an element of `X = h^{0,1/2}(D̄)` (it is Lipschitz). -/
@[expose] def qiflatA_divX (h : SkewC2 d) (j : Fin d) : qiLittleHolder d :=
  qiholder_mkLittle (α := 1) (by norm_num) (qiflatA_divFun h j) (qiflatA_abs_divFun_le h j)
    (by positivity) (fun x y ↦ qiflatA_abs_divFun_sub_le h j x y)

@[simp] theorem qiflatA_divX_apply (h : SkewC2 d) (j : Fin d) (x : qiholder_Dbar d) :
    qiflatA_divX h j x = qiflatA_divFun h j x := rfl

/-- `‖(∇·h)_j‖_X ≤ (d + d²) ‖h‖`. -/
theorem qiflatA_norm_divX_le (h : SkewC2 d) (j : Fin d) :
    ‖qiflatA_divX h j‖ ≤ (d + d * d) * ‖h‖ := by
  have := qiholder_norm_mkLittle_le (α := 1) (by norm_num) (qiflatA_divFun h j)
    (qiflatA_abs_divFun_le h j) (by positivity) (by positivity)
    (fun x y ↦ qiflatA_abs_divFun_sub_le h j x y)
  have e : (d : ℝ) * ‖h‖ + d * d * ‖h‖ = (d + d * d) * ‖h‖ := by ring
  exact this.trans e.le

/-- `h ↦ ∇·h`, the continuous linear map `𝓑 → X^d` with `‖∇·h‖ ≤ (d + d²) ‖h‖`. -/
@[expose] def qiflatA_div (d : ℕ) : SkewC2 d →L[ℝ] (Fin d → qiLittleHolder d) :=
  LinearMap.mkContinuous
    { toFun := fun h j ↦ qiflatA_divX h j
      map_add' := fun a b ↦ funext fun j ↦ qiflatA_ext fun x ↦ by
        simp [qiflatA_divFun, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ funext fun j ↦ qiflatA_ext fun x ↦ by
        simp [qiflatA_divFun, Finset.mul_sum] }
    (d + d * d) fun h ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ qiflatA_norm_divX_le h j


theorem qiflatA_norm_div_le (h : SkewC2 d) : ‖qiflatA_div d h‖ ≤ (d + d * d) * ‖h‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ qiflatA_norm_divX_le h j

end QuenchedIntermittency.Flat
