module

public import AnomalousScaling.Prelim.Shared.SineH2
public import AnomalousScaling.Model.Core.Cubes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Shared.ScalarPoisson
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The dual problem `iμφ − σΔφ = ψ` on a cube (Proposition 4.8, Step 4)

`sections/12-decay.tex:45-47`, written as the real system for `φ = P + iQ` and `ψ = w₁ − i w₂`:
`−σΔP − μQ = w₁` and `−σΔQ + μP = −w₂`. Existence uses the Dirichlet Poisson solution operator `S`
(symmetric on `L²`) and the Lax–Milgram inverse of `1 + (μ/σ)² S²`; the bounds are the energy
identities, and `‖∇²φ‖ ≤ ‖Δφ‖` is AZ's sine-series estimate on cubes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped InnerProductSpace

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

private theorem lldec2_inner_eq {U : Set (Vec d)} (f g : Lp ℝ 2 (volume.restrict U))
    {F G : Vec d → ℝ} (hF : f =ᵐ[volume.restrict U] F) (hG : g =ᵐ[volume.restrict U] G) :
    ⟪f, g⟫_ℝ = ∫ x in U, F x * G x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with x hx hy
  rw [hx, hy, real_inner_eq_re_inner]
  simp [mul_comm]

/-- Solvability of the coupled system on a bounded convex domain. -/
private theorem lldec2_dual_exists [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {w1 w2 : Vec d → ℝ} (h1 : MemScalarL2 U w1)
    (h2 : MemScalarL2 U w2) :
    ∃ P Q : H10Function U,
      (∀ v : H10Function U,
        σ * ∫ x in U, vecDot (P.toH1Function.grad x) (v.toH1Function.grad x) =
          ∫ x in U, (w1 x + μ * Q.toH1Function.toFun x) * v.toH1Function.toFun x) ∧
      ∀ v : H10Function U,
        σ * ∫ x in U, vecDot (Q.toH1Function.grad x) (v.toH1Function.grad x) =
          ∫ x in U, (-w2 x - μ * P.toH1Function.toFun x) * v.toH1Function.toFun x := by
  have hsol (f : Lp ℝ 2 (volume.restrict U)) :=
    AnomalousScaling.Block.Potential.exists_h10_scalar_poisson hU (f := f) (Lp.memLp f)
  choose φ hφ using hsol
  set S : Lp ℝ 2 (volume.restrict U) → Lp ℝ 2 (volume.restrict U) := fun f ↦
    (show MemLp (φ f).toH1Function.toFun 2 (volume.restrict U) from
      (φ f).toH1Function.memL2).toLp _ with hS
  have hSae (f) : S f =ᵐ[volume.restrict U] (φ f).toH1Function.toFun := MemLp.coeFn_toLp _
  have hpair (f g : Lp ℝ 2 (volume.restrict U)) : ⟪S f, g⟫_ℝ =
      ∫ x in U, vecDot ((φ g).toH1Function.grad x) ((φ f).toH1Function.grad x) := by
    rw [lldec2_inner_eq (S f) g (hSae f) (Filter.EventuallyEq.refl _ _), hφ g (φ f)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hsymm (f g) : ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ := by
    rw [real_inner_comm (S g) f, hpair, hpair]
    exact integral_congr_ae (ae_of_all _ fun x ↦ vecDot_comm _ _)
  have hadd (f g) : S (f + g) = S f + S g := ext_inner_right ℝ fun h ↦ by
    rw [inner_add_left, hsymm, hsymm, hsymm, inner_add_left]
  have hsmul (c : ℝ) (f) : S (c • f) = c • S f := ext_inner_right ℝ fun h ↦ by
    rw [real_inner_smul_left, hsymm, hsymm, real_inner_smul_left]
  set L : Lp ℝ 2 (volume.restrict U) →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) :=
    { toFun := S, map_add' := hadd, map_smul' := hsmul } with hL
  have hLs : L.IsSymmetric := hsymm
  set T : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
    σ⁻¹ • ⟨L, hLs.continuous⟩ with hT
  have hTS (f) : T f = σ⁻¹ • S f := rfl
  have hTsymm (f g) : ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ := by
    rw [hTS, hTS, real_inner_smul_left, real_inner_smul_right, hsymm]
  set A : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
    ContinuousLinearMap.id ℝ _ + μ ^ 2 • T.comp T with hA
  have hAap (u) : A u = u + μ ^ 2 • T (T u) := rfl
  set B := (innerSL ℝ (E := Lp ℝ 2 (volume.restrict U))).comp A with hB
  have hBap (u v) : B u v = ⟪A u, v⟫_ℝ := rfl
  have hco : IsCoercive B := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul, hBap, hAap, inner_add_left, real_inner_smul_left, hTsymm,
      real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
  have hsurj (z) : ∃ p, A p = z := by
    refine ⟨hco.continuousLinearEquivOfBilin.symm z, ext_inner_right ℝ fun v ↦ ?_⟩
    rw [← hBap, ← hco.continuousLinearEquivOfBilin_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  set f1 : Lp ℝ 2 (volume.restrict U) := h1.toLp w1 with hf1
  set f2 : Lp ℝ 2 (volume.restrict U) := h2.toLp w2 with hf2
  obtain ⟨p, hp⟩ := hsurj (T f1 - μ • T (T f2))
  set q := -T f2 - μ • T p with hq
  have hpq : p = T (f1 + μ • q) := by
    rw [hAap] at hp
    rw [hq, map_add, map_smul, map_sub, map_neg, map_smul]
    conv_lhs => rw [eq_sub_of_add_eq hp]
    module
  have hqp : q = T (-f2 - μ • p) := by rw [hq, map_sub, map_neg, map_smul]
  set F1 := σ⁻¹ • (f1 + μ • q) with hF1
  set F2 := σ⁻¹ • (-f2 - μ • p) with hF2
  have hSF (z) : S (σ⁻¹ • z) = T z := hsmul _ _
  have hPp : p =ᵐ[volume.restrict U] (φ F1).toH1Function.toFun := by
    have h : p = S F1 := by rw [hF1, hSF, ← hpq]
    rw [h]
    exact hSae F1
  have hQq : q =ᵐ[volume.restrict U] (φ F2).toH1Function.toFun := by
    have h : q = S F2 := by rw [hF2, hSF, ← hqp]
    rw [h]
    exact hSae F2
  have hweak {F : Lp ℝ 2 (volume.restrict U)} {G : Lp ℝ 2 (volume.restrict U)} {H : Vec d → ℝ}
      (hF : F = σ⁻¹ • G) (hG : G =ᵐ[volume.restrict U] H) (v : H10Function U) :
      σ * ∫ x in U, vecDot ((φ F).toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in U, H x * v.toH1Function.toFun x := by
    rw [hφ F v, ← integral_const_mul]
    refine integral_congr_ae ?_
    have h := Lp.coeFn_smul σ⁻¹ G
    rw [← hF] at h
    filter_upwards [h, hG] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
    field_simp
  refine ⟨φ F1, φ F2, hweak hF1 ?_, hweak hF2 ?_⟩
  · filter_upwards [Lp.coeFn_add f1 (μ • q), Lp.coeFn_smul μ q, h1.coeFn_toLp, hQq]
      with x h3 h4 h5 h6
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, smul_eq_mul]
  · filter_upwards [Lp.coeFn_sub (-f2) (μ • p), Lp.coeFn_neg f2, Lp.coeFn_smul μ p,
      h2.coeFn_toLp, hPp] with x h3 h4 h5 h6 h7
    rw [h3, Pi.sub_apply, h4, h5, Pi.neg_apply, Pi.smul_apply, h6, h7, smul_eq_mul]

/-- `2|∫(ab + ce)| ≤ t∫(a² + c²) + t⁻¹∫(b² + e²)`. -/
private theorem lldec2_cross {α : Type*} [MeasurableSpace α] {m : Measure α} {a b c e : α → ℝ}
    (ha : MemLp a 2 m) (hb : MemLp b 2 m) (hc : MemLp c 2 m) (he : MemLp e 2 m) {t : ℝ}
    (ht : 0 < t) :
    2 * |(∫ x, a x * b x ∂m) + ∫ x, c x * e x ∂m| ≤
      t * ((∫ x, a x ^ 2 ∂m) + ∫ x, c x ^ 2 ∂m) +
        t⁻¹ * ((∫ x, b x ^ 2 ∂m) + ∫ x, e x ^ 2 ∂m) := by
  have i1 : Integrable (fun x ↦ a x * b x) m := ha.integrable_mul hb
  have i2 : Integrable (fun x ↦ c x * e x) m := hc.integrable_mul he
  have key : ∀ x y : ℝ, 2 * |x * y| ≤ t * x ^ 2 + t⁻¹ * y ^ 2 := fun x y ↦ by
    have h := two_mul_le_add_sq (Real.sqrt t * |x|) ((Real.sqrt t)⁻¹ * |y|)
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt ht.le, sq_abs, sq_abs] at h
    refine le_trans (le_of_eq ?_) h
    rw [abs_mul]
    field_simp
  have j1 : Integrable (fun x ↦ t * a x ^ 2 + t⁻¹ * b x ^ 2) m :=
    (ha.integrable_sq.const_mul t).add (hb.integrable_sq.const_mul t⁻¹)
  have j2 : Integrable (fun x ↦ t * c x ^ 2 + t⁻¹ * e x ^ 2) m :=
    (hc.integrable_sq.const_mul t).add (he.integrable_sq.const_mul t⁻¹)
  have hbd : |∫ x, (a x * b x + c x * e x) ∂m| ≤
      ∫ x, (t * a x ^ 2 + t⁻¹ * b x ^ 2 + (t * c x ^ 2 + t⁻¹ * e x ^ 2)) / 2 ∂m := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono (i1.add i2).abs ((j1.add j2).div_const 2) fun x ↦ ?_)
    have h3 := abs_add_le (a x * b x) (c x * e x)
    have h4 := key (a x) (b x)
    have h5 := key (c x) (e x)
    simp only
    linarith
  rw [integral_add i1 i2, integral_div, integral_add j1 j2,
    integral_add (ha.integrable_sq.const_mul t) (hb.integrable_sq.const_mul t⁻¹),
    integral_add (hc.integrable_sq.const_mul t) (he.integrable_sq.const_mul t⁻¹)] at hbd
  simp only [integral_const_mul] at hbd
  linarith

/-- **The dual problem** (12:45-47): on `x + □_k`, with `‖w‖² = ‖w₁‖² + ‖w₂‖²`, there are `P, Q`
with `−σΔP − μQ = w₁`, `−σΔQ + μP = −w₂`, `‖(P,Q)‖ ≤ ‖w‖/|μ|`,
`‖(∇P,∇Q)‖² ≤ ‖w‖²/(|μ|σ)` and `‖(∇²P,∇²Q)‖ ≤ ‖w‖/σ`. -/
theorem lldec2_dual [NeZero d] (x : Vec d) (k : ℤ) {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ 0)
    {w1 w2 : Vec d → ℝ} (h1 : MemScalarL2 (cube x k) w1) (h2 : MemScalarL2 (cube x k) w2) :
    ∃ P Q : H10Function (cube x k), ∃ HP : HasWeakHessianOn (cube x k) P.toH1Function,
      ∃ HQ : HasWeakHessianOn (cube x k) Q.toH1Function,
      (∀ v : H10Function (cube x k),
        σ * ∫ y in cube x k, vecDot (P.toH1Function.grad y) (v.toH1Function.grad y) =
          ∫ y in cube x k, (w1 y + μ * Q.toH1Function.toFun y) * v.toH1Function.toFun y) ∧
      (∀ v : H10Function (cube x k),
        σ * ∫ y in cube x k, vecDot (Q.toH1Function.grad y) (v.toH1Function.grad y) =
          ∫ y in cube x k, (-w2 y - μ * P.toH1Function.toFun y) * v.toH1Function.toFun y) ∧
      |μ| * σ * ((∫ y in cube x k, vecNormSq (P.toH1Function.grad y)) +
          ∫ y in cube x k, vecNormSq (Q.toH1Function.grad y)) ≤
        (∫ y in cube x k, w1 y ^ 2) + ∫ y in cube x k, w2 y ^ 2 ∧
      μ ^ 2 * ((∫ y in cube x k, P.toH1Function.toFun y ^ 2) +
          ∫ y in cube x k, Q.toH1Function.toFun y ^ 2) ≤
        (∫ y in cube x k, w1 y ^ 2) + ∫ y in cube x k, w2 y ^ 2 ∧
      σ ^ 2 * ((∑ i, ∑ j, ‖HP.hessCoordToScalarL2 i j‖ ^ 2) +
          ∑ i, ∑ j, ‖HQ.hessCoordToScalarL2 i j‖ ^ 2) ≤
        (∫ y in cube x k, w1 y ^ 2) + ∫ y in cube x k, w2 y ^ 2 := by
  have hU : IsOpenBoundedConvexDomain (cube x k) := (compare_cube_domain x k).1
  have : IsFiniteMeasure (volume.restrict (cube x k)) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  obtain ⟨P, Q, hP, hQ⟩ := lldec2_dual_exists hU hσ μ h1 h2
  set p := P.toH1Function.toFun with hpdef
  set q := Q.toH1Function.toFun with hqdef
  have hp : MemLp p 2 (volume.restrict (cube x k)) := P.toH1Function.memL2
  have hq : MemLp q 2 (volume.restrict (cube x k)) := Q.toH1Function.memL2
  have hw1 : MemLp w1 2 (volume.restrict (cube x k)) := h1
  have hw2 : MemLp w2 2 (volume.restrict (cube x k)) := h2
  have hF1 : MemLp (fun y ↦ w1 y + μ * q y) 2 (volume.restrict (cube x k)) :=
    hw1.add (hq.const_mul μ)
  have hF2 : MemLp (fun y ↦ -w2 y - μ * p y) 2 (volume.restrict (cube x k)) :=
    hw2.neg.sub (hp.const_mul μ)
  -- the two tested identities
  have e1 (v : Vec d → ℝ) (hv : MemLp v 2 (volume.restrict (cube x k))) :
      ∫ y in cube x k, (w1 y + μ * q y) * v y =
        (∫ y in cube x k, w1 y * v y) + μ * ∫ y in cube x k, q y * v y := by
    have i1 : Integrable (fun y ↦ w1 y * v y) (volume.restrict (cube x k)) := hw1.integrable_mul hv
    have i2 : Integrable (fun y ↦ q y * v y) (volume.restrict (cube x k)) := hq.integrable_mul hv
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul μ)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have e2 (v : Vec d → ℝ) (hv : MemLp v 2 (volume.restrict (cube x k))) :
      ∫ y in cube x k, (-w2 y - μ * p y) * v y =
        -(∫ y in cube x k, w2 y * v y) - μ * ∫ y in cube x k, p y * v y := by
    have i1 : Integrable (fun y ↦ w2 y * v y) (volume.restrict (cube x k)) := hw2.integrable_mul hv
    have i2 : Integrable (fun y ↦ p y * v y) (volume.restrict (cube x k)) := hp.integrable_mul hv
    have i1' : Integrable (fun y ↦ -(w2 y * v y)) (volume.restrict (cube x k)) := i1.neg
    rw [← integral_const_mul, ← integral_neg, ← integral_sub i1' (i2.const_mul μ)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hPP := (hP P).trans (e1 p hp)
  have hQQ := (hQ Q).trans (e2 q hq)
  have hPQ := (hP Q).trans (e1 q hq)
  have hQP := (hQ P).trans (e2 p hp)
  have hsym : ∫ y in cube x k, vecDot (P.toH1Function.grad y) (Q.toH1Function.grad y) =
      ∫ y in cube x k, vecDot (Q.toH1Function.grad y) (P.toH1Function.grad y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ vecDot_comm _ _)
  rw [hsym] at hPQ
  have hpq : ∫ y in cube x k, p y * q y = ∫ y in cube x k, q y * p y :=
    integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  have hss (v : Vec d → ℝ) : ∫ y in cube x k, v y * v y = ∫ y in cube x k, v y ^ 2 :=
    integral_congr_ae (ae_of_all _ fun y ↦ (sq _).symm)
  set N := (∫ y in cube x k, w1 y ^ 2) + ∫ y in cube x k, w2 y ^ 2 with hN
  set X := (∫ y in cube x k, p y ^ 2) + ∫ y in cube x k, q y ^ 2 with hX
  have hN0 : 0 ≤ N := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hX0 : 0 ≤ X := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  -- `μ‖(P,Q)‖² = -∫(w₂P + w₁Q)`
  have hmu : μ * X = -((∫ y in cube x k, w2 y * p y) + ∫ y in cube x k, w1 y * q y) := by
    rw [hss q] at hPQ
    rw [hss p] at hQP
    rw [hX]
    linear_combination hQP - hPQ
  have hμa : 0 < |μ| := abs_pos.2 hμ
  have hbound : μ ^ 2 * X ≤ N := by
    have h := lldec2_cross hw2 hp hw1 hq (inv_pos.2 hμa)
    rw [inv_inv, ← neg_neg ((∫ y in cube x k, w2 y * p y) + ∫ y in cube x k, w1 y * q y), ← hmu,
      abs_neg, abs_mul, abs_of_nonneg hX0] at h
    rw [add_comm (∫ y in cube x k, w2 y ^ 2), ← hN, ← hX] at h
    have h' : |μ| * X ≤ |μ|⁻¹ * N := by linarith
    rw [← sq_abs, sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h' hμa.le).trans_eq (by field_simp)
  -- the gradient bound
  have hgrad (v : H10Function (cube x k)) :
      ∫ y in cube x k, vecDot (v.toH1Function.grad y) (v.toH1Function.grad y) =
        ∫ y in cube x k, vecNormSq (v.toH1Function.grad y) := rfl
  have hG : |μ| * σ * ((∫ y in cube x k, vecNormSq (P.toH1Function.grad y)) +
      ∫ y in cube x k, vecNormSq (Q.toH1Function.grad y)) ≤ N := by
    have hsum : σ * ((∫ y in cube x k, vecNormSq (P.toH1Function.grad y)) +
        ∫ y in cube x k, vecNormSq (Q.toH1Function.grad y)) =
        (∫ y in cube x k, w1 y * p y) - ∫ y in cube x k, w2 y * q y := by
      rw [← hgrad, ← hgrad]
      linear_combination hPP + hQQ + μ * hpq.symm
    have h := lldec2_cross hw1 hp hw2.neg hq (inv_pos.2 hμa)
    have hneg : ∫ y in cube x k, (-w2) y * q y = -∫ y in cube x k, w2 y * q y := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)
    have hsq : ∫ y in cube x k, (-w2) y ^ 2 = ∫ y in cube x k, w2 y ^ 2 :=
      integral_congr_ae (ae_of_all _ fun y ↦ by simp)
    rw [inv_inv, hneg, hsq, ← sub_eq_add_neg, ← hsum, ← hN, ← hX] at h
    have h2 := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two) h
    have h3 : |μ| * X ≤ |μ|⁻¹ * N := by
      have e : |μ| * X = |μ|⁻¹ * (μ ^ 2 * X) := by
        rw [← sq_abs μ]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hμa.le)
    have h4 := mul_le_mul_of_nonneg_left (show σ * ((∫ y in cube x k,
        vecNormSq (P.toH1Function.grad y)) + ∫ y in cube x k, vecNormSq (Q.toH1Function.grad y)) ≤
        |μ|⁻¹ * N by linarith) hμa.le
    rw [mul_assoc]
    exact h4.trans_eq (by field_simp)
  -- the Hessians
  have hhess (v : H10Function (cube x k)) {F : Vec d → ℝ}
      (hF : MemLp F 2 (volume.restrict (cube x k)))
      (hv : ∀ z : H10Function (cube x k),
        σ * ∫ y in cube x k, vecDot (v.toH1Function.grad y) (z.toH1Function.grad y) =
          ∫ y in cube x k, F y * z.toH1Function.toFun y) :
      ∃ H : HasWeakHessianOn (cube x k) v.toH1Function,
        σ ^ 2 * ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 ≤ ∫ y in cube x k, F y ^ 2 := by
    have hw : WeakPoissonEquationOn (cube x k) v.toH1Function (fun y ↦ σ⁻¹ * F y) := by
      intro z hz hzc hzs
      set Z : H10Function (cube x k) := H10Function.ofContDiff hU.1 hz hzc hzs
      have h : σ * ∫ y in cube x k, vecDot (v.toH1Function.grad y) (euclideanGradient z y) =
          ∫ y in cube x k, F y * z y := hv Z
      refine mul_left_cancel₀ hσ.ne' ?_
      rw [h, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by field_simp)
    obtain ⟨⟨H, hH⟩, -⟩ := AnomalousScaling.SineH2.sineH2_poisson_cube x k v
      (f := fun y ↦ σ⁻¹ * F y) (hF.const_mul σ⁻¹) hw
    refine ⟨H, (mul_le_mul_of_nonneg_left hH (sq_nonneg σ)).trans_eq ?_⟩
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by field_simp)
  obtain ⟨HP, hHP⟩ := hhess P hF1 hP
  obtain ⟨HQ, hHQ⟩ := hhess Q hF2 hQ
  refine ⟨P, Q, HP, HQ, hP, hQ, hG, hbound, ?_⟩
  rw [mul_add]
  refine (add_le_add hHP hHQ).trans ?_
  -- `‖w₁ + μQ‖² + ‖w₂ + μP‖² = ‖w‖² − μ²‖(P,Q)‖²`
  have e3 (a b : Vec d → ℝ) (ha : MemLp a 2 (volume.restrict (cube x k)))
      (hb : MemLp b 2 (volume.restrict (cube x k))) (c : ℝ) :
      ∫ y in cube x k, (a y + c * b y) ^ 2 = (∫ y in cube x k, a y ^ 2) +
        2 * c * (∫ y in cube x k, a y * b y) + c ^ 2 * ∫ y in cube x k, b y ^ 2 := by
    have i0 : Integrable (fun y ↦ a y ^ 2) (volume.restrict (cube x k)) := ha.integrable_sq
    have i1 : Integrable (fun y ↦ 2 * c * (a y * b y)) (volume.restrict (cube x k)) :=
      (ha.integrable_mul hb).const_mul _
    have i2 : Integrable (fun y ↦ c ^ 2 * b y ^ 2) (volume.restrict (cube x k)) :=
      hb.integrable_sq.const_mul _
    have i01 : Integrable (fun y ↦ a y ^ 2 + 2 * c * (a y * b y)) (volume.restrict (cube x k)) :=
      i0.add i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i0 i1, ← integral_add i01 i2]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hF2sq : ∫ y in cube x k, (-w2 y - μ * p y) ^ 2 = ∫ y in cube x k, (w2 y + μ * p y) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hF2sq, e3 w1 q hw1 hq, e3 w2 p hw2 hp]
  have h : μ * ((∫ y in cube x k, w1 y * q y) + ∫ y in cube x k, w2 y * p y) = -(μ ^ 2 * X) := by
    linear_combination μ * hmu
  have hμX : 0 ≤ μ ^ 2 * X := mul_nonneg (sq_nonneg _) hX0
  have e : (∫ y in cube x k, w1 y ^ 2) + 2 * μ * (∫ y in cube x k, w1 y * q y) +
      μ ^ 2 * (∫ y in cube x k, q y ^ 2) +
      ((∫ y in cube x k, w2 y ^ 2) + 2 * μ * (∫ y in cube x k, w2 y * p y) +
        μ ^ 2 * ∫ y in cube x k, p y ^ 2) = N - μ ^ 2 * X := by
    rw [hN]
    rw [hX] at h ⊢
    linear_combination 2 * h
  rw [e]
  linarith

end LagrangianIntermittency.Decay
