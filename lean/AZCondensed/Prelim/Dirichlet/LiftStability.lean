module

public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Ambient.CoefficientFieldHilbert
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stability with an arbitrary Dirichlet boundary lift

The weak equations are on H¹ functions, and the lift leaves an H¹₀ correction.
Adapted from `AnomalousScaling/Prelim/Measurability/Stability.lean` (the coefficient multiplication
and the coercive energy argument).
-/

public section

open MeasureTheory Homogenization Filter
open scoped ENNReal RealInnerProductSpace Topology Matrix.Norms.Elementwise

namespace AZCondensed.Prelim

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private theorem memVectorL2_coeffFlux {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volumeMeasureOn U))
    {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
    MemVectorL2 U fun x ↦ matVecMul (a x) (f x) := by
  refine MemLp.of_eval fun i ↦ ?_
  change MemLp (fun x ↦ ∑ j, a x i j * f x j) 2 (volumeMeasureOn U)
  exact memLp_finsetSum _ fun j _ ↦ (ha i j).fun_mul (hf.eval j)

private theorem integral_vecDot_self {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
    ∫ x in U, vecNormSq (f x) = ‖toHilbertVectorL2OfVecField hf‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_toHilbertVectorL2OfVecField_eq_integral hf hf).symm

private theorem norm_toHilbertVectorL2_coeffFlux_le {a : CoeffField d} {j : ℝ}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volumeMeasureOn U))
    (hbound : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x)‖ ≤ j)
    {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
    ‖toHilbertVectorL2OfVecField (memVectorL2_coeffFlux ha hf)‖ ≤
      j * ‖toHilbertVectorL2OfVecField hf‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hbound, coeFn_toHilbertVectorL2OfVecField (memVectorL2_coeffFlux ha hf),
    coeFn_toHilbertVectorL2OfVecField hf] with x hx h1 h2
  rw [h1, h2]
  change ‖HilbertVec.ofVec (matVecMul (a x) (f x))‖ ≤ j * ‖HilbertVec.ofVec (f x)‖
  rw [← HilbertVec.toVec_ofVec (f x), ← HilbertVec.applyMat_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem coeffFlux_tendsto_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : CoeffField d} {b : ι → CoeffField d} {j : ℝ}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volumeMeasureOn U))
    (hb : ∀ n i j, MemLp (fun x ↦ b n x i j) ⊤ (volumeMeasureOn U))
    (hab : ∀ n, ∀ᵐ x ∂volumeMeasureOn U,
      ‖HilbertVec.applyMat (b n x - a x)‖ ≤ j)
    (h : Tendsto (fun n ↦ eLpNorm (b n - a) 2 (volumeMeasureOn U)) l (𝓝 0))
    {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
    Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField
      (memVectorL2_coeffFlux (fun i k ↦ (hb n i k).sub (ha i k)) hf)‖) l (𝓝 0) := by
  have hm : TendstoInMeasure (volumeMeasureOn U) b l a :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num) h
  let P (n : ι) := fun x ↦ matVecMul (b n x - a x) (f x)
  have hP (n : ι) : MemVectorL2 U (P n) :=
    memVectorL2_coeffFlux (fun i k ↦ (hb n i k).sub (ha i k)) hf
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hsq (n : ℕ) :
      ‖toHilbertVectorL2OfVecField (hP (ns (ms n)))‖ ^ 2 =
        ∫ x in U, vecNormSq (P (ns (ms n)) x) := (integral_vecDot_self _).symm
  have hint : Integrable (fun x ↦ j ^ 2 * vecNormSq (f x)) (volumeMeasureOn U) := by
    exact (integrableOn_vecDot_of_memVectorL2 hf hf).const_mul _
  have hdom (n : ℕ) : ∀ᵐ x ∂volumeMeasureOn U,
      ‖vecNormSq (P (ns (ms n)) x)‖ ≤ j ^ 2 * vecNormSq (f x) := by
    filter_upwards [hab (ns (ms n))] with x hx
    have hn : ‖HilbertVec.ofVec (P (ns (ms n)) x)‖ ≤ j * ‖HilbertVec.ofVec (f x)‖ := by
      change ‖HilbertVec.ofVec (matVecMul (b (ns (ms n)) x - a x) (f x))‖ ≤ _
      rw [← HilbertVec.toVec_ofVec (f x), ← HilbertVec.applyMat_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    simpa only [mul_pow, HilbertVec.norm_sq_ofVec, vecNormSq] using hh
  have hlim : ∀ᵐ x ∂volumeMeasureOn U,
      Tendsto (fun n ↦ vecNormSq (P (ns (ms n)) x)) atTop (𝓝 0) := by
    filter_upwards [hms] with x hx
    have hcont : Continuous fun A : Mat d ↦ vecNormSq (matVecMul (A - a x) (f x)) := by
      unfold vecNormSq vecDot matVecMul
      fun_prop
    have h' := (hcont.tendsto (a x)).comp hx
    simpa [P, Function.comp_def, matVecMul, vecNormSq, vecDot] using h'
  have hcont : Continuous (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ j ^ 2 * vecNormSq (f x))
    (fun n ↦ hcont.comp_aestronglyMeasurable (hP (ns (ms n))).aestronglyMeasurable)
    hint hdom hlim
  have ht' : Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField (hP (ns (ms n)))‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [hsq, integral_zero] using ht
  have h' := Real.continuous_sqrt.continuousAt.tendsto.comp ht'
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h'
  exact h'

/-- Equation (2.6). Uniform ellipticity gives the normalized energy estimate for the zero-trace
difference after a boundary lift. Under L² convergence of the coefficients and forcing and H¹
convergence of the lift, both sides tend to zero.
The countably generated filter covers the L² × L² × H¹ topology in the paper. -/
theorem dirichlet_lift_stability {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {j : ℝ} (hj : 1 ≤ j) (a : CoeffField d) (b : ι → CoeffField d)
    (ha : IsUniformlyElliptic U a) (hb : ∀ n, IsUniformlyElliptic U (b n))
    (haBound : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x)‖ ≤ j)
    (hbBound : ∀ n, ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (b n x)‖ ≤ j)
    (_haEll : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    (hbEll : ∀ n, ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (b n x) ζ))
    (u : H1Function U) (u' ψ : ι → H1Function U) (w : ι → H10Function U)
    (g : Vec d → Vec d) (g' : ι → Vec d → Vec d)
    (hg : MemVectorL2 U g) (hg' : ∀ n, MemVectorL2 U (g' n))
    (hu : ∀ t : H10Function U,
      (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (t.toH1Function.grad x)) =
        -∫ x in U, vecDot (g x) (t.toH1Function.grad x))
    (hu' : ∀ n (t : H10Function U),
      (∫ x in U, vecDot (matVecMul (b n x) ((u' n).grad x)) (t.toH1Function.grad x)) =
        -∫ x in U, vecDot (g' n x) (t.toH1Function.grad x))
    (hw : ∀ n, (w n).toH1Function = u' n - u - ψ n) :
    let R := fun n x ↦ matVecMul (b n x - a x) (u.grad x) +
      (g' n x - g x) + matVecMul (b n x) ((ψ n).grad x)
    let N := fun f : Vec d → Vec d ↦ Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (f x)))
    (∀ n, MemVectorL2 U (R n) ∧ N (w n).toH1Function.grad ≤ j * N (R n)) ∧
    (Tendsto (fun n ↦ eLpNorm (b n - a) 2 (volumeMeasureOn U)) l (𝓝 0) →
      Tendsto (fun n ↦ toHilbertVectorL2OfVecField (hg' n)) l
        (𝓝 (toHilbertVectorL2OfVecField hg)) →
      Tendsto (fun n ↦ ‖(ψ n).toScalarL2‖ + ‖(ψ n).gradToHilbertVectorL2‖) l (𝓝 0) →
      Tendsto (fun n ↦ N (R n)) l (𝓝 0) ∧
        Tendsto (fun n ↦ N (w n).toH1Function.grad) l (𝓝 0)) := by
  let A (n : ι) := fun x ↦ matVecMul (b n x - a x) (u.grad x)
  let B (n : ι) := fun x ↦ matVecMul (b n x) ((ψ n).grad x)
  let G (n : ι) := g' n - g
  let R (n : ι) := A n + G n + B n
  let N (f : Vec d → Vec d) := Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (f x)))
  change (∀ n, MemVectorL2 U (R n) ∧ N (w n).toH1Function.grad ≤ j * N (R n)) ∧ _
  have hA (n : ι) : MemVectorL2 U (A n) :=
    memVectorL2_coeffFlux (fun i k ↦ ((hb n).1 i k).sub (ha.1 i k)) u.grad_memVectorL2
  have hB (n : ι) : MemVectorL2 U (B n) := memVectorL2_coeffFlux (hb n).1 (ψ n).grad_memVectorL2
  have hG (n : ι) : MemVectorL2 U (G n) := (hg' n).sub hg
  have hR (n : ι) : MemVectorL2 U (R n) := ((hA n).add (hG n)).add (hB n)
  let c := Real.sqrt (volume U).toReal⁻¹
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hN {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
      N f = c * ‖toHilbertVectorL2OfVecField hf‖ := by
    unfold N volumeAverage
    rw [integral_vecDot_self hf, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have he (n : ι) : ‖(w n).toH1Function.gradToHilbertVectorL2‖ ≤
      j * ‖toHilbertVectorL2OfVecField (hR n)‖ := by
    let D := (w n).toH1Function.gradToHilbertVectorL2
    let V := (w n).toH1Function.grad
    let F := fun x ↦ matVecMul (b n x) (V x)
    have hV : MemVectorL2 U V := (w n).toH1Function.grad_memVectorL2
    have hF : MemVectorL2 U F := memVectorL2_coeffFlux (hb n).1 hV
    have hgrad (x : Vec d) : (u' n).grad x = V x + u.grad x + (ψ n).grad x := by
      have hh := congrArg (fun z : H1Function U ↦ z.grad x) (hw n)
      change V x = (u' n - u - ψ n).grad x at hh
      simp only [H1Function.sub_grad] at hh
      rw [hh]
      abel
    have hpoint (x : Vec d) : F x + R n x =
        matVecMul (b n x) ((u' n).grad x) + g' n x -
          (matVecMul (a x) (u.grad x) + g x) := by
      change matVecMul (b n x) (V x) + (matVecMul (b n x - a x) (u.grad x) +
        (g' n x - g x) + matVecMul (b n x) ((ψ n).grad x)) = _
      rw [hgrad, sub_matVecMul, matVecMul_add, matVecMul_add]
      abel
    have hpair (f : Vec d → Vec d) (hf : MemVectorL2 U f) :
        Integrable (fun x ↦ vecDot (f x) (V x)) (volumeMeasureOn U) :=
      integrableOn_vecDot_of_memVectorL2 hf hV
    have hsum : (∫ x in U, vecDot (F x) (V x)) + ∫ x in U, vecDot (R n x) (V x) = 0 := by
      rw [← integral_add (hpair _ hF) (hpair _ (hR n))]
      have hfun : (fun x ↦ vecDot (F x) (V x) + vecDot (R n x) (V x)) =
          fun x ↦ (vecDot (matVecMul (b n x) ((u' n).grad x)) (V x) +
            vecDot (g' n x) (V x)) -
            (vecDot (matVecMul (a x) (u.grad x)) (V x) + vecDot (g x) (V x)) := by
        funext x
        rw [← vecDot_add_left, hpoint, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left,
          vecDot_add_left, vecDot_add_left, sub_eq_add_neg]
      rw [hfun]
      have h₁ := hpair _ (memVectorL2_coeffFlux (hb n).1 (u' n).grad_memVectorL2)
      have h₂ := hpair _ (hg' n)
      have h₃ := hpair _ (memVectorL2_coeffFlux ha.1 u.grad_memVectorL2)
      have h₄ := hpair _ hg
      have h₁₂ : Integrable (fun x ↦ vecDot (matVecMul (b n x) ((u' n).grad x)) (V x) +
          vecDot (g' n x) (V x)) (volumeMeasureOn U) := h₁.add h₂
      have h₃₄ : Integrable (fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (V x) +
          vecDot (g x) (V x)) (volumeMeasureOn U) := h₃.add h₄
      rw [integral_sub h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄]
      change (∫ x in U, vecDot (matVecMul (b n x) ((u' n).grad x)) ((w n).toH1Function.grad x)) +
        (∫ x in U, vecDot (g' n x) ((w n).toH1Function.grad x)) -
        ((∫ x in U, vecDot (matVecMul (a x) (u.grad x)) ((w n).toH1Function.grad x)) +
          ∫ x in U, vecDot (g x) ((w n).toH1Function.grad x)) = 0
      rw [hu' n (w n), hu (w n)]
      ring
    let Y := toHilbertVectorL2OfVecField (hR n)
    let T := toHilbertVectorL2OfVecField hF
    have hco : j⁻¹ * ‖D‖ ^ 2 ≤ ⟪T, D⟫ := by
      change j⁻¹ * ‖toHilbertVectorL2OfVecField hV‖ ^ 2 ≤
        ⟪toHilbertVectorL2OfVecField hF, toHilbertVectorL2OfVecField hV⟫
      rw [← integral_vecDot_self hV, inner_toHilbertVectorL2OfVecField_eq_integral hF hV,
        ← integral_const_mul]
      apply integral_mono_ae ((hpair _ hV).const_mul _) (hpair _ hF)
      filter_upwards [hbEll n] with x hx
      rw [vecDot_comm (F x)]
      exact hx (V x)
    have htest : ⟪T, D⟫ = -⟪Y, D⟫ := by
      change ⟪toHilbertVectorL2OfVecField hF, toHilbertVectorL2OfVecField hV⟫ =
        -⟪toHilbertVectorL2OfVecField (hR n), toHilbertVectorL2OfVecField hV⟫
      rw [inner_toHilbertVectorL2OfVecField_eq_integral hF hV,
        inner_toHilbertVectorL2OfVecField_eq_integral (hR n) hV]
      linarith only [hsum]
    have hmul := hco.trans (htest.le.trans ((neg_le_abs _).trans (abs_real_inner_le_norm Y D)))
    have hj0 : 0 < j := lt_of_lt_of_le zero_lt_one hj
    have h' : j⁻¹ * ‖D‖ ≤ ‖Y‖ := by
      rcases (norm_nonneg D).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      · apply le_of_mul_le_mul_right _ h0
        rwa [mul_assoc, ← pow_two]
    rwa [inv_mul_le_iff₀ hj0] at h'
  have hest (n : ι) : N (w n).toH1Function.grad ≤ j * N (R n) := by
    rw [hN (w n).toH1Function.grad_memVectorL2, hN (hR n), mul_left_comm j c]
    exact mul_le_mul_of_nonneg_left (he n) hc
  refine ⟨fun n ↦ ⟨hR n, hest n⟩, ?_⟩
  intro hab hgg hψ
  have haB (n : ι) : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (b n x - a x)‖ ≤ 2 * j := by
    filter_upwards [hbBound n, haBound] with x hx hy
    change ‖matToHilbertOperator d (b n x - a x)‖ ≤ _
    rw [map_sub, matToHilbertOperator_apply, matToHilbertOperator_apply]
    exact (norm_sub_le _ _).trans (by linarith only [hx, hy])
  have htA : Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField (hA n)‖) l (𝓝 0) :=
    coeffFlux_tendsto_zero ha.1 (fun n ↦ (hb n).1) haB hab u.grad_memVectorL2
  have htG : Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField (hG n)‖) l (𝓝 0) := by
    have h := (hgg.sub (tendsto_const_nhds (x := toHilbertVectorL2OfVecField hg))).norm
    have hEq (n : ι) : toHilbertVectorL2OfVecField (hG n) =
        toHilbertVectorL2OfVecField (hg' n) - toHilbertVectorL2OfVecField hg :=
      toHilbertVectorL2OfVecField_sub (hg' n) hg
    simp_rw [hEq]
    simpa only [sub_self, norm_zero] using h
  have hp : Tendsto (fun n ↦ ‖(ψ n).gradToHilbertVectorL2‖) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hψ
  have htB : Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField (hB n)‖) l (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_toHilbertVectorL2_coeffFlux_le (hb n).1 (hbBound n) (ψ n).grad_memVectorL2)
    change Tendsto (fun n ↦ j * ‖(ψ n).gradToHilbertVectorL2‖) l (𝓝 0)
    simpa only [mul_zero] using hp.const_mul j
  have htR : Tendsto (fun n ↦ ‖toHilbertVectorL2OfVecField (hR n)‖) l (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [zero_add] using (htA.add htG).add htB)
    rw [show toHilbertVectorL2OfVecField (hR n) =
        toHilbertVectorL2OfVecField (hA n) + toHilbertVectorL2OfVecField (hG n) +
          toHilbertVectorL2OfVecField (hB n) from by
          exact (toHilbertVectorL2OfVecField_add ((hA n).add (hG n)) (hB n)).trans
            (congrArg (· + toHilbertVectorL2OfVecField (hB n)) (toHilbertVectorL2OfVecField_add (hA n) (hG n)))]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have htN : Tendsto (fun n ↦ N (R n)) l (𝓝 0) := by
    simp_rw [hN (hR _)]
    simpa only [mul_zero] using htR.const_mul c
  refine ⟨htN, squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) hest ?_⟩
  simpa only [mul_zero] using htN.const_mul j

end

end AZCondensed.Prelim
