module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Frozen.eq_solution_iff
public import Homogenization.Ambient.CoefficientFieldHilbert
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Stability of the Dirichlet gradient under uniform coefficient convergence

The energy estimate for a zero-trace correction with an `L²` forcing; the difference of two
solutions with the same data is such a correction, so the gradient depends continuously on the
field in `L²`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open scoped Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private theorem memLp_dirichletFlux {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U))
    (F : HilbertVectorL2 U) :
    MemLp (fun x ↦ HilbertVec.applyMat (a x) (F x)) 2 (volumeMeasureOn U) := by
  have ha' : MemLp a ⊤ (volumeMeasureOn U) :=
    MemLp.of_eval fun i ↦ MemLp.of_eval (ha i)
  let A : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    matToHilbertOperator d
  have hm := A.continuous.comp_aestronglyMeasurable ha'.aestronglyMeasurable
  let eval : (HilbertVec d →L[ℝ] HilbertVec d) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    (ContinuousLinearMap.apply ℝ (HilbertVec d)).flip
  refine MemLp.of_le_mul (c := ‖A‖ * lpNorm a ⊤ (volumeMeasureOn U)) (Lp.memLp F)
    (ContinuousLinearMap.aestronglyMeasurable_comp₂ (L := eval) hm (Lp.aestronglyMeasurable F)) ?_
  filter_upwards [ae_le_lpNorm_exponent_top ha'] with x hx
  calc
    ‖A (a x) (F x)‖ ≤ ‖A (a x)‖ * ‖F x‖ := (A (a x)).le_opNorm _
    _ ≤ (‖A‖ * lpNorm a ⊤ (volumeMeasureOn U)) * ‖F x‖ :=
      mul_le_mul_of_nonneg_right
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg A))) (norm_nonneg _)

private def dirichletFlux {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U))
    (F : HilbertVectorL2 U) : HilbertVectorL2 U :=
  (memLp_dirichletFlux ha F).toLp _

private theorem dirichletFlux_ae {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U))
    (F : HilbertVectorL2 U) :
    dirichletFlux ha F =ᵐ[volumeMeasureOn U] fun x ↦ HilbertVec.applyMat (a x) (F x) :=
  (memLp_dirichletFlux ha F).coeFn_toLp

private theorem dirichletFlux_inner {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) (F : HilbertVectorL2 U)
    (v : ZeroTraceSobolev U) :
    ⟪dirichletFlux ha F, ZeroTraceSobolev.gradient v⟫ = ∫ x in U,
      vecDot (matVecMul (a x) (F x).toVec)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dirichletFlux_ae ha F,
    coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with x hx hv
  rw [hx, hv, HilbertVec.applyMat_apply, HilbertVec.inner_def, HilbertVec.toVec_ofVec]

private theorem dirichletFlux_inner_of_weakSolution
    [IsFiniteMeasure (volumeMeasureOn U)] {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {ξ : Vec d} {g : VectorL2 U}
    {w : ZeroTraceSobolev U} (hw : IsWeakSolution U a ξ g w) (v : ZeroTraceSobolev U) :
    ⟪dirichletFlux ha.1
        (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient w),
      ZeroTraceSobolev.gradient v⟫ =
        -∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x) := by
  let X : HilbertVectorL2 U := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ)
  let D := ZeroTraceSobolev.gradient (U := U)
  rw [← hw v, dirichletFlux_inner]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add X (D w),
    Lp.coeFn_const (p := 2) (μ := volumeMeasureOn U) (HilbertVec.ofVec ξ),
    coeFn_hilbertVectorL2ToVectorL2 (D w)] with x hadd hξ hwx
  change (X + D w) x = X x + (D w) x at hadd
  rw [hadd, show X x = HilbertVec.ofVec ξ from hξ, hwx]
  rfl

/-- **Energy estimate**: a zero-trace correction `z` forced by `F ∈ L²`, for a field with
ellipticity constant `λ`, satisfies `‖∇z‖ ≤ ‖F‖ / λ`. -/
theorem norm_gradient_le_of_weakSolution [IsFiniteMeasure (volumeMeasureOn U)]
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    {F : HilbertVectorL2 U} {z : ZeroTraceSobolev U}
    (hz : IsWeakSolution U a 0 (hilbertVectorL2ToVectorL2 F) z) :
    ‖ZeroTraceSobolev.gradient z‖ ≤ ‖F‖ / lam := by
  set H := ZeroTraceSobolev.gradient z with hH
  have henergy : lam * ‖H‖ ^ 2 ≤ ⟪dirichletFlux ha.1 H, H⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_mono_ae ((L2.integrable_inner H H).const_mul lam) (L2.integrable_inner _ _)
    filter_upwards [dirichletFlux_ae ha.1 H, hell] with x hx he
    rw [hx, HilbertVec.applyMat_apply, HilbertVec.inner_def, HilbertVec.inner_def,
      HilbertVec.toVec_ofVec, vecDot_comm (matVecMul (a x) _)]
    exact he (H x).toVec
  have hweak : ⟪dirichletFlux ha.1 H, H⟫ = -⟪F, H⟫ := by
    have h := dirichletFlux_inner_of_weakSolution ha hz z
    have h0 : Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec (0 : Vec d)) = 0 := by
      rw [show HilbertVec.ofVec (0 : Vec d) = 0 from map_zero (HilbertVec.ofVecL d), map_zero]
    rw [h0, zero_add, ← hH] at h
    rw [h, L2.inner_def]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 F, coeFn_hilbertVectorL2ToVectorL2 H]
      with x hF hx
    rw [hF, hx, HilbertVec.inner_def]
  have hprod : lam * ‖H‖ * ‖H‖ ≤ ‖F‖ * ‖H‖ := by
    rw [mul_assoc, ← pow_two]
    exact henergy.trans (hweak.le.trans ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)))
  rw [le_div_iff₀' hlam]
  rcases (norm_nonneg H).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right hprod h

/-- Energy stability for two weak Dirichlet solutions with the same slope and forcing.
The coefficient discrepancy is measured in the Euclidean operator norm. -/
theorem norm_gradient_sub_le_of_weakSolution [IsFiniteMeasure (volumeMeasureOn U)]
    {a b : CoeffField d} (ha : IsUniformlyElliptic U a) (hb : IsUniformlyElliptic U b)
    {lam : ℝ} {δ : ℝ≥0} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
    (hab : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x - b x)‖ ≤ δ)
    {ξ : Vec d} {g : VectorL2 U} {w v : ZeroTraceSobolev U}
    (hw : IsWeakSolution U a ξ g w) (hv : IsWeakSolution U b ξ g v) :
    ‖ZeroTraceSobolev.gradient w - ZeroTraceSobolev.gradient v‖ ≤
      ((δ : ℝ) / lam) *
        ‖Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient v‖ := by
  let D := ZeroTraceSobolev.gradient (U := U)
  let X : HilbertVectorL2 U := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ)
  let B := X + D v
  have he : ∀ i j, MemLp (fun x ↦ (a x - b x) i j) ⊤ (volume.restrict U) := fun i j ↦
    (ha.1 i j).sub (hb.1 i j)
  let F := dirichletFlux he B
  have hF : F = dirichletFlux ha.1 B - dirichletFlux hb.1 B := by
    apply Lp.ext
    filter_upwards [dirichletFlux_ae he B, dirichletFlux_ae ha.1 B, dirichletFlux_ae hb.1 B,
      Lp.coeFn_sub (dirichletFlux ha.1 B) (dirichletFlux hb.1 B)] with x h1 h2 h3 h4
    change F x = _ at h1
    rw [h1, h4, Pi.sub_apply, h2, h3]
    change matToHilbertOperator d (a x - b x) (B x) =
      matToHilbertOperator d (a x) (B x) - matToHilbertOperator d (b x) (B x)
    rw [map_sub, sub_apply]
  have hlinear : dirichletFlux ha.1 (D w - D v) =
      dirichletFlux ha.1 (X + D w) - dirichletFlux ha.1 B := by
    apply Lp.ext
    filter_upwards [dirichletFlux_ae ha.1 (D w - D v), dirichletFlux_ae ha.1 (X + D w),
      dirichletFlux_ae ha.1 B,
      Lp.coeFn_sub (dirichletFlux ha.1 (X + D w)) (dirichletFlux ha.1 B),
      Lp.coeFn_sub (D w) (D v), Lp.coeFn_add X (D w), Lp.coeFn_add X (D v)]
      with x hH hFw hFv hsub hd hw' hv'
    change B x = X x + D v x at hv'
    change (X + D w) x = X x + D w x at hw'
    change (D w - D v) x = D w x - D v x at hd
    rw [hH, hsub, Pi.sub_apply, hFw, hFv, hd, hw', hv', ← map_sub, add_sub_add_left_eq_sub]
  have hz : IsWeakSolution U a 0 (hilbertVectorL2ToVectorL2 F) (w - v) := by
    intro φ
    have h0 : Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec (0 : Vec d)) = 0 := by
      rw [show HilbertVec.ofVec (0 : Vec d) = 0 from map_zero (HilbertVec.ofVecL d), map_zero]
    have hl : (∫ x in U, vecDot (matVecMul (a x)
          (0 + hilbertVectorL2ToVectorL2 (D (w - v)) x)) (hilbertVectorL2ToVectorL2 (D φ) x)) =
        ⟪dirichletFlux ha.1 (D w - D v), D φ⟫ := by
      rw [← map_sub D, dirichletFlux_inner]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (D (w - v))] with x hx
      rw [zero_add, hx]
    have hr : (∫ x in U, vecDot (hilbertVectorL2ToVectorL2 F x)
          (hilbertVectorL2ToVectorL2 (D φ) x)) = ⟪F, D φ⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 F,
        coeFn_hilbertVectorL2ToVectorL2 (D φ)] with x h1 h2
      rw [h1, h2, HilbertVec.inner_def]
    rw [hl, hr, hlinear, hF, inner_sub_left, inner_sub_left,
      dirichletFlux_inner_of_weakSolution ha hw φ,
      ← dirichletFlux_inner_of_weakSolution hb hv φ, neg_sub]
  have hbound : ‖F‖ ≤ (δ : ℝ) * ‖B‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [dirichletFlux_ae he B, hab] with x hx h
    change F x = _ at hx
    rw [hx]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← map_sub]
  exact (norm_gradient_le_of_weakSolution ha hlam hell hz).trans
    ((div_le_div_of_nonneg_right hbound hlam.le).trans_eq (mul_div_right_comm _ _ _))

/-- The zero-trace gradient converges in `L²` under uniform convergence of the fields
on the domain, with a common positive lower ellipticity bound. -/
theorem tendsto_solutionZeroTrace_gradient [NeZero d] {ι : Type*} {l : Filter ι}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : ι → CoeffField d}
    {b : CoeffField d} (ha : ∀ i, IsUniformlyElliptic U (a i)) (hb : IsUniformlyElliptic U b)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ i, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a i x) ζ))
    (h : TendstoUniformlyOn a b l U) (ξ : Vec d) (g : VectorL2 U) :
    Tendsto (fun i ↦ ZeroTraceSobolev.gradient (solutionZeroTrace U hU (a i) (ha i) ξ g)) l
      (𝓝 (ZeroTraceSobolev.gradient (solutionZeroTrace U hU b hb ξ g))) := by
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  let v := solutionZeroTrace U hU b hb ξ g
  let B : HilbertVectorL2 U :=
    Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient v
  let A : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    matToHilbertOperator d
  have hu := A.uniformContinuous.comp_tendstoUniformlyOn h
  have hv := (eq_solution_iff U hU b hb ξ g v).1 rfl
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ≥0 := ⟨ε * lam / (‖B‖ + 1), by positivity⟩
  have hδ : 0 < (δ : ℝ) := div_pos (mul_pos hε hlam) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with i hi
  have hbound : ∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (a i x - b x)‖ ≤ δ := by
    refine ae_restrict_of_forall_mem hU.1.measurableSet fun x hx ↦ ?_
    have hm := A.map_sub (a i x) (b x)
    calc
      ‖HilbertVec.applyMat (a i x - b x)‖ = ‖A (a i x) - A (b x)‖ := congrArg norm hm
      _ = dist (A (b x)) (A (a i x)) := by rw [dist_comm, dist_eq_norm]
      _ ≤ δ := (hi x hx).le
  let w := solutionZeroTrace U hU (a i) (ha i) ξ g
  have hw := (eq_solution_iff U hU (a i) (ha i) ξ g w).1 rfl
  rw [dist_eq_norm]
  refine (norm_gradient_sub_le_of_weakSolution (ha i) hb hlam (hell i) hbound hw hv).trans_lt ?_
  change ε * lam / (‖B‖ + 1) / lam * ‖B‖ < ε
  calc
    _ = ε * ‖B‖ / (‖B‖ + 1) := by field_simp
    _ < ε := (div_lt_iff₀ (by positivity)).2 (by linarith only [hε])

end
end AnomalousScaling
