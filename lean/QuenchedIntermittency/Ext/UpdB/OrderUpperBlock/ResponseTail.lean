module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Probability.Independence.Basic
import QuenchedIntermittency.Ext.UpdB.OrderResponse.SquareAverage
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseGradient
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Ext.HighOrder.Count.ClippedMoments
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Cov.Gradient
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import Mathlib.Probability.Independence.Integration

/-! # Sub-Gaussian bounds for the responses to several shells

Two reductions for Step 5f(b) of Section 11 (`sections/12-order.tex:233`). The mean square over the
inner cube of a random matrix field has the sub-Gaussian size of its values. The response to
several shells oscillates at most by the sum of the responses to the single shells. The last two
lemmas bound the exponential moments of sums of independent sub-Gaussian variables.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.TwoLevel AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The mean square over a cube of a random field is sub-Gaussian with the uniform bound of the
values of the field. -/
theorem psi2Norm_normalizedL2On_le [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] (x : Vec d) (v : ℤ) {f : Ω × Vec d → ℝ} (hf : Measurable f)
    (hmem : ∀ ω, MemLp (fun y ↦ f (ω, y)) 2 (volume.restrict (cube x v))) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y ∈ cube x v, psi2Norm (fun ω ↦ f (ω, y)) μ ≤ ENNReal.ofReal A) :
    psi2Norm (fun ω ↦ normalizedL2On (cube x v) fun y ↦ f (ω, y)) μ ≤ ENNReal.ofReal A := by
  have hU := compare_cube_domain x v
  have hpos : volume (cube x v) ≠ 0 := (hU.1.isOpen.measure_pos _ hU.2.1).ne'
  have hfin : volume (cube x v) ≠ ⊤ := hU.2.2.1
  have hν : IsProbabilityMeasure ((volume (cube x v))⁻¹ • volume.restrict (cube x v)) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos hfin]⟩
  have hae := Measure.ae_smul_measure (μ := volume.restrict (cube x v))
    (ae_restrict_of_forall_mem hU.1.isOpen.measurableSet h) (volume (cube x v))⁻¹
  refine le_of_eq_of_le (congrArg (fun f ↦ psi2Norm f _) (funext fun ω ↦ ?_))
    (qordPsi2Norm_squareAverage hf
      (fun ω ↦ (hmem ω).integrable_sq.smul_measure (ENNReal.inv_ne_top.2 hpos)) hA hae)
  rw [integral_smul_measure, ENNReal.toReal_inv]
  rfl

/-- The mean square over a cube of a jointly measurable field is measurable. -/
theorem measurable_normalizedL2On {Ω : Type*} [MeasurableSpace Ω] (Q : Set (Vec d))
    {f : Ω × Vec d → ℝ} (hf : Measurable f) :
    Measurable fun ω ↦ normalizedL2On Q fun y ↦ f (ω, y) :=
  ((hf.pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict Q)).measurable.const_mul _ |>.sqrt

/-- The field `σ⁻¹ ∑_{k ∈ I} Ψ_{k,W} - T` is jointly measurable. -/
theorem measurable_gradient_sub [NeZero d] (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ)
    {T : (ℤ → ShellField d) → Mat d} (hT : Measurable T) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦ matrixOperatorNorm
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (p.1 k) p.2 - T p.1) := by
  have hΨ (k : ℤ) (a b : Fin d) : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      oneShellMatrix (cube_isDomain x l) (p.1 k) p.2 a b :=
    (measurable_uncurry_oneShellMatrix_apply (cube_isDomain x l) a b).comp
      (g := fun p : Vec d × ShellField d ↦ oneShellMatrix (cube_isDomain x l) p.2 p.1 a b)
      (f := fun p : (ℤ → ShellField d) × Vec d ↦ (p.2, p.1 k))
      (measurable_snd.prodMk ((ShellField.measurable_shellCoordinate k).comp measurable_fst))
  have hTe (a b : Fin d) : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ T p.1 a b :=
    ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.continuous.measurable.comp hT).comp
      measurable_fst
  have he (a b : Fin d) : Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (p.1 k) p.2 - T p.1) a b := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact ((Finset.measurable_fun_sum I fun k _ ↦ hΨ k a b).const_mul _).sub (hTe a b)
  exact ShellField.continuous_matrixOperatorNorm.measurable.comp
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ he a b)

/-- The mean square over `x + □_v` of `σ⁻¹ ∑_{k ∈ I} Ψ_{k,W} - T` is sub-Gaussian with the uniform
bound of its values. -/
theorem psi2Norm_meanSquare_gradient_le [NeZero d] (M : ABKModel d) (σ : ℝ) (x : Vec d) {l v : ℤ}
    (hvl : v ≤ l) (I : Finset ℤ) {T : (ℤ → ShellField d) → Mat d} (hT : Measurable T) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ y ∈ cube x v, psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y - T ω)) M.P.toMeasure ≤
        ENNReal.ofReal A) :
    psi2Norm (fun ω : ℤ → ShellField d ↦ normalizedL2On (cube x v) fun y ↦ matrixOperatorNorm
      (σ⁻¹ • ∑ k ∈ I, oneShellMatrix (cube_isDomain x l) (ω k) y - T ω)) M.P.toMeasure ≤
        ENNReal.ofReal A :=
  psi2Norm_normalizedL2On_le x v (measurable_gradient_sub σ x l I hT)
    (fun ω ↦ (memLp_gradientMatrix_sub σ x l I ω (T ω)).mono_measure
      (Measure.restrict_mono_set _ (compare_cube_mono x hvl))) hA h

private theorem oscillation_const_mul (c : ℝ) (Q : Set (Vec d)) (l : ℤ) (f : Vec d → ℝ) :
    cubeOscillation Q l (fun y ↦ c * f y) = |c| * cubeOscillation Q l f := by
  have h := twoLevel_cubeOscillation_smul c Q l f
  rwa [← ENNReal.ofReal_mul (abs_nonneg c), ENNReal.ofReal_eq_ofReal_iff (oscillation_nonneg _ _ _)
    (mul_nonneg (abs_nonneg c) (oscillation_nonneg _ _ _))] at h

private theorem oscillation_sum_le {ι : Type*} (I : Finset ι) (x : Vec d) (l : ℤ)
    (f : ι → Vec d → ℝ) (hf : ∀ k ∈ I, MemLp (f k) 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l (fun y ↦ ∑ k ∈ I, f k y) ≤
      ∑ k ∈ I, cubeOscillation (cube x l) l (f k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [cubeOscillation, volumeAverage, normalizedL2On]
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    have hI : ∀ k ∈ I, MemLp (f k) 2 (volume.restrict (cube x l)) :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact (oscillation_add_le (hf a (Finset.mem_insert_self a I)) (memLp_finsetSum I hI)).trans
      (add_le_add_right (ih hI) _)

/-- The response to several shells oscillates at most by the sum of the single responses. -/
theorem shellResponse_oscillation_le_sum [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (l : ℤ)
    (I : Finset ℤ) (ω : ℤ → ShellField d) (i : Fin d) :
    cubeOscillation (cube x l) l (shellResponse σ x l I ω i).toH1Function.toFun ≤
      σ⁻¹ * ∑ k ∈ I, cubeOscillation (cube x l) l
        (shellResponse 1 x l {k} ω i).toH1Function.toFun := by
  obtain ⟨C, -, hP⟩ := OrderTiltEvent.exists_cubeOscillation_le_grad d
  let w (k : ℤ) := shellResponse 1 x l {k} ω i
  let ψ := shellResponse σ x l I ω i
  obtain ⟨Z, hZ, hZg⟩ := exists_zeroTrace_combination I (fun _ ↦ σ⁻¹) w
  let D : H10Function (cube x l) := ψ + (-1 : ℝ) • Z
  have hgrad : ∀ᵐ y ∂volume.restrict (cube x l), D.toH1Function.grad y = 0 := by
    filter_upwards [shellResponse_grad_ae σ x l I ω i,
      (ae_ball_iff I.countable_toSet).2 fun k _ ↦ shellResponse_grad_ae 1 x l {k} ω i] with y h₁ h₂
    change ψ.toH1Function.grad y + (-1 : ℝ) • Z.toH1Function.grad y = 0
    rw [h₁, hZg, ← Finset.smul_sum, Finset.sum_congr rfl h₂, neg_one_smul, ← sub_eq_add_neg,
      sub_eq_zero]
    simp only [Finset.sum_singleton, inv_one, one_smul]
    change Matrix.mulVec _ _ = _
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    rfl
  have hD : cubeOscillation (cube x l) l D.toH1Function.toFun ≤ 0 := by
    refine (hP x l D.toH1Function).trans_eq ?_
    have h₀ : ∫ y in cube x l, vecNorm (D.toH1Function.grad y) ^ 2 = 0 :=
      integral_eq_zero_of_ae (hgrad.mono fun y hy ↦ by simp [hy, vecNorm])
    rw [normalizedL2On, volumeAverage, h₀, mul_zero, Real.sqrt_zero, mul_zero]
  have e : ψ.toH1Function.toFun = fun y ↦ D.toH1Function.toFun y + Z.toH1Function.toFun y := by
    funext y
    change _ = ψ.toH1Function.toFun y + (-1 : ℝ) * Z.toH1Function.toFun y + _
    ring
  have eZ : Z.toH1Function.toFun = fun y ↦ ∑ k ∈ I, σ⁻¹ * (w k).toH1Function.toFun y := funext hZ
  have hsum : cubeOscillation (cube x l) l Z.toH1Function.toFun ≤
      σ⁻¹ * ∑ k ∈ I, cubeOscillation (cube x l) l (w k).toH1Function.toFun := by
    rw [eZ, Finset.mul_sum]
    refine (oscillation_sum_le I x l (fun k y ↦ σ⁻¹ * (w k).toH1Function.toFun y)
      fun k _ ↦ (w k).toH1Function.memL2.const_mul _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [oscillation_const_mul, abs_of_pos (inv_pos.2 hσ)]
  change cubeOscillation _ _ ψ.toH1Function.toFun ≤ _
  rw [e]
  refine (oscillation_add_le D.toH1Function.memL2 Z.toH1Function.memL2).trans ?_
  linarith only [hD, hsum]

/-- A rescaled finite sum of sub-Gaussian variables. -/
theorem psi2Norm_inv_mul_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ S : ℝ} (hσ : 0 < σ) (I : Finset ℤ) {X : ℤ → Ω → ℝ} {a : ℤ → ℝ}
    (hX : ∀ k ∈ I, AEStronglyMeasurable (X k) μ) (ha : ∀ k ∈ I, 0 ≤ a k)
    (h : ∀ k ∈ I, psi2Norm (X k) μ ≤ ENNReal.ofReal (a k)) (hS : σ⁻¹ * ∑ k ∈ I, a k ≤ S) :
    psi2Norm (fun ω ↦ σ⁻¹ * ∑ k ∈ I, X k ω) μ ≤ ENNReal.ofReal S := by
  have h₁ := (psi2Norm_sum_le I hX).trans (Finset.sum_le_sum h)
  rw [← ENNReal.ofReal_sum_of_nonneg ha] at h₁
  refine (psi2Norm_const_smul σ⁻¹ fun ω ↦ ∑ k ∈ I, X k ω).trans_le ?_
  refine (mul_le_mul_right h₁ _).trans ?_
  rw [abs_of_pos (inv_pos.2 hσ), ← ENNReal.ofReal_mul (inv_pos.2 hσ).le]
  exact ENNReal.ofReal_le_ofReal hS

/-- The exponential moments of a sub-Gaussian variable, sharp for small `t`. -/
theorem lintegral_exp_mul_le_of_psi2Norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (6 * (t * b + (t * b) ^ 2))) := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, psi2Norm_eq_zero_iff hX.aestronglyMeasurable] at h
    rw [lintegral_congr_ae (h.mono fun ω hω ↦ by rw [hω])]
    simp
  have h₁ := lintegral_exp_sq_le_two_of_le hX.aestronglyMeasurable hb h
  simp only [Real.norm_eq_abs, sq_abs, ← div_pow] at h₁
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_)
    (clipped_bulk_moment (j := 2) (hX.div_const b) (mul_nonneg ht hb.le) (.inl rfl) h₁)
  rw [mul_assoc, mul_div_cancel₀ _ hb.ne']

/-- The exponential moments of a sum of independent sub-Gaussian variables, not centred. -/
theorem lintegral_exp_sum_le_of_psi2Norm {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (hX : ∀ k, Measurable (X k))
    {b : ι → ℝ} (hb : ∀ k, 0 ≤ b k) (h : ∀ k, psi2Norm (X k) μ ≤ ENNReal.ofReal (b k))
    (F : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ k ∈ F, X k ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (6 * (t * ∑ k ∈ F, b k + t ^ 2 * ∑ k ∈ F, b k ^ 2))) := by
  have hprod (ω : Ω) : ENNReal.ofReal (Real.exp (t * ∑ k ∈ F, X k ω)) =
      ∏ k ∈ F, ENNReal.ofReal (Real.exp (t * X k ω)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp only [hprod]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun F _
    (hind.comp (fun _ y ↦ ENNReal.ofReal (Real.exp (t * y))) fun _ ↦ by fun_prop)
    fun k ↦ ((hX k).const_mul t).exp.ennreal_ofReal).trans_le ?_
  refine (Finset.prod_le_prod fun k _ ↦
    lintegral_exp_mul_le_of_psi2Norm (hX k) (hb k) ht (h k)).trans_eq ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [mul_pow, ← Finset.mul_sum]

end QuenchedIntermittency.OrderBlock
