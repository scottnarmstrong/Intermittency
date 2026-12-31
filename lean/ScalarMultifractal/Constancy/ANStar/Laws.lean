module

public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import ScalarMultifractal.Constancy.ANStar.Defs
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Exports.ShellPolish
import QuenchedIntermittency.Flat.AN.Atomless.Sum
import QuenchedIntermittency.Flat.AN.Gaussian.Add
import QuenchedIntermittency.Flat.AN.Gaussian.Functional
import QuenchedIntermittency.Flat.AN.Gaussian.Scaled
import QuenchedIntermittency.Flat.AN.Gaussian.Sum
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Analytic.Real.Line
import QuenchedIntermittency.Flat.Atomless.Null
import QuenchedIntermittency.Separation.CameronMartin.Shift
import ScalarMultifractal.Constancy.ANStar.Gaussian
import ScalarMultifractal.Constancy.ANStar.Shells
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Three classes of laws with the properties (AN) and (AN*) (Proposition 10.6(a))

Source: `sections/10-typical.tex:115,121`: centred Gaussian shells, Gaussian shells with an independent
summand whose support is in the Gaussian one, and shells `Σ W_i F_i` with deterministic locally finite
frames and independent atomless weights. The criterion of `ANStar/Shells.lean` reduces the claims to one
shell. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Function Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat
open scoped Pointwise

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem gaussian_scaledShell (M : ABKModel d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {g : Ω' → ShellField d} (hg : Measurable g)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P') (n : ℕ) :
    IsGaussian (P'.map fun ω' ↦ scaledShell M n (g ω')) ∧
      ∫ x, x ∂(P'.map fun ω' ↦ scaledShell M n (g ω')) = 0 := by
  have hgn : Measurable fun ω' ↦ scaledShell M n (g ω') := (measurable_scaledShell M n).comp hg
  have := (Measure.isProbabilityMeasure_map_iff hgn.aemeasurable).2 ‹IsProbabilityMeasure P'›
  refine qianG_isGaussian_of_cgauss _ fun ℓ ↦ ?_
  obtain ⟨v, hv⟩ := qianG_functional_cgauss ((ShellField.measurable_triadicScale _ _).comp hg)
    (qianG_gaussian_triadicScale hG M.gamma (-(n : ℤ))) ℓ
  exact ⟨v, (Measure.map_map ℓ.continuous.measurable hgn).trans hv⟩

/-- A centred Gaussian field plus an independent field whose rescalings are in the support of those of the
Gaussian field. -/
private theorem of_gaussian_add (M : ABKModel d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {j g r : Ω' → ShellField d} (hj : Measurable j) (hg : Measurable g)
    (hr : Measurable r) (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hsum : ∀ ω' x, (j ω').val.1 x = (g ω').val.1 x + (r ω').val.1 x) (hindep : IndepFun g r P')
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P')
    (hsupp : ∀ n, ∀ᵐ ω' ∂P', scaledShell M n (r ω') ∈ (P'.map fun ω' ↦ scaledShell M n (g ω')).support) :
    HasPropertyAN M ∧ HasPropertyANStar M := by
  have hgn (n : ℕ) : Measurable fun ω' ↦ scaledShell M n (g ω') := (measurable_scaledShell M n).comp hg
  have hrn (n : ℕ) : Measurable fun ω' ↦ scaledShell M n (r ω') := (measurable_scaledShell M n).comp hr
  have hadd (n : ℕ) (ω' : Ω') : scaledShell M n (j ω') = scaledShell M n (g ω') + scaledShell M n (r ω') :=
    qianG_restrictShell_triadicScale_add _ _ _ _ _ (hsum ω')
  let α (n : ℕ) : Measure (SkewC2 d) := P'.map fun ω' ↦ scaledShell M n (g ω')
  have hα (n : ℕ) : IsGaussian (α n) ∧ ∫ x, x ∂α n = 0 := gaussian_scaledShell M hg hG n
  have h0 (n : ℕ) : (0 : SkewC2 d) ∈ (α n).support := by
    have := (hα n).1
    exact qianG_zero_mem_support _ (hα n).2
  refine hasPropertyAN_and_ANStar M hj hlaw (S := fun n ↦ (α n).support + (α n).support)
    (fun n ↦ ⟨0, h0 n, 0, h0 n, add_zero 0⟩) (fun n ↦ ?_) fun n f hf ⟨b, ⟨x, hx, y, hy, hxy⟩, hb⟩ ↦ ?_
  · filter_upwards [hsupp n, ae_of_ae_map (hgn n).aemeasurable (Measure.support_mem_ae (μ := α n))]
      with ω' h₁ h₂
    exact hadd n ω' ▸ add_mem_add h₂ h₁
  · have := (hα n).1
    have hm : MeasurableSet {p : SkewC2 d × SkewC2 d | f (p.1 + p.2) ≠ 0} :=
      (isOpen_ne_fun ((qianalytic_continuous hf).comp continuous_add) continuous_const).measurableSet
    have hp := (indepFun_iff_map_prod_eq_prod_map_map (hrn n).aemeasurable (hgn n).aemeasurable).1
      (hindep.symm.comp (measurable_scaledShell M n) (measurable_scaledShell M n))
    have key : ∀ᵐ p ∂P'.map fun ω' ↦ (scaledShell M n (r ω'), scaledShell M n (g ω')), f (p.1 + p.2) ≠ 0 := by
      rw [hp, Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [(ae_map_iff (hrn n).aemeasurable Measure.isClosed_support.measurableSet).2 (hsupp n)]
        with _ hω'
      refine ae_add_ne_zero_of_gaussian (hα n).2 (qianalytic_continuous hf) (qianalytic_line hf) hx hy ?_
        (by rwa [show x + y = b from hxy])
      have h := qianG_support_map (f := fun v : SkewC2 d ↦ -v) continuous_neg measurable_neg hω'
      rwa [qianG_map_neg (α n) (hα n).2] at h
    filter_upwards [ae_of_ae_map ((hrn n).prodMk (hgn n)).aemeasurable key] with ω' hω'
    rwa [hadd, add_comm]

/-- **Centred Gaussian shells** (*Quenched intermittency*, Proposition 3.6(a)) have the properties (AN) and
(AN*). -/
theorem ANStar_of_gaussian (M : ABKModel d)
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦ (ω 0).val.1 t.1 t.2.1 t.2.2)
      M.P.toMeasure) : HasPropertyAN M ∧ HasPropertyANStar M := by
  have hz (x : Vec d) : (ShellField.zero d).val.1 x = 0 := rfl
  have hz' (n : ℕ) : scaledShell M n (ShellField.zero d) = 0 :=
    left_eq_add.1 (qianG_restrictShell_triadicScale_add M.gamma (-(n : ℤ)) (ShellField.zero d)
      (ShellField.zero d) (ShellField.zero d) fun x ↦ by simp [hz])
  have h0 : Measurable fun ω : ℤ → ShellField d ↦ ω 0 := measurable_pi_apply 0
  refine of_gaussian_add M (P' := M.P.toMeasure) (j := fun ω ↦ ω 0) (g := fun ω ↦ ω 0)
    (r := fun _ ↦ ShellField.zero d) h0 h0 measurable_const rfl (fun ω x ↦ by simp [hz])
    (indepFun_const_right _ _) hG fun n ↦ .of_forall fun ω ↦ ?_
  rw [hz' n]
  obtain ⟨_, hμ⟩ := gaussian_scaledShell M h0 hG n
  exact qianG_zero_mem_support _ hμ

/-- **Gaussian shells with an independent summand** (*Quenched intermittency*, Proposition 3.6(b)) have the
properties (AN) and (AN*). -/
theorem ANStar_of_gaussian_add (M : ABKModel d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {j g r : Ω' → ShellField d} (hj : Measurable j) (hg : Measurable g)
    (hr : Measurable r) (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hsum : ∀ ω' x, (j ω').val.1 x = (g ω').val.1 x + (r ω').val.1 x) (hindep : IndepFun g r P')
    (hG : IsCentredGaussianProcess
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P')
    (hsupp : (P'.map r).support ⊆ (P'.map g).support) : HasPropertyAN M ∧ HasPropertyANStar M := by
  refine of_gaussian_add M hj hg hr hlaw hsum hindep hG fun n ↦ ?_
  filter_upwards [ae_of_ae_map hr.aemeasurable (Measure.support_mem_ae (μ := P'.map r))] with ω' hω'
  rw [show (fun ω' ↦ scaledShell M n (g ω')) = scaledShell M n ∘ g from rfl,
    ← Measure.map_map (measurable_scaledShell M n) hg]
  exact qianG_support_map (qibanach_continuous_restrictShell.comp (ShellField.continuous_triadicScale _ _))
    (measurable_scaledShell M n) (hsupp hω')

/-- **Random combinations of deterministic frames.** If `j_0 = Σ_i W_i F_i` with a countable locally
finite family `(F_i)` of shells and independent real weights without atoms, the law has the properties
(AN) and (AN*). -/
theorem ANStar_of_frames (M : ABKModel d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {I : Type*} {W : I → Ω' → ℝ} {F : I → ShellField d}
    {j : Ω' → ShellField d} (hW : ∀ i, Measurable (W i)) (hj : Measurable j)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hfin : ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i).val.1 x ≠ 0}.Finite)
    (hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').val.1 x = ∑' i, W i ω' • (F i).val.1 x)
    (hindep : iIndepFun W P') (hatom : ∀ i, NullSingletonClass (P'.map (W i))) :
    HasPropertyAN M ∧ HasPropertyANStar M := by
  classical
  -- the finitely many frames which enter the shell of scale `3^{-n}`
  let A (n : ℕ) : Finset I := (hfin |((3 : ℝ) ^ (-(n : ℤ)))⁻¹|).toFinset
  let T (n : ℕ) (w : I → ℝ) : SkewC2 d := ∑ i ∈ A n, w i • scaledShell M n (F i)
  have hT (n : ℕ) : ∀ᵐ ω' ∂P', scaledShell M n (j ω') = T n fun i ↦ W i ω' := by
    filter_upwards [hsum] with ω' hω'
    refine qiatomless_restrictShell_sum (A n) (fun i ↦ W i ω') _ _ fun x hx ↦ ?_
    have hx' : ‖((3 : ℝ) ^ (-(n : ℤ)))⁻¹ • x‖ ≤ |((3 : ℝ) ^ (-(n : ℤ)))⁻¹| := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hx).le
    have hs := hω' (((3 : ℝ) ^ (-(n : ℤ)))⁻¹ • x)
    simp only [ShellField.triadicScale_apply]
    rw [show j ω' _ = _ from hs, ← tsum_const_smul'', tsum_eq_sum (s := A n)]
    · exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    · intro i hi
      have hFi : (F i).val.1 (((3 : ℝ) ^ (-(n : ℤ)))⁻¹ • x) = 0 :=
        not_not.1 fun h ↦ hi ((hfin _).mem_toFinset.2 ⟨_, hx', h⟩)
      rw [hFi, smul_zero, smul_zero]
  have hTm (n : ℕ) : Measurable (T n) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const _
  refine hasPropertyAN_and_ANStar M hj hlaw (S := fun n ↦ range (T n)) (fun n ↦ ⟨0, by simp [T]⟩) (fun n ↦ ?_) ?_
  · filter_upwards [hT n] with ω' hω'
    exact ⟨_, hω'.symm⟩
  · rintro n f hf ⟨_, ⟨w, rfl⟩, hw⟩
    have hWm : Measurable fun (ω' : Ω') (i : I) ↦ W i ω' := .of_eval hW
    have (i : I) : IsProbabilityMeasure (P'.map (W i)) :=
      (Measure.isProbabilityMeasure_map_iff (hW i).aemeasurable).2 inferInstance
    have hline (t : I → ℝ) (i : I) : AnalyticOnNhd ℝ (fun s ↦ f (T n (update t i s))) univ := by
      convert qianalytic_line hf (T n (update t i 0)) (if i ∈ A n then scaledShell M n (F i) else 0)
        using 3 with s
      have hu (k : I) : update t i s k = update t i 0 k + s * if k = i then 1 else 0 := by
        by_cases h : k = i <;> simp [h]
      simp only [T, hu, add_smul, Finset.sum_add_distrib, mul_smul, ite_smul, one_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq']
    have key := Flat.Atomless.qiatomless_null_infinitePi (fun i ↦ P'.map (W i))
      (fun i x ↦ measure_singleton x) (fun t ↦ f (T n t)) 
      ((qianalytic_continuous hf).measurable.comp (hTm n)) hline ⟨w, hw⟩ (A n)
      fun t t' h ↦ congrArg f (Finset.sum_congr rfl fun i hi ↦ by rw [h i hi])
    rw [← (iIndepFun_iff_map_fun_eq_infinitePi_map hW).1 hindep] at key
    filter_upwards [hT n, ae_of_ae_map hWm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 key)] with ω' h₁ h₂
    rw [h₁]
    exact h₂

end ScalarMultifractal.Constancy
