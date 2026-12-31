module

public import QuenchedIntermittency.Ext.Flat.Quotient
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum
import QuenchedIntermittency.Ext.Flat.Fiber
import QuenchedIntermittency.Ext.Flat.RemainderSupport
import QuenchedIntermittency.Flat.AN.Gaussian.Support
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Separation.CameronMartin.Shift
import Mathlib.Topology.Bases

/-! # Zero sets of analytic functions of the top shells (Section 10.3)

Source: `sections/10-typical.tex:100`. For a law with a Gaussian component, a real-analytic
function of the sum of the top shells which only depends on the divergence and is nonzero at one value
of the sum is nonzero almost surely. The support of the Gaussian part is a linear space containing the
classes of all shells, hence the difference of any two values of the sum. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Separation QuenchedIntermittency.Flat

namespace ScalarMultifractal.Constancy

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

private theorem rotation_mem_support (hμ : ∫ x, x ∂μ = 0) {x y : E} (hx : x ∈ μ.support)
    (hy : y ∈ μ.support) (θ : ℝ) : Real.cos θ • x + Real.sin θ • y ∈ μ.support := by
  have h := qianG_support_map (ContinuousLinearMap.rotation θ : E × E →L[ℝ] E × E).continuous
    (ContinuousLinearMap.continuous _).measurable (qianG_support_prod hx hy)
  rw [IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hμ) θ] at h
  have h' := qianG_support_map continuous_fst measurable_fst h
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h'
  simpa [ContinuousLinearMap.rotation_apply] using h'

/-- The support of a centred Gaussian measure is stable under sums. -/
private theorem add_mem_support (hμ : ∫ x, x ∂μ = 0) {x y : E} (hx : x ∈ μ.support)
    (hy : y ∈ μ.support) : x + y ∈ μ.support := by
  have h2 : (√2 / 2) * √2 = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt zero_le_two, div_self two_ne_zero]
  have hd {z : E} (hz : z ∈ μ.support) : √2 • z ∈ μ.support := by
    have h := rotation_mem_support hμ hz hz (Real.pi / 4)
    rwa [Real.cos_pi_div_four, Real.sin_pi_div_four, ← add_smul, add_halves] at h
  have h := rotation_mem_support hμ (hd hx) (hd hy) (Real.pi / 4)
  rwa [Real.cos_pi_div_four, Real.sin_pi_div_four, smul_smul, smul_smul, h2, one_smul, one_smul] at h

private theorem neg_mem_support (hμ : ∫ x, x ∂μ = 0) {x : E} (hx : x ∈ μ.support) :
    -x ∈ μ.support := by
  simpa using rotation_mem_support hμ hx hx Real.pi

end Support

variable {d : ℕ}

/-- **Zero sets of the top shells.** A real-analytic function of the divergence class of `K_L` which
does not vanish at one value of `K_L` is almost surely nonzero. -/
theorem topShell_ae_ne_zero (hd : 2 ≤ d) {γ cG : ℝ} (hcG : 0 < cG) {M : ABKModel d}
    (hM : HasGaussianComponent M γ cG) {L : ℕ} (hL : 0 < L) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b)
    (y : ℤ → ShellField d) (hy : f (topShellSum L y) ≠ 0) :
    ∀ᵐ ω ∂M.P.toMeasure, f (topShellSum L ω) ≠ 0 := by
  obtain ⟨Mg, hMg, hRg, hG, R, hR, hsum⟩ := qicm_exists_gaussianComponent hM
  have he := qiflat_gaussian_component_topShell_zero_measure hd γ cG hcG M Mg hMg hRg
    (Mg.P.toMeasure.prod R) (j := fun p ↦ qicm_addShells p.1 p.2) (g := Prod.fst) (r := Prod.snd)
    qicm_measurable_addShells measurable_fst measurable_snd hsum.symm
    (measurePreserving_fst (μ := Mg.P.toMeasure) (ν := R)).map_eq
    (fun p ↦ qicm_addShells_apply p.1 p.2) (indepFun_prod measurable_id measurable_id) hG hL hf hinv
  have : SecondCountableTopology (DivergenceQuotient d) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (divergenceKernel d).isOpenQuotientMap_mkQL
  let π := (divergenceKernel d).mkQL
  let μ := Mg.P.toMeasure.map fun ω ↦ π (topShellSum L ω)
  obtain ⟨hμG, hμ0, -⟩ := qiflat_projected_topShell_gaussian hd γ cG hcG Mg hMg hRg hG hL
  let S : Set (SkewC2 d) := {v | π v ∈ μ.support}
  have hS (h : ShellField d) : restrictShell h ∈ S :=
    qiflat_restrictShell_mem_projected_topShell_support hd γ cG hcG Mg hMg hRg hG hL h
  have hadd (v w : SkewC2 d) (hv : v ∈ S) (hw : w ∈ S) : v + w ∈ S := by
    have h := add_mem_support hμ0 hv hw
    rwa [← ContinuousLinearMap.map_add] at h
  have hneg (v : SkewC2 d) (hv : v ∈ S) : -v ∈ S := by
    have h := neg_mem_support hμ0 hv
    rwa [← ContinuousLinearMap.map_neg] at h
  have h0 : (0 : SkewC2 d) ∈ S := by
    have h := hadd _ _ (hS (y 0)) (hneg _ (hS (y 0)))
    rwa [add_neg_cancel] at h
  have hK (ω : ℤ → ShellField d) : topShellSum L ω ∈ S :=
    Finset.sum_induction _ (· ∈ S) hadd h0 fun n _ ↦ hS _
  rw [ae_iff]
  simp only [not_not]
  rw [he, Measure.map_apply]
  · convert measure_empty (μ := Mg.P.toMeasure.prod R)
    refine eq_empty_iff_forall_notMem.2 fun p hp ↦ hy ?_
    have h := hp (topShellSum L y + -topShellSum L p.2) (hadd _ _ (hK y) (hneg _ (hK p.2)))
    rwa [Function.comp_apply, neg_add_cancel_right] at h
  · exact (qibanach_measurable_topShellSum L).comp measurable_snd
  · refine IsClosed.measurableSet ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((qianalytic_continuous hf).comp (continuous_const.add continuous_id)) continuous_const

end ScalarMultifractal.Constancy
