module

public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import QuenchedIntermittency.Ext.Flat.Quotient
import QuenchedIntermittency.Ext.Flat.Fiber
import QuenchedIntermittency.Ext.Flat.RemainderSupport
import QuenchedIntermittency.Flat.AN.Gaussian.Add
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Separation.CameronMartin.Shift

/-! # The Gaussian-component zero-set principle for divergence-invariant tests

On each remainder fibre the negative remainder belongs to the projected
Gaussian support. At that point the translated analytic test takes its
nonzero value at zero.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.Separation

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private theorem qiflat_exists_restrictShell_neg_topShellSum
    (r : ℤ → ShellField d) (L : ℕ) :
    ∃ h : ShellField d, restrictShell h = -topShellSum L r := by
  have hz : restrictShell (ShellField.zero d) = 0 := by
    have e := qianG_restrictShell_add (ShellField.zero d) (ShellField.zero d) (ShellField.zero d)
      (fun x ↦ by change (0 : Mat d) = 0 + 0; rw [zero_add])
    exact (add_left_cancel (show restrictShell (ShellField.zero d) + 0 =
      restrictShell (ShellField.zero d) + restrictShell (ShellField.zero d) from
        (add_zero _).trans e)).symm
  have hneg (s : ShellField d) : restrictShell (ShellField.scale (-1) s) = -restrictShell s := by
    have e := qianG_restrictShell_add (ShellField.scale (-1) s) s (ShellField.zero d) fun x ↦ by
      change (0 : Mat d) = ShellField.scale (-1) s x + s x
      rw [ShellField.scale_apply, neg_one_smul, neg_add_cancel]
    rw [hz] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  induction L with
  | zero => exact ⟨ShellField.zero d, by simpa [topShellSum] using hz⟩
  | succ L ih =>
      obtain ⟨h, hh⟩ := ih
      let a := ShellField.scale (-1) (r (-(L : ℤ)))
      refine ⟨ShellField.add h a, ?_⟩
      rw [qianG_restrictShell_add h a _ (fun _ ↦ rfl), hh, hneg]
      unfold topShellSum
      rw [Finset.sum_range_succ, neg_add]

/-- Every divergence-invariant real-analytic test nonzero at zero has a null
zero set for the finite top-shell sum of a law with a positive Gaussian component. -/
theorem qiflat_gaussian_component_topShell_ae_ne_zero (hd : 2 ≤ d) {γ cG : ℝ} (hcG : 0 < cG)
    {M : ABKModel d} (hM : HasGaussianComponent M γ cG)
    {L : ℕ} (hL : 0 < L) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b)
    (hf₀ : f 0 ≠ 0) : ∀ᵐ ω ∂M.P.toMeasure, f (topShellSum L ω) ≠ 0 := by
  obtain ⟨Mg, hMg, hRg, hG, R, hR, hsum⟩ := qicm_exists_gaussianComponent hM
  let P := Mg.P.toMeasure.prod R
  let j := fun p : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ qicm_addShells p.1 p.2
  have hfst : P.map Prod.fst = Mg.P.toMeasure :=
    (measurePreserving_fst (μ := Mg.P.toMeasure) (ν := R)).map_eq
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have he := qiflat_gaussian_component_topShell_zero_measure hd γ cG hcG M Mg hMg hRg P
    (j := j) (g := Prod.fst) (r := Prod.snd) qicm_measurable_addShells measurable_fst
    measurable_snd hsum.symm hfst (fun p ↦ qicm_addShells_apply p.1 p.2) hi hG hL hf hinv
  rw [ae_iff]
  simp only [not_not]
  rw [he]
  let π := (divergenceKernel d).mkQL
  let μ := Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))
  let S := {s | ∀ b : SkewC2 d, π b ∈ μ.support → f (b + s) = 0}
  have hSm : MeasurableSet S := by
    apply IsClosed.measurableSet
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((qianalytic_continuous hf).comp (continuous_const.add continuous_id)) continuous_const
  change (P.map (topShellSum L ∘ Prod.snd)) S = 0
  rw [Measure.map_apply ((qibanach_measurable_topShellSum L).comp measurable_snd) hSm]
  have hempty : (topShellSum L ∘ (Prod.snd : (ℤ → ShellField d) × (ℤ → ShellField d) → _))
      ⁻¹' S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    obtain ⟨h, hh⟩ := qiflat_exists_restrictShell_neg_topShellSum p.2 L
    have H := qiflat_restrictShell_mem_projected_topShell_support hd γ cG hcG Mg hMg hRg hG hL h
    change ∀ b : SkewC2 d, π b ∈ μ.support → f (b + topShellSum L p.2) = 0 at hp
    exact hf₀ (by simpa only [hh, neg_add_cancel] using hp (restrictShell h) H)
  rw [hempty, measure_empty]

end QuenchedIntermittency.Flat
