module

public import ScalarMultifractal.Constancy.ANStar.Defs
import QuenchedIntermittency.Flat.AN.Atomless.Law
import QuenchedIntermittency.Flat.AN.Gaussian.Law
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Banach.Measurable
import ScalarMultifractal.Constancy.Fibre
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Zero sets of analytic functions of the top shells, one shell at a time

Source: the proof of Proposition 10.6(a), `sections/10-typical.tex:121`. The sum `K_L` has independent
terms. If every term takes its values in a set `S_n` and, for each analytic `f` which is nonzero at some
point of `S_n`, the value of `f` at the term is almost surely nonzero, then the same holds for the sum
and the points of `Σ S_n`. This contains (AN*), and (AN) if `0 ∈ S_n` for every `n`. -/

public section

open MeasureTheory Filter Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

private theorem isOpen_ne_zero {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f) : IsOpen {b | f b ≠ 0} :=
  isOpen_ne_fun (qianalytic_continuous hf) continuous_const

/-- The value of the shell of scale `3^{-n}` on the closed cube, as a function of a shell of scale one. -/
@[expose] noncomputable def scaledShell (M : ABKModel d) (n : ℕ) (s : ShellField d) : SkewC2 d :=
  restrictShell (ShellField.triadicScale M.gamma (-(n : ℤ)) s)

theorem measurable_scaledShell (M : ABKModel d) (n : ℕ) : Measurable (scaledShell M n) :=
  qibanach_measurable_restrictShell.comp (ShellField.measurable_triadicScale _ _)

/-- An almost sure property of the scaled first shell holds for the shell of that scale. -/
private theorem ae_shell (M : ABKModel d) (n : ℕ) {p : SkewC2 d → Prop} (hp : MeasurableSet {b | p b})
    (h : ∀ᵐ s ∂M.P.toMeasure.map (fun ω ↦ ω 0), p (scaledShell M n s)) :
    ∀ᵐ ω ∂M.P.toMeasure, p (restrictShell (ω (-(n : ℤ)))) := by
  have h' := (ae_map_iff (ShellField.measurable_triadicScale M.gamma (-(n : ℤ))).aemeasurable
    (qibanach_measurable_restrictShell hp)).2 h
  rw [← qianG_marginal_law] at h'
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h'

/-- **Nonvanishing on the sum from nonvanishing on the terms.** -/
theorem ae_topShellSum_ne_zero (M : ABKModel d) {S : ℕ → Set (SkewC2 d)}
    (h : ∀ n, ∀ f : SkewC2 d → ℝ, IsRealAnalytic f → (∃ b ∈ S n, f b ≠ 0) →
      ∀ᵐ s ∂M.P.toMeasure.map (fun ω ↦ ω 0), f (scaledShell M n s) ≠ 0)
    {s : ℕ → SkewC2 d} (hs : ∀ n, s n ∈ S n) (L : ℕ) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hfs : f (∑ n ∈ Finset.range L, s n) ≠ 0) : ∀ᵐ ω ∂M.P.toMeasure, f (topShellSum L ω) ≠ 0 := by
  induction L generalizing f with
  | zero => exact .of_forall fun ω ↦ by simpa [topShellSum] using hfs
  | succ L ih =>
    have hm : MeasurableSet {ω : ℤ → ShellField d | f (topShellSum (L + 1) ω) ≠ 0} :=
      qibanach_measurable_topShellSum _ (isOpen_ne_zero hf).measurableSet
    have hr := measurePreserving_resample M L
    have ih' := ih (Atomless.isRealAnalytic_add_left hf (s L)) (by
      rwa [add_comm, ← Finset.sum_range_succ])
    rw [← hr.map_eq, ae_map_iff hr.measurable.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (hr.measurable hm)).2 ((Measure.ae_ae_comm
      (p := fun x y ↦ f (topShellSum (L + 1) (resample L x y)) ≠ 0) (hr.measurable hm)).2 ?_)
    filter_upwards [ih'] with y hy
    have hx := ae_shell M L (p := fun b ↦ f (topShellSum L y + b) ≠ 0)
      (isOpen_ne_zero (Atomless.isRealAnalytic_add_left hf _)).measurableSet
      (h L _ (Atomless.isRealAnalytic_add_left hf (topShellSum L y)) ⟨s L, hs L, by rwa [add_comm]⟩)
    filter_upwards [hx] with x hx
    have e : topShellSum (L + 1) (resample L x y) = topShellSum L y + restrictShell (x (-(L : ℤ))) := by
      rw [← topShellSum_resample L x y]
      simp [topShellSum, Finset.sum_range_succ, resample]
    rwa [e]

/-- **A criterion for (AN) and (AN*)** on a realization `j` of one shell. -/
theorem hasPropertyAN_and_ANStar (M : ABKModel d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {j : Ω' → ShellField d} (hj : Measurable j) (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    {S : ℕ → Set (SkewC2 d)} (h0 : ∀ n, 0 ∈ S n) (hS : ∀ n, ∀ᵐ ω' ∂P', scaledShell M n (j ω') ∈ S n)
    (h : ∀ n, ∀ f : SkewC2 d → ℝ, IsRealAnalytic f → (∃ b ∈ S n, f b ≠ 0) →
      ∀ᵐ ω' ∂P', f (scaledShell M n (j ω')) ≠ 0) :
    HasPropertyAN M ∧ HasPropertyANStar M := by
  have htr (n : ℕ) {p : SkewC2 d → Prop} (hp : MeasurableSet {b | p b})
      (h : ∀ᵐ ω' ∂P', p (scaledShell M n (j ω'))) :
      ∀ᵐ s ∂M.P.toMeasure.map (fun ω ↦ ω 0), p (scaledShell M n s) := by
    rw [← hlaw]
    exact (ae_map_iff hj.aemeasurable (measurable_scaledShell M n hp)).2 h
  have hcl (n : ℕ) (f : SkewC2 d → ℝ) (hf : IsRealAnalytic f) (hb : ∃ b ∈ closure (S n), f b ≠ 0) :
      ∀ᵐ s ∂M.P.toMeasure.map (fun ω ↦ ω 0), f (scaledShell M n s) ≠ 0 := by
    obtain ⟨b, hb, hfb⟩ := hb
    obtain ⟨b', hfb', hb'⟩ := mem_closure_iff.1 hb _ (isOpen_ne_zero hf) hfb
    exact htr n (isOpen_ne_zero hf).measurableSet (h n f hf ⟨b', hb', hfb'⟩)
  refine ⟨fun L _ f hf hf0 ↦ ?_, fun L _ f hf ⟨b, hb, hfb⟩ ↦ ?_⟩
  · simpa [ae_iff] using
      ae_topShellSum_ne_zero M hcl (fun n ↦ subset_closure (h0 n)) L hf (by simpa using hf0)
  · have hsh : ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℕ, restrictShell (ω (-(n : ℤ))) ∈ closure (S n) :=
      ae_all_iff.2 fun n ↦ ae_shell M n isClosed_closure.measurableSet
        (htr n isClosed_closure.measurableSet ((hS n).mono fun _ h ↦ subset_closure h))
    have hpos := (Measure.mem_support_iff_forall _).1 hb _ ((isOpen_ne_zero hf).mem_nhds hfb)
    rw [Measure.map_apply (qibanach_measurable_topShellSum L) (isOpen_ne_zero hf).measurableSet] at hpos
    obtain ⟨ω, hω, hωs⟩ := ((frequently_ae_iff.2 hpos.ne').and_eventually hsh).exists
    simpa [ae_iff] using ae_topShellSum_ne_zero M hcl hωs L hf hω

end ScalarMultifractal.Constancy
