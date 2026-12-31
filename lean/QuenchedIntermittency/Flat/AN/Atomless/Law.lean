module

public import QuenchedIntermittency.Flat.AN.Atomless.Shell
public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import AnomalousScaling.Frozen.Defs.IsShellModel
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The sum of the top `L` shells under the shell law (Proposition 3.6(c))

Under the shell law `M.P` the shells are independent, and shell `k` has the law of the triadic
rescaling `3^{γk} 𝐣_0(3^{-k}·)` of shell `0` (`ShellLawPrefix`).  Induction on `L`: the shell `-L` is
independent of `𝐊_L`, and `f(𝐊_L) ≠ 0` almost surely by the induction hypothesis, so for almost every
value `a` of `𝐊_L` the function `b ↦ f(a + b)` is real-analytic and nonzero at `0`, and the one-shell
statement `qiatomless_shell_null` applies (`sections/07-flat.tex:98–100`). -/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Flat.Atomless

variable {d : ℕ}

/-- A real-analytic map composed with a translation is real-analytic. -/
theorem isRealAnalytic_add_left {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f) (a : SkewC2 d) :
    IsRealAnalytic fun b => f (a + b) := by
  intro b₀
  obtain ⟨U, hU, P, hP⟩ := hf (a + b₀)
  refine ⟨(fun b => a + b) ⁻¹' U, (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds hU,
    P, fun b hb => ?_⟩
  simpa [add_sub_add_left_eq_sub] using hP (a + b) hb

/-- The law of the restriction of shell `-L` under `M.P` is the image of the law of `𝐣` under the
triadic rescaling and the restriction. -/
private theorem map_restrict_shell {M : ABKModel d} {γ : ℝ} (hγ : M.gamma = γ) (L : ℕ)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (j : Ω' → ShellField d) (hj : Measurable j)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0)) :
    M.P.toMeasure.map (fun ω => restrictShell (ω (-(L : ℤ)))) =
      P'.map (fun ω' => restrictShell (ShellField.triadicScale γ (-(L : ℤ)) (j ω'))) := by
  have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling (-(L : ℤ)))
  simp only [ShellField.shellMarginalLaw, ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map] at h
  subst hγ
  have e1 : (fun ω : ℤ → ShellField d => restrictShell (ω (-(L : ℤ)))) =
      restrictShell ∘ fun ω => ω (-(L : ℤ)) := rfl
  have e2 : (fun ω' => restrictShell (ShellField.triadicScale M.gamma (-(L : ℤ)) (j ω'))) =
      (restrictShell ∘ ShellField.triadicScale M.gamma (-(L : ℤ))) ∘ j := rfl
  have hm := ShellField.measurable_triadicScale (d := d) M.gamma (-(L : ℤ))
  have ev : Measurable fun ω : ℤ → ShellField d => ω (-(L : ℤ)) := measurable_pi_apply _
  have ev0 : Measurable fun ω : ℤ → ShellField d => ω 0 := measurable_pi_apply _
  rw [e1, e2, ← Measure.map_map qibanach_measurable_restrictShell ev, h, ← hlaw,
    Measure.map_map hm hj, Measure.map_map qibanach_measurable_restrictShell (hm.comp hj)]
  rfl

/-- (AN) for `𝐊_L = ∑_{n<L} 𝐣_{-n}|_{D̄}` under the shell law `M.P` of a law `𝐣 = ∑_i W_i 𝐅_i` with
locally finite `(𝐅_i)` and conditionally independent atomless weights. -/
theorem qiatomless_topShellSum_null {M : ABKModel d} {γ : ℝ} (hγ : M.gamma = γ) {Ω' : Type}
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    {I : Type} [Countable I] (W : I → Ω' → ℝ) (F : I → Ω' → ShellField d) (j : Ω' → ShellField d)
    (hW : ∀ i, Measurable (W i)) (hF : Measurable fun ω' i ↦ F i ω') (hj : Measurable j)
    (hlaw : P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0))
    (hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').val.1 x ≠ 0}.Finite)
    (hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').val.1 x = ∑' i, W i ω' • (F i ω').val.1 x)
    (hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass
      (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω'))
    {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f) (hf0 : f 0 ≠ 0) (L : ℕ) :
    M.P.toMeasure {ω | f (topShellSum L ω) = 0} = 0 := by
  have hfc : Continuous f := qianalytic_continuous hf
  let μ := M.P.toMeasure
  let g : ℕ → (ℤ → ShellField d) → SkewC2 d := fun n ω => restrictShell (ω (-(n : ℤ)))
  have hg : ∀ n, Measurable (g n) := fun n =>
    qibanach_measurable_restrictShell.comp (measurable_pi_apply _)
  have hind : iIndepFun g μ :=
    (M.shellPrefix.independent.precomp (g := fun n : ℕ => -(n : ℤ))
      (fun a b h => by simpa using h)).comp (fun _ => restrictShell)
      (fun _ => qibanach_measurable_restrictShell)
  have hsumg : ∀ L ω, topShellSum L ω = (∑ n ∈ Finset.range L, g n) ω := fun L ω => by
    simp [topShellSum, g]
  induction L with
  | zero => simp [topShellSum, hf0]
  | succ L ih =>
    have hσ : Measurable (∑ n ∈ Finset.range L, g n) := by
      simpa only [Finset.sum_fn] using Finset.measurable_sum _ fun n _ => hg n
    have hZ : MeasurableSet {p : SkewC2 d × SkewC2 d | f (p.1 + p.2) = 0} :=
      (hfc.measurable.comp (measurable_fst.add measurable_snd)) (measurableSet_singleton 0)
    have hI := hind.indepFun_finsetSum_of_notMem hg (s := Finset.range L) (i := L) (by simp)
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hσ.aemeasurable
      (hg L).aemeasurable).1 hI
    have hae : ∀ᵐ a ∂μ.map (∑ n ∈ Finset.range L, g n), f a ≠ 0 := by
      rw [ae_iff, Measure.map_apply hσ ((hfc.measurable (measurableSet_singleton 0)).congr
        (by ext; simp))]
      simpa [hsumg] using ih
    calc μ {ω | f (topShellSum (L + 1) ω) = 0}
        = μ ((fun ω => ((∑ n ∈ Finset.range L, g n) ω, g L ω)) ⁻¹' {p | f (p.1 + p.2) = 0}) := by
          congr 1; ext ω; simp [hsumg, Finset.sum_range_succ]
      _ = (μ.map fun ω => ((∑ n ∈ Finset.range L, g n) ω, g L ω)) {p | f (p.1 + p.2) = 0} :=
          (Measure.map_apply (hσ.prodMk (hg L)) hZ).symm
      _ = ((μ.map (∑ n ∈ Finset.range L, g n)).prod (μ.map (g L))) {p | f (p.1 + p.2) = 0} := by
          rw [← hprod]
      _ = ∫⁻ a, μ.map (g L) {s | f (a + s) = 0} ∂μ.map (∑ n ∈ Finset.range L, g n) :=
          Measure.prod_apply hZ
      _ = 0 := by
          refine (lintegral_congr_ae (g := 0) ?_).trans (by simp)
          filter_upwards [hae] with a ha
          have hm := ShellField.measurable_triadicScale (d := d) γ (-(L : ℤ))
          have hset : MeasurableSet {s : SkewC2 d | f (a + s) = 0} :=
            (hfc.measurable.comp (measurable_const.add measurable_id)) (measurableSet_singleton 0)
          have := map_restrict_shell hγ L P' j hj hlaw
          simp only [μ, g]
          rw [this, Measure.map_apply (f := fun ω' => restrictShell (ShellField.triadicScale γ (-(L : ℤ)) (j ω')))
            (qibanach_measurable_restrictShell.comp (hm.comp hj)) hset]
          exact qiatomless_shell_null γ (-(L : ℤ)) P' W F j hW hF hj hfin hsum hcond hatom
            (isRealAnalytic_add_left hf a) (by simpa using ha)

end QuenchedIntermittency.Flat.Atomless
