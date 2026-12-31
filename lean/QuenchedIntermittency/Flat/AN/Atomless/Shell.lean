module

public import QuenchedIntermittency.Flat.AN.Atomless.Cond
public import QuenchedIntermittency.Flat.AN.Atomless.Sum
public import QuenchedIntermittency.Flat.Analytic.Real.Continuous
public import QuenchedIntermittency.Flat.Analytic.Real.Line
public import QuenchedIntermittency.Flat.Banach.Measurable
public import AnomalousScaling.Exports.ShellPolish

/-! # One rescaled shell with atomless weights (Proposition 3.6(c))

For a shell `𝐣 = ∑_i W_i 𝐅_i` with locally finite `(𝐅_i)` and conditionally independent atomless
weights, `f(𝐣_k|_{D̄}) ≠ 0` almost surely for every real-analytic `f : 𝓑 → ℝ` with `f(0) ≠ 0`, where
`𝐣_k = 3^{γk} 𝐣(3^{-k}·)` (`sections/07-flat.tex:98–100`).  Conditionally on `(𝐅_i)` only finitely many
`W_i` enter the restriction to `D̄`, which is a real-analytic function of them. -/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField

namespace QuenchedIntermittency.Flat.Atomless

variable {d : ℕ}

/-- The weights vanishing outside the finite set `A`: the restriction of `∑' w_i φ_i` to the unit ball
is `∑_{i ∈ A} w_i φ_i`. -/
private theorem triadic_sum_eq (γ : ℝ) (k : ℤ) {I : Type*} (A : Finset I) (w : I → ℝ)
    (φ : I → ShellField d) (j : ShellField d)
    (hA : ∀ i ∉ A, ∀ x : Vec d, ‖x‖ ≤ |((3 : ℝ) ^ k)⁻¹| → φ i x = 0)
    (hj : ∀ x, j x = ∑' i, w i • φ i x) :
    ∀ x ∈ Metric.ball (0 : Vec d) 1, triadicScale γ k j x =
      ∑ i ∈ A, w i • triadicScale γ k (φ i) x := by
  intro x hx
  have hxn : ‖((3 : ℝ) ^ k)⁻¹ • x‖ ≤ |((3 : ℝ) ^ k)⁻¹| := by
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
    nlinarith [abs_nonneg ((3 : ℝ) ^ k)⁻¹]
  rw [triadicScale_apply, hj, tsum_eq_sum (s := A) fun i hi => by simp [hA i hi _ hxn],
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [triadicScale_apply, smul_comm]

/-- One rescaled shell `3^{γk} 𝐣(3^{-k}·)` of a law `𝐣 = ∑_i W_i 𝐅_i` with locally finite `(𝐅_i)` and
conditionally independent atomless weights: `f(𝐣_k|_{D̄}) ≠ 0` almost surely if `f(0) ≠ 0`. -/
theorem qiatomless_shell_null (γ : ℝ) (k : ℤ) {Ω' : Type} [MeasurableSpace Ω']
    [StandardBorelSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] {I : Type} [Countable I]
    (W : I → Ω' → ℝ) (F : I → Ω' → ShellField d) (j : Ω' → ShellField d)
    (hW : ∀ i, Measurable (W i)) (hF : Measurable fun ω' i ↦ F i ω') (hj : Measurable j)
    (hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').val.1 x ≠ 0}.Finite)
    (hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').val.1 x = ∑' i, W i ω' • (F i ω').val.1 x)
    (hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass
      (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω'))
    {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f) (hf0 : f 0 ≠ 0) :
    P' {ω' | f (restrictShell (triadicScale γ k (j ω'))) = 0} = 0 := by
  classical
  let r : ℝ := |((3 : ℝ) ^ k)⁻¹|
  let S : (I → ShellField d) → Set I := fun φ => {i | ∃ x : Vec d, ‖x‖ ≤ r ∧ (φ i).val.1 x ≠ 0}
  let A : (I → ShellField d) → Finset I := fun φ =>
    if h : (S φ).Finite then h.toFinset else ∅
  let T : ShellField d → SkewC2 d := fun ψ => restrictShell (triadicScale γ k ψ)
  let G : (I → ShellField d) → (I → ℝ) → ℝ := fun φ w => f (∑ i ∈ A φ, w i • T (φ i))
  have hfc : Continuous f := qianalytic_continuous hf
  have hAmem : ∀ φ, (S φ).Finite → ∀ i ∉ A φ, ∀ x : Vec d, ‖x‖ ≤ r → φ i x = 0 := by
    intro φ hφ i hi x hx
    by_contra hne
    exact hi (by simp [A, hφ, S]; exact ⟨x, hx, hne⟩)
  refine null_of_condIndep_atomless P' (fun ω' i ↦ F i ω') hF W hW hcond hatom G ?_ _ ?_ ?_
  · filter_upwards [hfin] with ω hω
    have hS : (S fun i => F i ω).Finite := hω r
    have hAeq : A (fun i => F i ω) = hS.toFinset := by simp [A, hS]
    refine ⟨?_, fun t i => ?_, ⟨0, by simpa [G] using hf0⟩, A fun i => F i ω, fun t t' h => ?_⟩
    · exact hfc.measurable.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).smul continuous_const).measurable
    · by_cases hi : i ∈ A fun i => F i ω
      · have e : ∀ s : ℝ, G (fun i => F i ω) (update t i s) =
            f (∑ m ∈ (A fun i => F i ω).erase i, t m • T (F m ω) + s • T (F i ω)) := by
          intro s
          simp only [G]
          rw [← Finset.sum_erase_add _ _ hi, update_self]
          congr 2
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [update_of_ne (Finset.ne_of_mem_erase hm)]
        simp only [e]
        exact qianalytic_line hf (∑ m ∈ (A fun i => F i ω).erase i, t m • T (F m ω)) (T (F i ω))
      · have e : ∀ s : ℝ, G (fun i => F i ω) (update t i s) = G (fun i => F i ω) t := by
          intro s
          simp only [G]
          congr 1
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [update_of_ne (fun h => hi (by rw [← h]; exact hm))]
        simp only [e]
        exact analyticOnNhd_const
    · exact congrArg f (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · exact (hfc.measurable.comp (qibanach_measurable_restrictShell.comp
      ((measurable_triadicScale γ k).comp hj))) (measurableSet_singleton 0)
  · filter_upwards [hfin, hsum] with ω hωf hωs
    have hS : (S fun i => F i ω).Finite := hωf r
    have := qiatomless_restrictShell_sum (A fun i => F i ω) (fun i => W i ω)
      (fun i => triadicScale γ k (F i ω)) (triadicScale γ k (j ω))
      (triadic_sum_eq γ k _ _ _ _ (hAmem (fun i => F i ω) hS) hωs)
    simp only [G, T, this]

end QuenchedIntermittency.Flat.Atomless
