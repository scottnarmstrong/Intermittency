module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Two abstract convergence lemmas for the proof of the noise CLT

`sections/10-pf-noise.tex:56–58` (the limits `t → ∞`, then `s → ∞`, then `L → ∞`): an
`ε/5`-argument, and dominated convergence for `E[ζ e^{-v_k/2}]`. -/

public section

open MeasureTheory Filter Topology Complex
open scoped NNReal

namespace MatrixChaos.Noise

/-- The triple limit `t → ∞`, `n → ∞`, `L → ∞`: if `G(t)` is within `K L n + δ L + ε` of `a L n`
eventually in `t`, `a L n` is within `δ L` of `b n`, and `b n → ℓ`, then `G(t) → ℓ`. -/
theorem tendsto_of_approx {G : ℝ≥0 → ℂ} {ℓ : ℂ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ} {δ : ℕ → ℝ}
    {K : ℕ → ℕ → ℝ} {N : ℕ → ℕ}
    (h1 : ∀ L n, N L ≤ n → ∀ ε > 0, ∀ᶠ t in atTop, ‖G t - a L n‖ ≤ K L n + δ L + ε)
    (h2 : ∀ L n, N L ≤ n → ‖a L n - b n‖ ≤ δ L)
    (h3 : Tendsto b atTop (𝓝 ℓ)) (hK : ∀ L, Tendsto (K L) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto G atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h5 : (0 : ℝ) < ε / 5 := by positivity
  obtain ⟨L, hL⟩ := (hδ.eventually (gt_mem_nhds h5)).exists
  obtain ⟨n, hn1, hn2, hn3⟩ := (((hK L).eventually (gt_mem_nhds h5)).and
    ((Metric.tendsto_nhds.1 h3 (ε / 5) h5).and (eventually_ge_atTop (N L)))).exists
  filter_upwards [h1 L n hn3 (ε / 5) h5] with t ht
  have h2' := h2 L n hn3
  rw [dist_eq_norm] at hn2 ⊢
  have e : G t - ℓ = (G t - a L n) + (a L n - b n) + (b n - ℓ) := by ring
  calc ‖G t - ℓ‖ ≤ ‖G t - a L n‖ + ‖a L n - b n‖ + ‖b n - ℓ‖ := by
        rw [e]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith [hn2]

/-- Dominated convergence for `E[ζ e^{-v_k/2}]` with `‖ζ‖ ≤ 1` and `v_k ≥ 0`. -/
theorem tendsto_integral_mul_exp_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : Ω → ℂ} (hζm : AEStronglyMeasurable ζ P) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1)
    {v : ℕ → Ω → ℝ} {V : Ω → ℝ} (hvm : ∀ k, AEStronglyMeasurable (v k) P)
    (hv0 : ∀ k, ∀ᵐ ω ∂P, 0 ≤ v k ω) (hv : ∀ᵐ ω ∂P, Tendsto (fun k => v k ω) atTop (𝓝 (V ω))) :
    Tendsto (fun k => ∫ ω, ζ ω * (Real.exp (-(v k ω) / 2) : ℂ) ∂P) atTop
      (𝓝 (∫ ω, ζ ω * (Real.exp (-(V ω) / 2) : ℂ) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
    (integrable_const _) (fun k => ?_) ?_
  · have hc : Continuous fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
    exact hζm.mul (hc.comp_aestronglyMeasurable (hvm k))
  · filter_upwards [hv0 k] with ω h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (-(v k ω) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [hζ ω, norm_nonneg (ζ ω), Real.exp_pos (-(v k ω) / 2)]
  · filter_upwards [hv] with ω h
    exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (h.neg.div_const 2)))

/-- `‖ζ (e^{-a/2} - e^{-b/2})‖ ≤ (b - a)/2` for `‖ζ‖ ≤ 1`, `0 ≤ a ≤ b`. -/
theorem norm_mul_exp_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖z * (Real.exp (-a / 2) : ℂ) - z * (Real.exp (-b / 2) : ℂ)‖ ≤ (b - a) / 2 := by
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have e : Real.exp (-b / 2) = Real.exp (-a / 2) * Real.exp (-((b - a) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 - Real.exp (-((b - a) / 2)) ≤ (b - a) / 2 := by
    linarith [Real.add_one_le_exp (-((b - a) / 2))]
  have h2 : Real.exp (-((b - a) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.exp_pos (-a / 2)
  have h5 : 0 ≤ Real.exp (-a / 2) - Real.exp (-b / 2) := by
    rw [e]; nlinarith [Real.exp_pos (-((b - a) / 2))]
  rw [abs_of_nonneg h5, e]
  have h6 : 0 ≤ Real.exp (-((b - a) / 2)) := (Real.exp_pos _).le
  nlinarith [norm_nonneg z]

/-- `ζ e^{-v/2}` is integrable for `‖ζ‖ ≤ 1` and `v ≥ 0`. -/
theorem integrable_mul_exp_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : Ω → ℂ} (hζm : AEStronglyMeasurable ζ P) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1)
    {v : Ω → ℝ} (hvm : AEStronglyMeasurable v P) (hv0 : ∀ᵐ ω ∂P, 0 ≤ v ω) :
    Integrable (fun ω => ζ ω * (Real.exp (-(v ω) / 2) : ℂ)) P := by
  have hc : Continuous fun x : ℝ => ((Real.exp (-x / 2) : ℝ) : ℂ) := by fun_prop
  refine Integrable.mono' (integrable_const 1) (hζm.mul (hc.comp_aestronglyMeasurable hvm)) ?_
  filter_upwards [hv0] with ω h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have : Real.exp (-(v ω) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [hζ ω, norm_nonneg (ζ ω), Real.exp_pos (-(v ω) / 2)]

/-- `|e^{ix} - e^{iy}| ≤ |x - y|` integrated against `ζ`, `‖ζ‖ ≤ 1`. -/
theorem norm_integral_mul_cexp_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ : Ω → ℂ} (hζm : AEStronglyMeasurable ζ P) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1)
    {x y : Ω → ℝ} (hx : AEStronglyMeasurable x P) (hy : AEStronglyMeasurable y P)
    (hxy : Integrable (fun ω => x ω - y ω) P) :
    ‖∫ ω, ζ ω * cexp ((x ω : ℂ) * I) ∂P - ∫ ω, ζ ω * cexp ((y ω : ℂ) * I) ∂P‖ ≤
      ∫ ω, |x ω - y ω| ∂P := by
  have hc : Continuous fun z : ℝ => cexp ((z : ℂ) * I) := by fun_prop
  have hb (z : Ω → ℝ) (hz : AEStronglyMeasurable z P) :
      Integrable (fun ω => ζ ω * cexp ((z ω : ℂ) * I)) P := by
    refine Integrable.mono' (integrable_const 1) (hζm.mul (hc.comp_aestronglyMeasurable hz)) ?_
    refine .of_forall fun ω => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hζ ω
  rw [← integral_sub (hb x hx) (hb y hy)]
  refine norm_integral_le_of_norm_le hxy.abs (.of_forall fun ω => ?_)
  have e : ζ ω * cexp ((x ω : ℂ) * I) - ζ ω * cexp ((y ω : ℂ) * I) =
      ζ ω * cexp ((y ω : ℂ) * I) * (cexp (I * ((x ω - y ω : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]; push_cast
    congr 2
    ring_nf
  rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hζ ω)).trans
    (le_trans Real.norm_exp_I_mul_ofReal_sub_one_le (le_of_eq (Real.norm_eq_abs _)))

end MatrixChaos.Noise
