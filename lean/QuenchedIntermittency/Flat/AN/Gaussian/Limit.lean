module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # Pointwise limits of centred Gaussian variables

A pointwise limit of centred real Gaussian random variables is centred Gaussian (`qianG_cgauss_of_tendsto`),
by convergence of the characteristic functions.  Hence the sequential pointwise closure of a linear
space of centred Gaussians is again one (`qianG_clos`).  Used for the derivatives of a Gaussian process
and for the continuous linear functionals of a Gaussian random element of `SkewC2`
(`07-flat.tex:98-100`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace QuenchedIntermittency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Y` has a centred real Gaussian law under `P`. -/
@[expose] def QianGCGauss (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ∃ v : ℝ≥0, P.map Y = gaussianReal 0 v

private theorem charFun_map_eq_integral {P : Measure Ω} {W : Ω → ℝ} (hW : Measurable W) (t : ℝ) :
    charFun (P.map W) t = ∫ ω, Complex.exp (t * W ω * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hW.aemeasurable (by fun_prop)]

theorem qianG_cgauss_of_tendsto {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    {Z : Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hG : ∀ n, QianGCGauss P (Y n))
    (hlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) : QianGCGauss P Z := by
  have hZ : Measurable Z := measurable_of_tendsto_metrizable hY (tendsto_pi_nhds.2 hlim)
  choose v hv using hG
  have hφn (n : ℕ) (t : ℝ) : charFun (P.map (Y n)) t = Complex.exp ((-((v n : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [hv, charFun_gaussianReal]; push_cast; simp
  have hφ (t : ℝ) : Tendsto (fun n ↦ Complex.exp ((-((v n : ℝ) * t ^ 2 / 2) : ℝ) : ℂ)) atTop
      (𝓝 (charFun (P.map Z) t)) := by
    simp_rw [← hφn, charFun_map_eq_integral (hY _), charFun_map_eq_integral hZ]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · exact (by have := hY n; fun_prop : Measurable fun ω ↦ Complex.exp (t * Y n ω * Complex.I)).aestronglyMeasurable
    · simp [Complex.norm_exp]
    · exact (Complex.continuous_exp.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp (hlim ω) |>.const_mul (t : ℂ) |>.mul_const Complex.I)
  -- the variances converge, by `|φ_n t₀| = exp (-v_n t₀²/2) → |φ t₀| ≠ 0`
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), charFun (P.map Z) t ≠ 0 := by
    have h0 := (continuous_charFun (μ := P.map Z)).continuousAt (x := 0)
    have h1 : charFun (P.map Z) 0 ≠ 0 := by
      have : IsProbabilityMeasure (P.map Z) := (inferInstance : IsProbabilityMeasure (P.map Z))
      simp [charFun_zero]
    exact h0.eventually_ne h1
  obtain ⟨t₀, ht₀, ht₀0⟩ := ((hne.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have ht₀' : t₀ ≠ 0 := ht₀0
  set c : ℝ := ‖charFun (P.map Z) t₀‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 ht₀
  have hnorm : Tendsto (fun n ↦ Real.exp (-((v n : ℝ) * t₀ ^ 2 / 2))) atTop (𝓝 c) := by
    have := (hφ t₀).norm
    refine this.congr fun n ↦ ?_
    rw [Complex.norm_exp_ofReal]
  have hv : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 (-2 * Real.log c / t₀ ^ 2)) := by
    have := ((Real.continuousAt_log hcpos.ne').tendsto.comp hnorm).const_mul (-2 / t₀ ^ 2)
    have e : -2 / t₀ ^ 2 * Real.log c = -2 * Real.log c / t₀ ^ 2 := by ring
    rw [e] at this
    refine this.congr fun n ↦ ?_
    simp only [Function.comp, Real.log_exp]
    field_simp
  set w : ℝ := -2 * Real.log c / t₀ ^ 2 with hw
  have hw0 : 0 ≤ w := ge_of_tendsto' hv fun n ↦ (v n).2
  refine ⟨w.toNNReal, ?_⟩
  have : IsProbabilityMeasure (P.map Z) := (inferInstance : IsProbabilityMeasure (P.map Z))
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_gaussianReal]
  refine tendsto_nhds_unique (hφ t) ?_
  have := (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp
    (((hv.mul_const (t ^ 2)).div_const 2).neg))
  have e : Complex.exp ((-(w * t ^ 2 / 2) : ℝ) : ℂ) = Complex.exp (↑t * ↑(0 : ℝ) * Complex.I -
      ↑(w.toNNReal : ℝ) * ↑t ^ 2 / 2) := by
    congr 1
    rw [Real.coe_toNNReal _ hw0]
    push_cast
    ring
  exact e ▸ this

/-- The sequential pointwise closure of a linear space of real functions. -/
@[expose] def qianGClos (S : Submodule ℝ (Ω → ℝ)) : Submodule ℝ (Ω → ℝ) where
  carrier := {Y | ∃ y : ℕ → Ω → ℝ, (∀ n, y n ∈ S) ∧ ∀ ω, Tendsto (fun n ↦ y n ω) atTop (𝓝 (Y ω))}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ S.zero_mem, fun _ ↦ tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, hY⟩ ⟨z, hz, hZ⟩
    exact ⟨fun n ↦ y n + z n, fun n ↦ S.add_mem (hy n) (hz n), fun ω ↦ (hY ω).add (hZ ω)⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, hY⟩
    exact ⟨fun n ↦ c • y n, fun n ↦ S.smul_mem c (hy n), fun ω ↦ (hY ω).const_smul c⟩

omit [MeasurableSpace Ω] in
theorem qianG_le_clos (S : Submodule ℝ (Ω → ℝ)) : S ≤ qianGClos S :=
  fun Y hY ↦ ⟨fun _ ↦ Y, fun _ ↦ hY, fun _ ↦ tendsto_const_nhds⟩

/-- The sequential pointwise closure of a linear space of measurable centred Gaussian variables
consists of measurable centred Gaussian variables. -/
theorem qianG_clos_cgauss {P : Measure Ω} [IsProbabilityMeasure P] {S : Submodule ℝ (Ω → ℝ)}
    (hS : ∀ Y ∈ S, Measurable Y ∧ QianGCGauss P Y) :
    ∀ Y ∈ qianGClos S, Measurable Y ∧ QianGCGauss P Y := by
  rintro Y ⟨y, hy, hY⟩
  have hm : Measurable Y := measurable_of_tendsto_metrizable (fun n ↦ (hS _ (hy n)).1)
    (tendsto_pi_nhds.2 hY)
  exact ⟨hm, qianG_cgauss_of_tendsto (fun n ↦ (hS _ (hy n)).1) (fun n ↦ (hS _ (hy n)).2) hY⟩

end QuenchedIntermittency
