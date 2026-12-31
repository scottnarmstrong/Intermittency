module

public import IntermittentField.Limits.Convergence.Separating
public import IntermittentField.Limits.Convergence.Tight
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Convergence in law from `C_c^∞` test functions

`04-propagation.tex:184`: a tight sequence of probability measures converges weakly to `ν` as soon
as `∫ f dμ N → ∫ f dν` for every `f ∈ C_c^∞`. The proof applies `cvlaw_of_separating` to the
subalgebra of constants plus `C_c^∞` functions. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The subalgebra of the bounded continuous functions of the form `c + f`, `f ∈ C_c^∞`. -/
private def cvlawSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℝ (E →ᵇ ℝ) where
  carrier := {g | ∃ (c : ℝ) (f : E → ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ⇑g = fun x ↦ c + f x}
  mul_mem' := by
    rintro _ _ ⟨c, f, hf, hfc, hg⟩ ⟨c', f', hf', hfc', hg'⟩
    refine ⟨c * c', fun x ↦ c * f' x + c' * f x + f x * f' x,
      (contDiff_const.mul hf').add (contDiff_const.mul hf) |>.add (hf.mul hf'),
      ((hfc'.mul_left).add (hfc.mul_left)).add (hfc.mul_right), ?_⟩
    ext x
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, hg, hg']
    ring
  add_mem' := by
    rintro _ _ ⟨c, f, hf, hfc, hg⟩ ⟨c', f', hf', hfc', hg'⟩
    refine ⟨c + c', fun x ↦ f x + f' x, hf.add hf', hfc.add hfc', ?_⟩
    ext x
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, hg, hg']
    ring
  algebraMap_mem' r := ⟨r, 0, contDiff_const, HasCompactSupport.zero, by ext x; simp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cvlawSmooth_sep [FiniteDimensional ℝ E] (x y : E) (hxy : x ≠ y) :
    ∃ g ∈ cvlawSmooth E, g x ≠ g y := by
  have hd : 0 < dist x y := dist_pos.2 hxy
  let φ : ContDiffBump x := ⟨dist x y / 2, dist x y, half_pos hd, half_lt_self hd⟩
  have hb : ∀ z, ‖φ z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ φ z) φ.continuous 1 hb,
    ⟨0, fun z ↦ φ z, φ.contDiff, φ.hasCompactSupport, by ext z; simp⟩, ?_⟩
  change φ x ≠ φ y
  rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),
    φ.zero_of_le_dist (by simp [φ, dist_comm])]
  norm_num

/-- **Convergence in law from `C_c^∞` test functions** (04:184), tight form. A tight sequence of
probability measures whose integrals of `C_c^∞` functions converge to those against the probability
measure `ν` converges in law to `ν`: `∫ g dμ N → ∫ g dν` for every bounded continuous `g`. -/
theorem cvlaw_of_compactSupport_of_tight (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (htight : IsTightMeasureSet (Set.range μ))
    (hf : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ x, f x ∂μ N) atTop (𝓝 (∫ x, f x ∂ν))) (g : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  refine cvlaw_of_separating μ ν htight (cvlawSmooth E) cvlawSmooth_sep ?_ g
  rintro a ⟨c, f, hsm, hfc, hg⟩
  have hfi : ∀ ρ : Measure E, IsProbabilityMeasure ρ → ∫ x, a x ∂ρ = c + ∫ x, f x ∂ρ := by
    intro ρ hρ
    have hfint : Integrable f ρ := hsm.continuous.integrable_of_hasCompactSupport hfc
    have : (a : E → ℝ) = fun x ↦ c + f x := hg
    rw [this, integral_add (integrable_const c) hfint]
    simp
  have h1 : (fun N ↦ ∫ x, a x ∂μ N) = fun N ↦ c + ∫ x, f x ∂μ N :=
    funext fun N ↦ hfi (μ N) inferInstance
  rw [h1, hfi ν inferInstance]
  exact (hf f hsm hfc).const_add c

/-- **Convergence in law from `C_c^∞` test functions** (04:184). A sequence of probability measures
with eventually bounded second moments, whose integrals of `C_c^∞` functions converge to those
against the probability measure `ν`, converges in law to `ν`: `∫ g dμ N → ∫ g dν` for every bounded
continuous `g`. -/
theorem cvlaw_of_compactSupport (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ N ≤ ENNReal.ofReal C)
    (hf : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ x, f x ∂μ N) atTop (𝓝 (∫ x, f x ∂ν))) (g : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨C, hC⟩ := hmom
  exact cvlaw_of_compactSupport_of_tight μ ν
    (cvlaw_isTight_of_moment (p := 2) (by norm_num) C (by simpa using hC)) hf g

end IntermittentField
