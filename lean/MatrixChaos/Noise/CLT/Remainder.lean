module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.integral_funPairing_sepM_sq_le
import MatrixChaos.Noise.Var.FunPairing
import Mathlib.Probability.Moments.Variance

/-! # The first absolute moment of a pairing

`sections/10-pf-noise.tex:50–52` (the bound of `E|R_t|` in Step 4 of the proof of Theorem 4.6): by
Lemma 10.1 and Cauchy–Schwarz, `E|⟨Ψ, E_t⟩| ≤ (C (1 + |D|) ρ_t² ‖Ψ‖²_{L²})^{1/2}` for `t ≥ 1`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

theorem sq_integral_abs_le {y : Ω → ℝ} (hy : MemLp y 2 P) :
    (∫ ω, |y ω| ∂P) ^ 2 ≤ ∫ ω, y ω ^ 2 ∂P := by
  have h := variance_nonneg (fun ω => |y ω|) P
  have hy' : MemLp (fun ω => |y ω|) 2 P := hy.abs
  rw [variance_eq_sub hy'] at h
  simpa only [sq_abs, Pi.pow_apply] using sub_nonneg.1 h

/-- There is a constant such that `E|⟨Ψ, E_t⟩| ≤ (C (1 + |B(c, r)|) ρ_t² ∫ |Ψ|²)^{1/2}` for every
bounded Borel `Ψ` vanishing outside `B(c, r)` and every `t ≥ 1`. -/
theorem exists_integral_abs_funPairing_le (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ)
    (hγ : (d : ℝ) ≤ β ^ 2) (hE' : IsJointVersion hX β E') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) {F : ℝ}, Measurable Ψ → (∀ x, frobNorm (Ψ x) ≤ F) →
      (∀ x, x ∉ Metric.ball c r → Ψ x = 0) → ∀ t : ℝ≥0, 1 ≤ t →
      ∫ ω, |funPairing Ψ (E' t ω)| ∂P ≤
        Real.sqrt (C * (1 + (volume (Metric.ball c r)).toReal) * noiseRho d (β ^ 2) t ^ 2 *
          ∫ x, frobNorm (Ψ x) ^ 2) := by
  obtain ⟨C, hC⟩ := integral_funPairing_sepM_sq_le hd k₀ hγ
  refine ⟨max C 0, le_max_right _ _, fun {Ψ} c r {F} hΨm hΨb hΨs t ht => ?_⟩
  have hF : 0 ≤ F := (frobNorm_nonneg _).trans (hΨb 0)
  have hΨ2 : MemLp (fun x => frobNorm (Ψ x)) 2 volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) := ⟨by
      simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top (μ := volume) (x := c) (r := r)⟩
    have h : (fun x => frobNorm (Ψ x)) = (Metric.ball c r).indicator (fun x => frobNorm (Ψ x)) := by
      funext x
      by_cases hx : x ∈ Metric.ball c r
      · simp [hx]
      · simp [hx, hΨs x hx, frobNorm, frob]
    rw [h, memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet]
    refine MemLp.of_bound ?_ F (.of_forall fun x => ?_)
    · have : Measurable fun x => frobNorm (Ψ x) := by
        simp only [frobNorm, frob_eq_sum_entries]
        exact (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
          (hΨm.eval.eval).mul (hΨm.eval.eval)).sqrt
      exact this.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (frobNorm_nonneg _)]; exact hΨb x
  obtain ⟨hI, hle⟩ := hC φ hk hrad β rfl P X hX E' hE' Ψ c r hΨm hΨ2 hΨs t ht
  have hm (i j : Fin d) : Measurable fun x => Ψ x i j := hΨm.eval.eval
  have h2 (i j : Fin d) : MemLp (fun x => Ψ x i j) 2 volume :=
    hΨ2.mono (hm i j).aestronglyMeasurable
      (.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _)] using
          abs_apply_le_frobNorm (Ψ x) i j)
  have hy := (noiseVar_funPairing hd hk hE' t hm h2 hΨs).2.1
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  refine (sq_integral_abs_le hy).trans (hle.trans ?_)
  have hv : 0 ≤ (volume (Metric.ball c r)).toReal := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ ∫ x, frobNorm (Ψ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hρ : 0 ≤ noiseRho d (β ^ 2) t ^ 2 := sq_nonneg _
  have := le_max_left C 0
  gcongr

end MatrixChaos.Noise
