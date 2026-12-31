module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import QuenchedIntermittency.Frozen.flat_zone_prob_le
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # The mass of `A_*` is positive with probability `7/8` (Section 14.1, Step 0)

Source: `sections/14b-one.tex:12`. If `τ(A_*) = 0`, some `u_ξ` is constant on `A_*`, which has
probability at most `2e exp(-c 9^{-d-2}/γ)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.One.Blocks

/-- `ℙ[τ(A_*) = 0] ≤ 1/8` for `γ` small. -/
theorem exists_traceMeasure_eq_zero_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      M.P.toMeasure {ω | traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) = 0} ≤ 1 / 8 := by
  obtain ⟨c, γ₁, hc, hγ₁, H₁⟩ := QuenchedIntermittency.flat_zone_prob_le d hd cstar hcstar
  obtain ⟨_, γ₂, -, hγ₂, H₂⟩ := isEnergyMeasure_properties d hd cstar hcstar
  set a : ℝ := c * (1 / 9) ^ (2 + d) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨min (min γ₁ γ₂) (a / 5), lt_min (lt_min hγ₁ hγ₂) (by positivity),
    fun γ hγ hle M hM hrot μ hE hμ ↦ ?_⟩
  have hball : cube (0 : Vec d) (-2) = Metric.ball 0 ((1 / 9 : ℝ) / 2) := by
    rw [Dimension.cube_eq_ball]; norm_num
  have hcube : IsOpen (cube (0 : Vec d) (-2)) := (cube_isDomain _ _).1
  refine (measure_mono_ae ?_).trans ((H₁ γ hγ (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))
    M hM hrot 0 (1 / 9) (by norm_num) le_rfl hball.ge).trans ?_)
  · filter_upwards [(H₂ γ hγ (hle.trans ((min_le_left _ _).trans (min_le_right _ _))) M hM hrot
      μ hE).2.2.1] with ω hω h0
    let e : Vec d := Pi.single 0 1
    refine ⟨e, by simp [e, vecNorm], ?_⟩
    rw [← hball]
    by_contra hne
    have hpos := hω (cube 0 (-2)) hcube 
      ⟨(compare_cube_domain _ _).2.1, (compare_cube_domain _ _).1.convex.isPreconnected⟩
      (TwoLevel.chainA_cube_subset 0 (by norm_num)) e hne
    have hA := hμ ω (cube 0 (-2)) hcube.measurableSet
    have h0 : ENNReal.ofReal (Matrix.trace (μ ω (cube 0 (-2)))) = 0 :=
      (traceMeasure_apply (hμ ω) hcube.measurableSet).symm.trans h0
    have hz := hA.trace_eq_zero_iff.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 h0) hA.trace_nonneg)
    rw [hz] at hpos
    simp [vecDot, matVecMul] at hpos
  · rw [show (1 / 8 : ENNReal) = ENNReal.ofReal (1 / 8) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 5 ≤ a / γ := (le_div_iff₀ hγ).2 (by
      linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).1 (hle.trans (min_le_right _ _))])
    calc _ ≤ 2 * Real.exp 1 * Real.exp (-5) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) (by positivity)
      _ = 2 * Real.exp (-1) ^ 4 := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]; norm_num
      _ ≤ 2 * (1 / 2) ^ 4 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) ?_ 4) (by norm_num)
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 / 8 := by norm_num

end ScalarMultifractal.One.Blocks
