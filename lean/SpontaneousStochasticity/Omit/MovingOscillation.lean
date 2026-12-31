module

public import SpontaneousStochasticity.Omit.MeanFree
public import SpontaneousStochasticity.Omit.MovingValueMoment
public import SpontaneousStochasticity.Omit.MovingGradientMoment
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # The normalized oscillation of the exact expansion difference -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The moving-window value error and the moving gradient bound add to
a common order-six bound for the mean-free expansion remainder. -/
theorem exists_omission_moving_oscillation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      (b : ℤ) {V G : Ω → ℝ} (_hV : MemLp V 6 μ) (_hG : MemLp G 6 μ) {A B : ℝ}
      (_hA : 0 ≤ A) (_hB : 0 ≤ B)
      (_hVn : eLpNorm V 6 μ ≤ ENNReal.ofReal A) (_hGn : eLpNorm G 6 μ ≤ ENNReal.ofReal B),
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ b)
      ∃ M : Ω → ℝ, MemLp M 6 μ ∧ eLpNorm M 6 μ ≤ ENNReal.ofReal (A + C * B) ∧
        ∀ ω (u v : H1Function U),
          (3 : ℝ) ^ (-b) * normalizedL2On U (fun x => u.toFun x - v.toFun x) ≤ V ω →
          normalizedL2On U (fun x => ‖HilbertVec.ofVec (v.grad x)‖) ≤ G ω →
          (3 : ℝ) ^ (-b) * normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤ M ω := by
  obtain ⟨C, hC, HC⟩ := exists_omission_scalar_oscillation_gradient_bound d
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ b V G hV hG A B hA hB hVn hGn U
  let M := V + C • G
  refine ⟨M, hV.add (hG.const_smul C), ?_, ?_⟩
  · have H : eLpNorm M 6 μ ≤ eLpNorm V 6 μ + eLpNorm (C • G) 6 μ := eLpNorm_add_le (by norm_num)
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC.le] at H
    exact H.trans ((add_le_add hVn (mul_le_mul' le_rfl hGn)).trans_eq (by
      rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add hA (mul_nonneg hC.le hB)]))
  intro ω u v hv hg
  have hr : 0 < (3 : ℝ) ^ b := by positivity
  have hvo : volume U = ENNReal.ofReal (((3 : ℝ) ^ b) ^ d) := Classical.volume_openCube_side _ hr
  have hpos : 0 < volume U := by rw [hvo]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hc := omission_centered_oscillation_le hpos (hvo.trans_ne ENNReal.ofReal_ne_top) u.memL2 v.memL2
  have hpo := (HC 0 ((3 : ℝ) ^ b) hr v).trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hC.le hr.le))
  have hr' : (0 : ℝ) ≤ 3 ^ (-b) := by positivity
  refine (mul_le_mul_of_nonneg_left hc hr').trans ?_
  rw [mul_add]
  apply add_le_add hv
  refine (mul_le_mul_of_nonneg_left hpo hr').trans_eq ?_
  change (3 : ℝ) ^ (-b) * (C * 3 ^ b * G ω) = C * G ω
  rw [zpow_neg]
  field_simp [hr.ne']

end SpontaneousStochasticity.Omit
