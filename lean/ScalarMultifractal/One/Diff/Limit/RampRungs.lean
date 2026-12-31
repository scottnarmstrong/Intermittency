module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Diff.Core.RungSum
public import ScalarMultifractal.One.Diff.Core.StepConstants
public import ScalarMultifractal.One.Diff.Limit.RampStep
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.One.Diff.Limit.RampRung
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The rungs `j ≥ 1` of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:554`. The bounds of the ladder for one cell, with `K_e = M²`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- **The rungs `j ≥ 1`** and the event that all the rungs are bad, for one cell. -/
theorem exists_ramp_rung_pos (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C c G₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ (G : BlockGrid) (l : ℤ) (x : Vec d), G₀ ≤ c * G.M → ‖x‖ ≤ 1 / 4 →
    ∀ j : ℕ, rung l d₁ j ≤ topScale d₁ (d₁ + 4) G.r →
    (∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M ∩
        firstGood M γ d₁ x l ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M) j).indicator 1 ω *
          viscousMeasure M ω none (cube x (rung l d₁ j)) ∂completedLaw M ≤
      ENNReal.ofReal (C * ladderSize c₂ G.M ^ 12 * Real.exp (-(c * G.M * j))) *
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          viscousMeasure M ω none (exreplAnnulus x (rung l d₁ j)) ∂completedLaw M) ∧
    (rung l d₁ j = topScale d₁ (d₁ + 4) G.r →
      ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M ∩ {ω | ∀ m < j,
          ω ∉ goodRung M γ d₁ x ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M) (rung l d₁ m)}).indicator 1 ω *
            viscousMeasure M ω none (cube 0 0) ∂completedLaw M ≤
        ENNReal.ofReal (Real.exp (-(c * G.M * j / 2))) *
          (∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M) ^ (1 / 2 : ℝ)) := by
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_ladder_step d hd hcstar
  refine ⟨γ₂, hγ₂, fun d₁ hd₁ c₂ hc₂ ↦ ?_⟩
  obtain ⟨c, G₀, C, hc, hG₀, hC, H₂⟩ := H₂ d₁ hd₁
  refine ⟨C, min c (c / (40 * c₂)), G₀, zero_lt_one.trans_le hC, by positivity,
    fun γ M hM hrot hγ G l x hG hx j hj ↦ ?_⟩
  have hm0 : (0 : ℝ) ≤ G.M := Nat.cast_nonneg _
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  have hrate1 : min c (c / (40 * c₂)) * G.M ≤ c * Real.sqrt ((G.M : ℝ) ^ 2) := by
    rw [Real.sqrt_sq hm0]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hm0
  have hrate2 : min c (c / (40 * c₂)) * G.M ≤ c * shellThreshold c₂ G.M ^ 2 := by
    rw [shellThreshold, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0).trans_eq (by ring)
  obtain ⟨h1, h2⟩ := H₂ γ M hM hrot hγ x l j (hj.trans (by lia)) _ _ _ (Real.sqrt_nonneg _) hG hrate1 hrate2
  constructor
  · refine (lintegral_mono fun ω ↦ ?_).trans (h1 (cube_rung_subset hx (hj.trans htop3))
      ((topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1) ?_)
    · rw [Set.inter_indicator_one, Pi.mul_apply]; exact le_rfl
    · have h3 := measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M x hj
      let : MeasurableSpace (ℤ → ShellField d) := ladderSigma M d₁ x (rung l d₁ j)
      exact (measurable_one (α := ℝ≥0∞)).indicator h3
  · intro hJ
    refine h2 (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M) fun ω hω ↦ ?_
    rw [hJ]
    exact ladderShell_le_of_topEvent (cube_rung_subset hx htop3) hω

end ScalarMultifractal.One.Diff.Limit
