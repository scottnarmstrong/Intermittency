module

public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Step.Tau.Basic

/-! Proof of the theorem `IntermittentField.exp_two_mul_height_and_bounds`
(`sections/01-statements.tex:70-87`, proof `sections/03-block.tex:7`). With `ϱ = ϱ_{l+2}` and
`E = e^{2t}`, `exp (2 H) = (ϱ + E)/(1 + ϱ)` is the convex combination of `1` and `E` with weights
`ϱ/(1+ϱ)` and `1/(1+ϱ)`; the bounds are AZ's `Tau.tau_bounds` and `Tau.tau_defect_bounds` for
`height = τ_{l+2}(m - l - 2)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem exp_two_mul_height_and_bounds (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (ν : ℝ) (_hν : 0 ≤ ν) (l m : ℤ) (hlm : l ≤ m - 2) :
    let t := γ * ((m : ℝ) - l - 2) * Real.log 3
    let ϱ := molecularRatio ν γ cstar (l + 2)
    Real.exp (2 * height ν γ cstar m l) = (ϱ + Real.exp (2 * t)) / (1 + ϱ) ∧
      max (t / (1 + ϱ)) (t - 1 / 2 * Real.log (1 + ϱ)) ≤ height ν γ cstar m l ∧
      height ν γ cstar m l ≤ t := by
  intro t ϱ
  have hg : (((m - l - 2).toNat : ℕ) : ℝ) = (m : ℝ) - l - 2 := by
    rw [show (((m - l - 2).toNat : ℕ) : ℝ) = (((m - l - 2).toNat : ℤ) : ℝ) from rfl,
      Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  have hϱ' : ∀ l : ℤ, molecularRatio ν γ cstar l =
      ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := fun _ ↦ rfl
  have hτ : ∀ (l : ℤ) (g : ℕ), tau ν γ cstar l g = 1 / 2 * Real.log
      ((molecularRatio ν γ cstar l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) /
        (1 + molecularRatio ν γ cstar l)) := fun _ _ ↦ rfl
  have hb := Tau.tau_bounds hcstar.1 hγ.1 hϱ' hτ (l + 2) (m - l - 2).toNat
  have hd := Tau.tau_defect_bounds hcstar.1 hγ.1 hϱ' hτ (l + 2) (m - l - 2).toNat
  have ht : Real.log 3 * γ * (((m - l - 2).toNat : ℕ) : ℝ) = t := by rw [hg]; ring
  rw [ht] at hb hd
  have hϱ : 0 ≤ ϱ := by
    have := hcstar.1; have := hγ.1
    dsimp only [ϱ, molecularRatio]; positivity
  have hE : (3 : ℝ) ^ (2 * γ * (((m - l - 2).toNat : ℕ) : ℝ)) = Real.exp (2 * t) := by
    rw [hg, Real.rpow_def_of_pos (by norm_num)]
    congr 1; dsimp only [t]; ring
  have hH : height ν γ cstar m l = 1 / 2 * Real.log ((ϱ + Real.exp (2 * t)) / (1 + ϱ)) := by
    simp only [height, tau, hE]; rfl
  have hh : height ν γ cstar m l = tau ν γ cstar (l + 2) (m - l - 2).toNat := rfl
  refine ⟨?_, max_le (by rw [hh]; exact hb.1) ?_, by rw [hh]; exact hb.2⟩
  swap
  · have := hd.2.trans (min_le_right _ _)
    rw [hh]; linarith
  have hE1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have := hγ.1
    have : (0 : ℝ) ≤ (m : ℝ) - l - 2 := by rw [← hg]; positivity
    positivity)
  rw [hH, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Real.exp_log (by positivity)]

end IntermittentField.Provider
