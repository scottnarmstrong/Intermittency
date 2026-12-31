module

public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.pathDissipation

/-! # The rescaled running maximum

`𝖬̃_s = 3^{-n} 𝖬_{sτ_n}` (`e.L.rescaled`, `sections/01-statements.tex`): the statement of Theorem
3.18 writes the running maximum of `𝖬̃` over `[0, t₀]` as a supremum over real times `s ∈ [0, t₀]`;
this is the weighted `𝖬*_{t₀τ_n}` of `lllaw1_moments`. -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity
  MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- For `c ≥ 0`, `τ > 0` and `t₀ ≥ 0`: `c 𝖬*_{t₀τ} = sup_{s ∈ [0,t₀]} |c 𝖬_{sτ}|`. -/
theorem lllaw1_mul_pathMaxIncrement_eq (U : Set (Vec d)) (u : Vec d → ℝ) {c τ t₀ : ℝ} (hc : 0 ≤ c)
    (hτ : 0 < τ) (ht₀ : 0 ≤ t₀) (w : ContinuousPath (Vec d)) :
    ENNReal.ofReal c * pathMaxIncrement U u (t₀ * τ).toNNReal w =
      ⨆ s ∈ Set.Icc (0 : ℝ) t₀,
        ENNReal.ofReal |c * pathIncrement U u (s * τ).toNNReal w| := by
  unfold pathMaxIncrement
  have hmul : ∀ x : ℝ, ENNReal.ofReal c * ENNReal.ofReal |x| = ENNReal.ofReal |c * x| := fun x ↦ by
    rw [← ENNReal.ofReal_mul hc, abs_mul, abs_of_nonneg hc]
  simp_rw [ENNReal.mul_iSup, hmul]
  refine le_antisymm (iSup₂_le fun s' hs' ↦ ?_) (iSup₂_le fun s hs ↦ ?_)
  · have hs0 : 0 ≤ (s' : ℝ) / τ := div_nonneg s'.2 hτ.le
    have hs1 : (s' : ℝ) / τ ≤ t₀ := by
      rw [div_le_iff₀ hτ]
      have := hs'.2
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at this
      exact this
    refine le_iSup₂_of_le ((s' : ℝ) / τ) ⟨hs0, hs1⟩ ?_
    rw [div_mul_cancel₀ _ hτ.ne', Real.toNNReal_coe]
  · refine le_iSup₂_of_le (s * τ).toNNReal ⟨zero_le, Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_right hs.2 hτ.le)⟩ le_rfl

end LagrangianIntermittency.PathLaw
