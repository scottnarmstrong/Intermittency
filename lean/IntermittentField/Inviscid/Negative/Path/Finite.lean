module

public import IntermittentField.Inviscid.Coarse.Moments
import AnomalousScaling.Prelim.Pullback.Ellipticity
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# `K_{a,ν}` is a measurable random variable, finite almost surely

`sections/07-inviscid.tex:134-148`. `K_{a,ν}` is a countable supremum of measurable terms (one for
each cell of each `𝒞_n(D)`), and its first moment is finite (`ivcoarse_moments`), so it is finite
almost surely: the hypothesis `K_{a,ν} ≠ ⊤` of `ivneg_negative` holds for almost every `ω`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `K_{a,ν}` is measurable in the shells `ω`. -/
theorem ivneg_measurable_K (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) :
    Measurable (ivcoarse_K M a ν) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  unfold ivcoarse_K
  have hlow (x : Vec d) (n : ℤ) : Measurable fun ω ↦
      lowerEllipticity (1 / 4) (.finite 2) 1 x n (coeffField ν.1 0 ω).toFun :=
    (measurable_ellipticity_of (A := fun ω ↦ (coeffField ν.1 0 ω).toFun) ν.2 (one_mem _)
      (fun ω i j ↦ (continuous_coeffField ν.1 0 ω).matrix_elem i j) (coeffField_add_swap ν.1 0)
      (fun y _ i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField ν.1 0))
      (fun ω ↦ by
        rw [compare_rotCube_one]
        exact coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain x n).2.1) _ _).1
  refine Measurable.const_add (Measurable.iSup fun n ↦ Measurable.iSup_Prop _
    (Measurable.iSup fun z ↦ Measurable.iSup_Prop _ ?_)) _
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (hlow _ n).inv)

/-- **`K_{a,ν} < ∞` almost surely** (the event of `ivneg_negative`), for `γ ≤ γA`, `a > γ`. -/
theorem ivneg_K_ae_ne_top (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ν : {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure, ivcoarse_K M a ν ω ≠ ⊤ := by
  obtain ⟨γA, hγA, h⟩ := ivcoarse_moments d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hγle a hγa M hM hrot ν ↦ ?_⟩
  obtain ⟨C, hC⟩ := h γ hγ hγle a hγa 1 le_rfl
  have := hC M hM hrot ν
  simp only [ENNReal.rpow_one] at this
  exact (ae_lt_top (ivneg_measurable_K M a ν) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)).mono
    fun _ h ↦ h.ne

end IntermittentField
