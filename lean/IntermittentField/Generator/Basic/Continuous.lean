module

public import IntermittentField.Frozen.Defs.generator

/-! # The generator of a `C²_c` function is bounded and continuous

`generator f` is a finite sum of continuous functions of `D²f`, so it is continuous with compact
support when `f` is `C²` with compact support; hence it is a bounded continuous function.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `generator f` is continuous for `f ∈ C²`. -/
theorem generator_continuous {r : ℕ} {f : (Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (generator f) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  unfold generator
  refine continuous_const.mul (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun e _ ↦ continuous_const.mul ?_)
  exact (h2.clm_apply (continuous_pi fun j ↦ (continuous_apply j).mul continuous_const)).clm_apply
    (continuous_pi fun j ↦ (continuous_apply j).mul continuous_const)

/-- `generator f` has compact support for `f ∈ C²_c`. -/
theorem generator_hasCompactSupport {r : ℕ} {f : (Fin r → Mat d) → ℝ}
    (hfc : HasCompactSupport f) : HasCompactSupport (generator f) := by
  have hK : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := (hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  refine HasCompactSupport.intro hK (fun U hU ↦ ?_)
  have h0 : fderiv ℝ (fderiv ℝ f) U = 0 := image_eq_zero_of_notMem_tsupport hU
  simp [generator, h0]

end

end IntermittentField
