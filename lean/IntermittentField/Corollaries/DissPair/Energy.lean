module

public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.Defs.Box

/-! # The energy density `μ_e = σ̄_m⁻¹ ν |∇u_m[e]|² dx` of Corollary 3.9(b) -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The density of `μ_e` for `ν > 0`: `σ̄_m⁻¹ ν |∇u_m[e]|²`. -/
@[expose] def dpairF [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    (x : Vec d) : ℝ :=
  (sigmaBar M m)⁻¹ * (M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x))

theorem dpairF_nonneg [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    (x : Vec d) : 0 ≤ dpairF M m e ω x := by
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have := vecNormSq_nonneg (solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x)
  exact mul_nonneg (inv_nonneg.2 hσ.le) (mul_nonneg M.nu_pos.le this)

theorem dpairF_integrableOn [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d)
    (ω : ℤ → ShellField d) : IntegrableOn (dpairF M m e ω) (cube 0 m) := by
  let U := cube (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1
  obtain ⟨F, _, hFg, _, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain 0 m).1
    (cube_isDomain 0 m) a ha e
  have hG : MemVectorL2 U (solutionGrad U (cube_isDomain 0 m) a ha e 0) :=
    F.grad_memVectorL2.ae_eq hFg
  exact ((compare_integrable_vecNormSq hG).const_mul M.nu).const_mul (sigmaBar M m)⁻¹

/-- `∫_Q f = |Q| e·𝕐_Q e` for a cube `Q ⊆ □_m`. -/
theorem dpairF_setIntegral [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    {c : Vec d} {l : ℤ} (hQ : cube c l ⊆ cube 0 m) :
    ∫ x in cube c l, dpairF M m e ω x =
      ((3 : ℝ) ^ l) ^ d * vecDot e (matVecMul (energyTensor M m (cube c l) ω) e) := by
  rw [vecDot_energyTensor M m c l hQ ω e, volumeAverage, ← TwoLevel.chain_volume_cube c l]
  have hv : 0 < (volume (cube c l)).toReal := ENNReal.toReal_pos (volume_cube_pos c l).ne'
    (volume_cube_lt_top c l).ne
  simp only [dpairF]
  rw [integral_const_mul]
  field_simp

end

end IntermittentField
