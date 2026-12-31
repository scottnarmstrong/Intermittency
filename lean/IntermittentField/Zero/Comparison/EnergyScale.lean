module

public import IntermittentField.Zero.Comparison.Defs
public import IntermittentField.Inviscid.Scaling.Cells
public import IntermittentField.Zero.Comparison.Scale
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Model.Core.Facts

/-! # Scaling of the energy-tensor error (09:4)

For `ω` in the regularity event, and `μ`, `μ₀` energy measures at the scales `m` and `0` related by
(e.A.measure.scaling), the error `𝕐_Q^{(m,ν)}(ω) − |Q|⁻¹ μ(ω)(Q)` of a cell `Q ⊆ □_m` is the error at
scale `0` of the dilated cell, in the dilated sample and at the viscosity `ν' = 3^{-γm} ν`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A cell of `□_m` dilates by `3^{-m}` into a cell of `□_0`. -/
theorem zcomp_cube_sub {c : Vec d} {n m : ℤ} (hQ : cube c n ⊆ cube 0 m) :
    cube (((3 : ℝ) ^ m)⁻¹ • c) (n - m) ⊆ cube 0 0 := by
  have h0 := AnomalousScaling.Fresh.zero_cube_dilation (d := d) 0 m
  rw [zero_add] at h0
  rw [← zcomp_smul_cube c n m, h0] at hQ
  exact (Set.smul_set_subset_smul_set_iff₀ (zpow_pos (by norm_num) m).ne').1 hQ

/-- The error of the energy tensor at the outer scale `m` is the error at the outer scale `0` of the
dilated cell, in the dilated sample, at the viscosity `ν' = 3^{-γm} ν`. -/
private theorem energy_scale {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hγ : 0 < γ) {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m : ℤ)
    (μ μ₀ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
      μ ω ((3 : ℝ) ^ m • E) = (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (Shell.dilate γ m ω) E)
    (c : Vec d) (n : ℤ) (hQ : cube c n ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) :
    let ν' := ivscale_viscosity γ m ν
    let c' : Vec d := ((3 : ℝ) ^ m)⁻¹ • c
    energyTensor { M with nu := ν.1, nu_pos := ν.2 } m (cube c n) ω -
        (volume (cube c n)).toReal⁻¹ • μ ω (cube c n) =
      energyTensor { M with nu := ν'.1, nu_pos := ν'.2 } 0 (cube c' (n - m)) (Shell.dilate γ m ω) -
        (volume (cube c' (n - m))).toReal⁻¹ • μ₀ (Shell.dilate γ m ω) (cube c' (n - m)) := by
  intro ν' c'
  have hcube := zcomp_smul_cube c n m
  have hsub : cube c' (n - m) ⊆ cube 0 0 := zcomp_cube_sub hQ
  have hME : IsShellModel { M with nu := ν.1, nu_pos := ν.2 } γ cstar := hM
  have hT := ivscale_energyTensor { M with nu := ν.1, nu_pos := ν.2 } hME hc hγ hω 0 m
    (show cube c' (n - m) ⊆ cube 0 0 from hsub)
  rw [zero_add, zcomp_smul_cube] at hT
  have hμ' := hμ (cube c' (n - m)) (measurableSet_cube _ _) (hsub.trans subset_closure)
  rw [hcube] at hμ'
  have hV := zcomp_volume_cube c n m
  have hV' : 0 < (volume (cube c' (n - m))).toReal := by
    rw [chain_volume_cube]; positivity
  have h3 : (3 : ℝ) ^ ((d : ℤ) * m) = ((3 : ℝ) ^ m) ^ d := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  have key : ∀ V : ℝ, 0 < V → (((3 : ℝ) ^ m) ^ d * V)⁻¹ * ((3 : ℝ) ^ m) ^ d = V⁻¹ := fun V hV ↦ by
    have : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
    field_simp
  rw [hT, hμ', smul_smul, hV, h3, key _ hV']

/-- The error `‖𝕐_Q^{(m,ν)} − |Q|⁻¹ μ(Q)‖` of the cell `(n, y)` at the outer scale `m` is the error
of the cell `(n - m, y)` at the outer scale `0`, in the dilated sample, at the viscosity
`ν' = 3^{-γm} ν`, for `ω` in the regularity event and `μ₀` the energy measure at scale `0` linked to
`μ` by (e.A.measure.scaling). -/
theorem zcomp_errY_scale {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hγ : 0 < γ) {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m : ℤ)
    (μ μ₀ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
      μ ω ((3 : ℝ) ^ m • E) = (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (Shell.dilate γ m ω) E)
    (n : ℤ) (y : Fin d → ℤ) (hQ : cube (latticePt n y) n ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) :
    zcomp_errY M m μ (n, y) ν ω =
      zcomp_errY M 0 μ₀ (n - m, y) (ivscale_viscosity γ m ν) (Shell.dilate γ m ω) := by
  have h := energy_scale M hM hc hγ hω m μ μ₀ hμ (latticePt n y) n hQ ν
  rw [zcomp_latticePt] at h
  exact congrArg matrixOperatorNorm h

end IntermittentField
