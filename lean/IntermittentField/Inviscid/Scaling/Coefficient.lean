module

public import IntermittentField.Inviscid.Bridge.Cutoff
public import IntermittentField.Inviscid.Scaling.Viscosity

/-! Exact covariance of the upper cutoff coefficient on the regularity event. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open Homogenization SpontaneousStochasticity
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

/-- The pullback of the coefficient at scale `m + k`, multiplied by `3 ^ (-γ * k)`,
is the scale-`m` coefficient in the dilated sample. -/
theorem ivscale_coeffField {d : ℕ} (M : ABKModel d) (hγ : 0 < M.gamma)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m k : ℤ)
    (ν : {v : ℝ // 0 < v}) (y : Vec d) :
    coeffField (ivscale_viscosity M.gamma k ν).1 m (Shell.dilate M.gamma k ω) y =
      (3 : ℝ) ^ (-M.gamma * (k : ℝ)) • coeffField ν.1 (m + k) ω ((3 : ℝ) ^ k • y) := by
  let j : OmegaReg d M.gamma := ⟨ω, hω⟩
  have hj : Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M := (Gauge.dilateOmegaReg k j).2
  have hstream := Gauge.cutoff_dilate_omegaReg hγ j k m y
  rw [ivbridge_coeffField_split _ m, ivbridge_cutoff_eq M hγ hj,
    ivbridge_coeffField_split ν.1 (m + k) ω, ivbridge_cutoff_eq M hγ hω, smul_add, smul_smul]
  exact congrArg (((ivscale_viscosity M.gamma k ν).1 • (1 : Mat d)) + ·) hstream

end IntermittentField
