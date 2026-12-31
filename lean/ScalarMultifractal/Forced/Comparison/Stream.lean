module

public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Prelim.Defs.Weighted
public import IntermittentField.Frozen.Defs.cubeError

/-! # The error and the shell size of a stream (Section 13)

Source: `sections/14-forced.tex:19` and `28-32`. Let `k` be a stream which contains the shells up to
every scale in use: a cutoff `k_m`, or the field with all shells. For the cube `V = x + □_r`, with
`k_r` the cutoff of the environment, `b_V = ν Id + k - (k - k_r)_V`, and `streamError` is the error
`ℰ_{1/32}(V; b_V, σ̄_r)`: it is `e(V; m)` for `k = k_m` and `e(V; ∞)` for the field with all shells.
For the cell `I = x + □_l` and the field `q` of the shells above `l + 2`, `shellFieldSize` is
`Z_I = d^{3/2} 3^{-γ(l+2)} (3^{l+2} ‖∇q‖ + 3^{2(l+2)} ‖∇²q‖)`, with the norms in `L^∞(W_I)`,
`W_I = x + □_{l+2}`. -/

public section

open Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The error `ℰ_{1/32}(V; b_V, σ̄_r)` of the stream `k` on `V = x + □_r`,
`b_V = ν Id + k - (k - k_r)_V`. -/
@[expose] noncomputable def streamError (M : ABKModel d) (k : Vec d → Mat d) (x : Vec d) (r : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  homogErrorS (1 / 32) 1 x r (fun y ↦ M.nu • (1 : Mat d) + k y -
    volumeAverageMat (cube x r) fun z ↦ k z - cutoffSum r ω z) (sigmaBar M r)

/-- `Z_I = d^{3/2} 3^{-γ(l+2)} (3^{l+2} ‖∇q‖_{L^∞(W_I)} + 3^{2(l+2)} ‖∇²q‖_{L^∞(W_I)})`,
`W_I = x + □_{l+2}`. For `q = k_0 - k_{l+2}` it is `Dimension.Local.upperShellSize`. -/
@[expose] noncomputable def shellFieldSize (γ : ℝ) (x : Vec d) (l : ℤ) (q : Vec d → Mat d) : ℝ :=
  (d : ℝ) ^ (3 / 2 : ℝ) *
    (skewSize ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l + 2) (cube x (l + 2)) q).toReal

theorem shellFieldSize_nonneg (γ : ℝ) (x : Vec d) (l : ℤ) (q : Vec d → Mat d)
    : 0 ≤ shellFieldSize γ x l q :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The size does not see constants. -/
theorem shellFieldSize_add_const (γ : ℝ) (x : Vec d) (l : ℤ) (q : Vec d → Mat d) (c : Mat d) :
    shellFieldSize γ x l (fun y ↦ q y + c) = shellFieldSize γ x l q := by
  have h : fderiv ℝ (fun y ↦ q y + c) = fderiv ℝ q := funext fun y ↦ fderiv_add_const c
  rw [shellFieldSize, shellFieldSize, skewSize, skewSize, h]

end ScalarMultifractal.Forced
