module

public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
public import AnomalousScaling.Prelim.Defs.Rotation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A radial admissible shell profile (non-vacuity of AZ Assumptions 1.1–1.2)

SpontaneousStochasticity's own `standardShellProfile` is a product of one-dimensional bumps, so its Gaussian law is
only hyperoctahedrally invariant.  The radial profile `radialProfile d x = exp(-1/(1/16 - |x|²))` (supported in the
ball of radius `1/4`) is admissible and `O(d)`-invariant.
-/

public section

open Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity.Gaussian AnomalousScaling
open scoped ContDiff

namespace IntermittentField.NonVacuity

variable {d : ℕ}

/-- The radial profile `x ↦ exp(-1/(1/16 - |x|²))` (zero outside the ball of radius `1/4`). -/
@[expose] noncomputable def radialProfile (d : ℕ) (x : Vec d) : ℝ :=
  expNegInvGlue (1 / 16 - vecNormSq x)

/-- The radial profile is `O(d)`-invariant. -/
theorem radialProfile_orthogonal (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : radialProfile d (matVecMul R x) = radialProfile d x := by
  simp only [radialProfile, ← vecNorm_sq_eq_vecNormSq, vecNorm_matVecMul_orthogonal hR]

theorem contDiff_vecNormSq : ContDiff ℝ ∞ (fun x : Vec d => vecNormSq x) := by
  change ContDiff ℝ ∞ (fun x : Vec d => ∑ i, x i * x i)
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

/-- The radial profile is an admissible shell profile for `d ≥ 2`. -/
theorem isShellProfile_radialProfile (hd : 2 ≤ d) : IsShellProfile d (radialProfile d) where
  smooth := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_vecNormSq)
  ne_zero := by
    intro h
    have h0 := congrFun h 0
    have hv : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    simp only [radialProfile, hv, sub_zero, Pi.zero_apply] at h0
    exact (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 16)).ne' h0
  tsupport_subset := by
    have hcl : tsupport (radialProfile d) ⊆ {x | vecNormSq x ≤ 1 / 16} := by
      apply closure_minimal
      · intro x hx
        by_contra! h
        exact hx (expNegInvGlue.zero_of_nonpos (by simp only [Set.mem_ofPred_eq] at h; linarith))
      · exact isClosed_le contDiff_vecNormSq.continuous continuous_const
    intro x hx
    have h1 : vecNorm x ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq]; have := hcl hx; simp only [Set.mem_ofPred_eq] at this; linarith
    have h2 : vecNorm x ≤ 1 / 4 := abs_le_of_sq_le_sq' h1 (by norm_num) |>.2
    have h3 : (1 : ℝ) / 2 < Real.sqrt d := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    show vecNorm x < Real.sqrt d / 2
    linarith
  signedPerm_invariant R hR x := by
    simp only [radialProfile, ← vecNorm_sq_eq_vecNormSq,
      vecNorm_matVecMul_orthogonal ((Matrix.mem_orthogonalGroup_iff' _ _).2 hR.transpose_mul_self)]

end IntermittentField.NonVacuity
