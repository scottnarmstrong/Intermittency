module

public import IntermittentField.Frozen.Defs.unitShell
public import AnomalousScaling.Exports.ShellPolish
public import IntermittentField.Second.Dirichlet.Linear

/-! # Unit shells in the coordinates of `D`

`sections/01-statements.tex:411` and `10-second.tex:9-11`. A shell is a `C²` antisymmetric matrix
field, so is `x ↦ J^{[k]}(3^k x) = 3^{-γ(m-k)} j_{m-k}(3^m x)`, with the expected scaling of its
derivatives.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions
open scoped Matrix Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `J^{[k]}(3^k x) = 3^{-γ(m-k)} j_{m-k}(3^m x)`. -/
theorem sodir_unitShell_eq (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (x : Vec d) :
    unitShell γ m k ω ((3 : ℝ) ^ k • x) =
      (3 : ℝ) ^ (-(γ * ((m : ℝ) - k))) • ω (m - k) ((3 : ℝ) ^ m • x) := by
  rw [unitShell, smul_smul, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 3
  rw [sub_add_cancel]

/-- `J^{[k]}(3^k ·)` is `C²`. -/
theorem sodir_unitShell_contDiff (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) :
    ContDiff ℝ 2 (fun x : Vec d ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)) := by
  simp only [sodir_unitShell_eq]
  exact ((ω (m - k)).contDiff_two.comp (contDiff_const_smul _)).const_smul _

/-- `J^{[k]}(3^k ·)` is antisymmetric. -/
theorem sodir_unitShell_skew (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (x : Vec d) :
    (unitShell γ m k ω ((3 : ℝ) ^ k • x)).transpose = -unitShell γ m k ω ((3 : ℝ) ^ k • x) := by
  rw [sodir_unitShell_eq]
  ext i j
  simp [(ω (m - k)).skew_entry _ j i]



/-- The shell fields `J^{[k]}(3^k ·) e` of §13 are in `L²(D; ℝ^d)`, so `shellResponseGrad` of them is
the genuine `∇𝓡(J e)` (`sodir_ae_eq`), never the junk value. -/
theorem sodir_unitShell_memLp (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (e : Vec d) :
    MemLp (fun x : Vec d ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x) *ᵥ e) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
  sodir_memLp_of_continuous ((sodir_unitShell_contDiff γ m k ω).continuous.matrix_mulVec continuous_const)

end

end IntermittentField
