module

public import AZCondensed.Fresh.AppShell.UnitMoments
public import AZCondensed.Fresh.AppShell.PointwiseScaling
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Fresh.AppShell.Nested
import AZCondensed.Fresh.AppShell.NormMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Dimension-only pointwise moments for the interior of a one-shell cube. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.RealMoment Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

theorem unit_shell_operator_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (x : cube z (m : ℤ)),
      euclideanBall x.1 (1 / 8) ⊆ cube z (m : ℤ) →
      ∀ q : ℝ, 1 ≤ q →
      let X := fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z (m : ℤ) (ω 0) x)
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨C, A, hC, hA, h⟩ := one_shell_tensor_at_unit_entry_moment d hd
  let B := C * lpNorm (mollifierDilate (radialKernelScaled d (1 / 16)) 1) 2 volume + A
  have hB : 0 < B := add_pos_of_nonneg_of_pos (mul_nonneg hC.le lpNorm_nonneg) hA
  refine ⟨(d : ℝ) ^ 2 * B, by positivity, ?_⟩
  intro M γ cstar hM z m x hx q hq X
  have hp : 1 ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hm := (measurable_one_shell_tensor_at z (m : ℤ) x).comp (ShellField.measurable_shellCoordinate 0)
  obtain ⟨hi, hb⟩ := shell_matrix_operator_moment_of_entries hp hm
    (B := B * Real.sqrt q) (fun i k ↦ h M γ cstar hM z m x 1 one_pos le_rfl
      ((euclideanBall_subset_euclideanBall (by norm_num) (by norm_num)).trans hx) i k q hq)
  exact ⟨hi, hb.trans_eq (by rw [mul_assoc])⟩

omit [NeZero d] in
theorem shell_scaled_point_interior (z : Vec d) (m k : ℤ) (hkm : k ≤ m)
    (x : cube z m) (hx : ∀ a ∈ frontier (cube z m),
      (3 : ℝ) ^ m / 4 ≤ vecNorm (x.1 - a)) :
    euclideanBall ((3 : ℝ) ^ (-k) • x.1) (1 / 8) ⊆ cube ((3 : ℝ) ^ (-k) • z) (m - k) := by
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := zpow_pos (by norm_num) _
  let Q := cube z m
  let Q' := cube ((3 : ℝ) ^ (-k) • z) (m - k)
  have hc : Q = r • Q' := shell_cube_rescale z m k
  have hs : (3 : ℝ) ^ (-k) = r⁻¹ := zpow_neg _ _
  have hx' : r • ((3 : ℝ) ^ (-k) • x.1) = x.1 := by rw [hs, smul_inv_smul₀ hr.ne']
  have hb : euclideanClosedBall x.1 ((3 : ℝ) ^ m / 8) ⊆ Q :=
    shellInterior_closedBall_subset z m x hx (by positivity)
      (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m])
  intro y hy
  have hm : r • y ∈ Q := by
    apply hb
    change euclideanSqDist (r • y) x.1 ≤ ((3 : ℝ) ^ m / 8) ^ 2
    nth_rw 1 [← hx']
    rw [euclideanSqDist_smul_smul]
    have hrad : r * (1 / 8 : ℝ) ≤ (3 : ℝ) ^ m / 8 := by
      nlinarith only [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hkm]
    have hh : euclideanSqDist y ((3 : ℝ) ^ (-k) • x.1) ≤ (1 / 8 : ℝ) ^ 2 := le_of_lt hy
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hrad 2
  rw [hc, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_smul_smul₀ hr.ne'] at hm
  exact hm

/-- Equation (4.7). The interior value of the one-shell tensor has the scaled Gaussian moment bound
in Euclidean operator norm. -/
theorem eLpNorm_one_shell_tensor_le :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ x : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    ∀ q : ℝ, 1 ≤ q →
    AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
      (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun γ cstar M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨C, hC, h⟩ := unit_shell_operator_moment d hd
  refine ⟨C, hC, ?_⟩
  intro γ cstar M hM _ z m k hkm x hx q hq
  let z' := (3 : ℝ) ^ (-k) • z
  let x' : cube z' (m - k) := ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  let R (ω : ℤ → ShellField d) := ShellField.rescale a⁻¹ ((3 : ℝ) ^ k) (ω k)
  let Y (j : ShellField d) := matrixOperatorNorm (oneShellTensorAt z' (m - k) j x')
  have hY : Measurable Y := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (measurable_one_shell_tensor_at z' (m - k) x')
  have hR : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hm₀ := ShellField.measurable_shellCoordinate (d := d) 0
  have hLaw : Measure.map R M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
    simpa only [R, a, hM.1] using map_normalized_shell_eq_zero M k
  have hYlaw : IdentDistrib (Y ∘ R) (fun ω : ℤ → ShellField d ↦ Y (ω 0))
      M.P.toMeasure M.P.toMeasure :=
    ⟨(hY.comp hR).aemeasurable, (hY.comp hm₀).aemeasurable, by
      rw [← Measure.map_map hY hR, hLaw, Measure.map_map hY hm₀]
      rfl⟩
  have hnon : 0 ≤ m - k := sub_nonneg.2 hkm
  have hunit (l : ℤ) (hl : 0 ≤ l) (y : cube z' l)
      (hy : euclideanBall y.1 (1 / 8) ⊆ cube z' l) :
      eLpNorm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z' l (ω 0) y))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
    lift l to ℕ using hl
    exact (h M γ cstar hM z' l y hy q hq).2
  have hYb : eLpNorm (fun ω : ℤ → ShellField d ↦ Y (ω 0)) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt q) :=
    hunit (m - k) hnon x' (shell_scaled_point_interior z m k hkm x hx)
  have he (ω : ℤ → ShellField d) :
      oneShellTensorAt z m (ω k) x = a • oneShellTensorAt z' (m - k) (R ω) x' := by
    have hres := one_shell_tensor_at_rescale z m k a⁻¹ (ω k) x
    have hh := congrArg (a • ·) hres
    rw [smul_inv_smul₀ ha.ne'] at hh
    exact hh.symm
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  refine ⟨((measurable_one_shell_tensor_at z m x).comp
    (ShellField.measurable_shellCoordinate k)).aestronglyMeasurable, ?_⟩
  have hEq : (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z m (ω k) x)) =
      fun ω ↦ a * (Y ∘ R) ω := by
    funext ω
    rw [he, shell_matrix_operator_smul, abs_of_pos ha]
    rfl
  rw [hEq]
  change eLpNorm (a • (Y ∘ R)) (ENNReal.ofReal q) M.P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha.le, hYlaw.eLpNorm_eq]
  exact (mul_le_mul_right hYb (ENNReal.ofReal a)).trans_eq (by
    rw [← ENNReal.ofReal_mul ha.le, mul_comm a])

end AZCondensed
