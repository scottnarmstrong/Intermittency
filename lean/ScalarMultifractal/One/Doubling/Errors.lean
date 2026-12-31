module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.One.Blocks.Scales
public import ScalarMultifractal.One.Blocks.Tests
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.One.Blocks.ErrorCount
import ScalarMultifractal.ExceptionalLeaves.UpperShells

/-! # The tests on the original sample along a chain (Section 14.1, Step 6b)

Source: `sections/14b-one.tex:166-184`. Along a chain of `N = 200 k` blocks, at most `N/100` cells fail
the error tests (T1), and at most `N/100` have a large upper shell `Z⁺`, except with probability
`C e^{-k}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Dimension.Local (upperShellSize)
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

open Blocks

variable {d : ℕ}

open Classical in
/-- **The cells with a large upper shell.** -/
theorem exists_upperShell_count (d : ℕ) [NeZero d] : ∃ t : ℝ, 0 < t ∧ ∀ (γ cstar : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → ∀ (b g : ℕ) (x : Vec d) (k : ℕ),
      M.P.toMeasure {ω | 200 * k < 100 * {j ∈ Finset.range (200 * k) | t < upperShellSize γ
        (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j) ω}.card} ≤
        ENNReal.ofReal (Real.exp (-k)) := by
  obtain ⟨c, hc, H⟩ := ExceptionalLeaves.exists_upperShell_gaussian d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  refine ⟨Real.sqrt (200 * d ^ 3 / c), by positivity, fun γ cstar M hM b g x k ↦ ?_⟩
  set t := Real.sqrt (200 * d ^ 3 / c)
  have ht : c / d ^ 3 * t ^ 2 = 200 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  set N := 200 * k
  have hle (j : ℕ) : blockScale b g j ≤ -2 := by
    have : (0 : ℤ) ≤ (j : ℤ) * ((b + g + 3 : ℕ) : ℤ) := by positivity
    simp only [blockScale, blockTop]
    linarith [Int.natCast_nonneg (b + 2 + g)]
  have h := (H γ cstar M hM ((Finset.range N).image (blockScale b g))
    (fun l hl ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl; exact hle j) (fun l ↦ cellOf l x) x
    fun l _ ↦ Cells.mem_closure_cube_cellOf l x).2 (N / 100 + 1) t (Real.sqrt_nonneg _)
  rw [Finset.card_image_of_injective _ (blockScale_injective b g), Finset.card_range] at h
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans ?_)
  · rw [Set.mem_ofPred_eq, Finset.filter_image, Finset.card_image_of_injective _ (blockScale_injective b g)]
    have : N < 100 * _ := hω
    omega
  · have h2 : (2 : ℝ≥0∞) ^ N = ENNReal.ofReal (2 ^ N) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (N : ℝ) ≤ 100 * ((N / 100 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h4 : (2 : ℝ) ^ N ≤ Real.exp N := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) N
    have h5 : (N : ℝ) = 200 * k := by simp [N]
    calc _ ≤ Real.exp N * Real.exp (-(2 * N)) := by
          refine mul_le_mul h4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
          have : c / d ^ 3 * (((N / 100 + 1 : ℕ) : ℝ) * t ^ 2) = 200 * ((N / 100 + 1 : ℕ) : ℝ) := by
            rw [← ht]; ring
          linarith
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

end ScalarMultifractal.One.Doubling
