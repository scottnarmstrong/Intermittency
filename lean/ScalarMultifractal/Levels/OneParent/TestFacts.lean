module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import ScalarMultifractal.Levels.OneParent.Regions
public import ScalarMultifractal.Levels.Parent.GlobalTests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Corollaries.DissPair.Avg
import QuenchedIntermittency.Lower.Cells.Index
import QuenchedIntermittency.Lower.Main.SigmaRatio

/-!
# The global tests and the ratios of the diffusivities at the scales of one parent

Source: `sections/07-levels.tex:96-118` (proof of Proposition 7.5).
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The coefficient test at the points of all coarser grids. -/
theorem CoefficientTest.le_of_grid [NeZero d] {M : ABKModel d} {C : ℝ} {m : ℕ} {ω : ℤ → ShellField d} (h : CoefficientTest M 0 C m ω) {k₀ i : ℤ}
    {w : Fin d → ℤ} (hk : childScale m ≤ k₀) (hi : childScale m ≤ i) (hi0 : i ≤ 0) (hw : latticePt k₀ w ∈ cube 0 0) :
    1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ C * ((m : ℝ) + 1) ^ 12 := by
  have e : latticePt (childScale m - ((0 : ℕ) : ℤ)) (0 + dcScale (childScale m) k₀ w) = latticePt k₀ w := by
    rw [Nat.cast_zero, sub_zero, latticePt_add_lowShift hk, latticePt_zero, add_zero]
  have h1 := h i (by rw [Finset.mem_Icc, Nat.cast_zero, sub_zero]; exact ⟨hi, hi0⟩) (0 + dcScale (childScale m) k₀ w)
    (IntermittentField.mem_cellIndex_iff_cube.2 (by rw [e]; exact hw))
  rwa [e] at h1

/-- The cube of scale `l̄ + 2` around a point of a cell near a surface lies in `81 I`. -/
theorem cube_testCutoff_subset (hd : 1 ≤ d) {c P : Vec d} {m j : ℕ} (hj : j ≤ m) {z : Fin d → ℤ} (hz : z ∈ nearCells c m j)
    (hP : P ∈ cube (latticePt (boxScale d m) z) (boxScale d m)) : cube P (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt] at hx hP ⊢
  have h1 := zpow_boxScale_le_cell hd m
  have h2 := surfaceRadius_le hj
  have h3 := (abs_le.1 (mem_nearCells_iff.1 hz)).2
  have h4 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
  have h6 : 2000 * (3 : ℝ) ^ testCutoff d m ≤ (3 : ℝ) ^ (-(m : ℤ)) := by
    refine le_trans ?_ (zpow_testCutoff_le hd m)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h7 : (1 : ℝ) ≤ d * (m + 1) := one_le_mul_of_one_le_of_one_le hd' (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h8 : (0 : ℝ) < (3 : ℝ) ^ testCutoff d m := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h7 h8.le]
  have h5 := norm_add₃_le (a := x - P) (b := P - latticePt (boxScale d m) z) (c := latticePt (boxScale d m) z - c)
  rw [show x - P + (P - latticePt (boxScale d m) z) + (latticePt (boxScale d m) z - c) = x - c by abel] at h5
  rw [zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at hx
  rw [show (4 : ℤ) - m = -(m : ℤ) + 4 by ring, zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num]
  linarith

/-- **The ratios of the diffusivities.** -/
theorem exists_sigma_ratios (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') ∧ ∀ m : ℕ, childScale m ≤ boxScale d m →
        sigmaBar M (2 - (m : ℤ)) ≤ 6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * sigmaBar M (boxScale d m + 1) ∧
        (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) ≤ 6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * sigmaBar M (childScale m) ∧
        (molecularRatio M.nu γ cstar (childScale m + 2) ≤ 1 → sigmaBar M (childScale m + 2) ≤
          6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2)) := by
  obtain ⟨_, γ₁, -, hγ₁, H₁⟩ := Root.sigmaBar_root_bounds d hcstar.1
  obtain ⟨γ₂, hγ₂, H₂⟩ := qilowC_sigma_scales d hd hcstar
  refine ⟨min 1 (min γ₁ γ₂), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h1, h2, h3⟩ := hle
  have hg : M.gamma = γ := hM.1
  have hR (l l' : ℤ) (hl : l ≤ l') : sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l := by
    have h := (H₁ M hM.2.1 (hg ▸ h2) l l' hl).2.2.1
    rw [hg] at h
    push_cast
    change 2 * sigmaBar M l' ≤ _ * sigmaBar M l at h
    linarith
  obtain ⟨hmono, H₂⟩ := H₂ γ hγ h3 M hM hrot
  have hσ (i : ℤ) : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  refine ⟨hmono, fun m hnv ↦ ?_⟩
  have hv : boxScale d m + 2 ≤ -(m : ℤ) := by have := boxScale_le d m; have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  set X : ℝ := (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) with hX
  have hX1 : 1 ≤ X := one_le_zpow₀ (by norm_num) (by omega)
  have hpow {t : ℤ} (ht : 0 ≤ t) : (3 : ℝ) ^ (γ * (t : ℝ)) ≤ (3 : ℝ) ^ t := by
    have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_of_le_one_left ht' h1)
  refine ⟨?_, ?_, fun hmol ↦ ?_⟩
  · refine (hR (boxScale d m + 1) (2 - m) (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (hσ _).le)
    have h4 := hpow (t := 2 - (m : ℤ) - (boxScale d m + 1)) (by omega)
    have h5 : (3 : ℝ) ^ (2 - (m : ℤ) - (boxScale d m + 1)) = 3 * X := by
      rw [show 2 - (m : ℤ) - (boxScale d m + 1) = 1 + (-(m : ℤ) - boxScale d m) by ring, zpow_add₀ three_ne_zero, zpow_one]
    linarith
  · have h4 := hR (childScale m) (boxScale d m + 2) (by omega)
    calc _ ≤ (3 : ℝ) ^ (-(γ * parentDepth m)) * (2 * (3 : ℝ) ^ (γ * ((boxScale d m + 2 - childScale m : ℤ) : ℝ)) * sigmaBar M (childScale m)) := by gcongr
      _ = 2 * (3 : ℝ) ^ (γ * ((boxScale d m + 2 + m : ℤ) : ℝ)) * sigmaBar M (childScale m) := by
          rw [show (3 : ℝ) ^ (γ * ((boxScale d m + 2 + m : ℤ) : ℝ)) = (3 : ℝ) ^ (-(γ * parentDepth m)) *
            (3 : ℝ) ^ (γ * ((boxScale d m + 2 - childScale m : ℤ) : ℝ)) by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              unfold childScale
              push_cast
              ring]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (hσ _).le
          have h5 : (3 : ℝ) ^ (γ * ((boxScale d m + 2 + m : ℤ) : ℝ)) ≤ 1 := by
            refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hγ.le ?_)
            exact_mod_cast (by omega : boxScale d m + 2 + m ≤ 0)
          linarith
  · have h4 := H₂ 1 zero_le_one (childScale m + 2) (boxScale d m + 2) (by omega) hmol
    have h5 : 1 / 3 ≤ 1 / (2 * Real.sqrt (1 + 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : Real.sqrt (1 + 1) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      exact (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq (by norm_num)
    have h6 : (3 : ℝ) ^ (γ * ((boxScale d m + 2 - (childScale m + 2) : ℤ) : ℝ)) * sigmaBar M (childScale m + 2) ≤ 3 * sigmaBar M (boxScale d m + 2) := by
      have h7 : 1 / 3 * ((3 : ℝ) ^ (γ * ((boxScale d m + 2 - (childScale m + 2) : ℤ) : ℝ)) * sigmaBar M (childScale m + 2)) ≤
          sigmaBar M (boxScale d m + 2) := by
        refine le_trans ?_ h4
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 (by have := hσ (childScale m + 2); positivity)
      linarith
    have h8 := hpow (t := -(m : ℤ) - boxScale d m) (by omega)
    calc sigmaBar M (childScale m + 2) = (3 : ℝ) ^ (-(γ * parentDepth m)) * (3 : ℝ) ^ (γ * ((-(m : ℤ) - boxScale d m : ℤ) : ℝ)) *
          ((3 : ℝ) ^ (γ * ((boxScale d m + 2 - (childScale m + 2) : ℤ) : ℝ)) * sigmaBar M (childScale m + 2)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          have e : -(γ * parentDepth m) + γ * ((-(m : ℤ) - boxScale d m : ℤ) : ℝ) + γ * ((boxScale d m + 2 - (childScale m + 2) : ℤ) : ℝ) = 0 := by
            unfold childScale
            push_cast
            ring
          rw [e, Real.rpow_zero, one_mul]
      _ ≤ (3 : ℝ) ^ (-(γ * parentDepth m)) * X * (3 * sigmaBar M (boxScale d m + 2)) := by
          have := hσ (childScale m + 2)
          gcongr
      _ ≤ _ := by
          have h9 : 0 ≤ (3 : ℝ) ^ (-(γ * parentDepth m)) * X * sigmaBar M (boxScale d m + 2) := by have := hσ (boxScale d m + 2); positivity
          linarith

end ScalarMultifractal.Levels.OneParent
