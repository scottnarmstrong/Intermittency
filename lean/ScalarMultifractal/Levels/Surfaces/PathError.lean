module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Paths
public import ScalarMultifractal.Levels.Surfaces.ShellEvent
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.CountA.Transfer
import AnomalousScaling.Root.Defs.Sigma

/-!
# The error of one cube at the cutoffs `l̄` and `0` (Section 7.2)

`sections/07-levels.tex:47-49`. On `S_I`, for large `m`, a cube of scale at most `v` whose error for the cutoff `l̄` is at
most `ε/2` has error at most `ε` for the cutoff `0`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

/-- `A m 3^{-(l̄-i)/2} ≤ η 3^{-(l̄-i)/8}` for `i ≤ v` and large `m`. -/
theorem eventually_mul_rpow_le (d : ℕ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ i : ℤ, i ≤ boxScale d m →
      A * m * (3 : ℝ) ^ (-(((testCutoff d m : ℝ) - i) / 2)) ≤ η * (3 : ℝ) ^ (-((testCutoff d m - i : ℤ) : ℝ) / 8) := by
  filter_upwards [eventually_ge_atTop ⌈A / η⌉₊] with m hm i hi
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : A ≤ η * ((m : ℝ) + 1) := by
    rw [← div_le_iff₀' hη]
    exact ((Nat.le_ceil _).trans (Nat.cast_le.2 hm)).trans (by linarith)
  have hgap := logb_le_testCutoff_sub_boxScale d m
  have hi' : (i : ℝ) ≤ boxScale d m := by exact_mod_cast hi
  have hl0 : 0 ≤ Real.logb 3 ((m : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h2 : ((m : ℝ) + 1) ^ 2 ≤ (3 : ℝ) ^ (3 / 8 * ((testCutoff d m : ℝ) - i)) := by
    calc ((m : ℝ) + 1) ^ 2 = (3 : ℝ) ^ (Real.logb 3 ((m : ℝ) + 1) * 2) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h0]
          exact (Real.rpow_natCast _ 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e : (3 : ℝ) ^ (-((testCutoff d m - i : ℤ) : ℝ) / 8) =
      (3 : ℝ) ^ (3 / 8 * ((testCutoff d m : ℝ) - i)) * (3 : ℝ) ^ (-(((testCutoff d m : ℝ) - i) / 2)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc A * m ≤ η * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by gcongr; linarith
    _ = η * ((m : ℝ) + 1) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- A cube below a single marked scale keeps its centre, so its error does not see the mark. -/
private theorem pathError_singleton [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {t i : ℤ} (h : i < t + 2) (l : ℤ) :
    pathCentre {t} i x = x ∧ pathError M.nu (sigmaBar M) {t} 1 ω x i l = pathError M.nu (sigmaBar M) ∅ 1 ω x i l := by
  have e : ({t} : Finset ℤ).filter (· + 2 ≤ i) = ∅ := Finset.filter_eq_empty_iff.2 fun s hs ↦ by
    rw [Finset.mem_singleton.1 hs]
    omega
  have hc : pathCentre {t} i x = x := by simp only [pathCentre, e, Finset.not_nonempty_empty, dite_false]
  exact ⟨hc, by simp only [pathError, hc, pathCentre_empty]⟩

/-- On `S_I` the increment of the cutoffs `l̄` and `0` is small in every cube of scale at most `v`. -/
private theorem exists_skewSize_small (d : ℕ) (hd : 1 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
      ∀ (c : Vec d), ∀ ω ∈ shellEvent M.gamma c m, Cutoff.LowerTailGood ω → ∀ x : Vec d,
      cube x (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) → ∀ i ≤ boxScale d m,
        (skewSize (sigmaBar M i) i (cube x i) fun z ↦ coeffField M.nu 0 ω z - coeffField M.nu (testCutoff d m) ω z).toReal ≤
          η * (3 : ℝ) ^ (-((testCutoff d m - i : ℤ) : ℝ) / 8) := by
  obtain ⟨_, γ₁, -, hγ₁, hσ⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨min γ₁ (1 / 2), by positivity, fun η hη ↦ ?_⟩
  filter_upwards [eventually_mul_rpow_le d (30 * (2 * (√cstar)⁻¹)) hη] with m hm M hcs hγ c ω hω hgood x hx i hi
  obtain ⟨hγ₁, hγ₂⟩ := le_min_iff.1 hγ
  refine (toReal_skewSize_le_of_mem_shellEvent hγ₂ hd hω hgood (hi.trans (boxScale_le d m)) hx M.nu (Annealed.sigmaBar M i).2 ?_).trans (hm i hi)
  have h1 : √M.gamma ≤ 1 := Real.sqrt_le_one.2 (hγ₂.trans (by norm_num))
  have h2 := (hσ M hcs hγ₁ i i le_rfl).1.trans (mul_le_of_le_one_right (by positivity) h1)
  rwa [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]

/-- **(T1) at the cutoff `0`** on the event `S_I`, for a single cube. -/
theorem exists_pathError_zero_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ᶠ m : ℕ in atTop, ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
      ∀ (c : Vec d), ∀ ω ∈ shellEvent M.gamma c m, Cutoff.LowerTailGood ω → ∀ x : Vec d,
      cube x (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) → ∀ i ≤ boxScale d m,
        pathError M.nu (sigmaBar M) ∅ 1 ω x i (testCutoff d m) ≤ ε / 2 → pathError M.nu (sigmaBar M) ∅ 1 ω x i 0 ≤ ε := by
  obtain ⟨C, hC, htr⟩ := Root.exists_pathError_le_parentThreshold (d := d) hd
  obtain ⟨γ₀, hγ₀, H⟩ := exists_skewSize_small d (by omega) hc
  refine ⟨γ₀, hγ₀, fun ε hε hε' ↦ ?_⟩
  have hη : 0 < ε / 2 / (16 * C) := div_pos (half_pos hε) (by linarith)
  filter_upwards [H _ hη, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 8] with m hm h8 M hcs hγ c ω hω hgood x hx i hi h
  have hgap : (8 : ℤ) ≤ testCutoff d m - boxScale d m := by
    have h1 : 2 ≤ Real.logb 3 ((m : ℝ) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
      linarith
    exact_mod_cast (by linarith : (8 : ℝ) ≤ _).trans (logb_le_testCutoff_sub_boxScale d m)
  have hT : Root.IsMarkedScales 8 {testCutoff d m} := fun s hs t ht hst ↦
    absurd ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm) hst
  have hpe := pathError_singleton M ω x (t := testCutoff d m) (i := i) (by omega)
  obtain ⟨h1, -⟩ := Root.countThreshold_bounds (half_pos hε).le le_rfl hT (boxScale d m) i
  obtain ⟨-, h2⟩ := Root.countThreshold_bounds (half_pos hε).le le_rfl hT (testCutoff d m) i
  have h3 := testCutoff_add_two_le (show 1 ≤ d by omega) m
  rw [← (hpe _).2] at h ⊢
  refine (htr M.nu_pos (half_pos hε) (by linarith) le_rfl hT (one_mem _) ω (sigmaBar M) x hi hgap (Finset.mem_singleton_self _)
    (by omega) (Annealed.sigmaBar M i).2 ?_ (h.trans h1)).trans (by linarith)
  rw [(hpe 0).1, compare_rotCube_one]
  exact hm M hcs hγ c ω hω hgood x hx i hi

end ScalarMultifractal.Levels.Surfaces
