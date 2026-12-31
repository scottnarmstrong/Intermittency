module

public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section3.Cutoff.Summability

/-! Absolute local summability and the coefficient-field version of the shell series.
Adapted from `AnomalousScaling/Prelim/Measurability/Cutoff.lean` (the spatial continuity argument). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Model

variable {d : ℕ}

/-- Section 2.1 (shell series). The lower shell series is absolutely summable in the uniform norm on
every origin cube, simultaneously for every cutoff, almost surely. Its locally uniform limit gives
the coefficient, with the finite shell increment as the version of the cutoff difference. The
exceptional-set convention preserves continuity and the symmetric part for every sample. -/
theorem shell_series_ae (M : ABKModel d) :
    (∀ᵐ ω ∂M.P.toMeasure, Cutoff.LowerTailGood ω ∧
      (∀ m ell : ℤ,
        Summable (fun r : ℕ ↦ ⨆ x : cube (0 : Vec d) ell, matrixOperatorNorm (ω (m - r) x)) ∧
        TendstoUniformlyOn (fun N : ℕ ↦ fun x ↦ ∑ r ∈ Finset.range N, ω (m - r) x)
          (fun x ↦ coeffField M.nu m ω x - M.nu • (1 : Mat d)) atTop
          (cube (0 : Vec d) ell)) ∧
      (∀ c L : ℤ, c < L → ∀ x,
        coeffField M.nu L ω x - coeffField M.nu c ω x =
          Cutoff.finiteShellIncrement ω c L x)) ∧
    ∀ (ω : ℤ → ShellField d) (m : ℤ),
      Continuous (fun x ↦ coeffField M.nu m ω x) ∧
      ∀ x, symmPart (coeffField M.nu m ω x) = M.nu • (1 : Mat d) := by
  constructor
  · filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    refine ⟨hω, ?_, ?_⟩
    · intro m ell
      have hcube : cube (0 : Vec d) ell = openCubeSet (originCube d ell) := by simp [cube]
      let C (r : ℕ) := Cutoff.localCubeControl ell (ω (m - r))
      have hC : Summable C := Cutoff.lowerTailGood_summable hω ell m
      have hnon (r : ℕ) : 0 ≤ C r := Cutoff.localCubeControl_nonneg _ _
      have hbound (r : ℕ) (x : Vec d) (hx : x ∈ cube (0 : Vec d) ell) :
          ‖ω (m - r) x‖ ≤ C r := by
        rw [hcube] at hx
        exact (Matrix.norm_le_iff (hnon r)).2 fun i j ↦
          Cutoff.abs_entry_le_localCubeControl ell (ω (m - r)) hx i j
      have hzero : (0 : Vec d) ∈ cube (0 : Vec d) ell := by
        rw [hcube, mem_openCubeSet_originCube_iff]
        intro i
        simp only [Pi.zero_apply]
        exact ⟨by linarith [zpow_pos (show (0 : ℝ) < 3 by norm_num) ell], by positivity⟩
      constructor
      · let : Nonempty (cube (0 : Vec d) ell) := ⟨⟨0, hzero⟩⟩
        refine (hC.mul_left ((d : ℝ) ^ 2)).of_nonneg_of_le
          (fun r ↦ Real.iSup_nonneg fun _ ↦ matrixOperatorNorm_nonneg _) fun r ↦ ciSup_le fun x ↦ ?_
        calc
          matrixOperatorNorm (ω (m - r) x) ≤ ∑ i, ∑ j, |ω (m - r) x i j| := by
            simpa using matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (ω (m - r) x) 0
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C r :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              (Matrix.norm_entry_le_entrywise_sup_norm (ω (m - r) x)).trans (hbound r x x.2)
          _ = (d : ℝ) ^ 2 * C r := by simp [pow_two, mul_assoc]
      · have ht := tendstoUniformlyOn_tsum_nat hC hbound
        refine ht.congr_right (fun x hx ↦ ?_)
        have hs : Summable (fun r : ℕ ↦ ω (m - r) x) :=
          (hC.of_norm_bounded fun r ↦ hbound r x hx)
        rw [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, add_sub_cancel_left]
        ext i j
        rw [Cutoff.cutoff_apply_entry]
        change (∑' r : ℕ, (fun i j : Fin d ↦ ω (m - r) x i j)) i j =
          ∑' r : ℕ, ω (m - r) x i j
        have hsp : Summable (fun r : ℕ ↦ fun i j : Fin d ↦ ω (m - r) x i j) := hs
        rw [Pi.tsum_apply hsp, Pi.tsum_apply (Pi.summable.1 hsp i)]
    · intro c L h x
      rw [coeffField, dite_eq_left hω, coeffField, dite_eq_left hω,
        Cutoff.coefficientCutoff_apply, Cutoff.coefficientCutoff_apply, add_sub_add_left_eq_sub]
      exact Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ h.le x
  · intro ω m
    classical
    unfold coeffField
    split_ifs with h
    · refine ⟨continuous_matrix fun i j ↦ ?_, Cutoff.symmPart_coefficientCutoff _ _ _⟩
      simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply, Matrix.smul_apply]
      exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
    · refine ⟨continuous_const, fun x ↦ ?_⟩
      change symmPart (M.nu • (1 : Mat d)) = _
      ext i j
      by_cases hij : i = j
      · subst j
        simp [symmPart]
      · simp [symmPart, hij, Ne.symm hij]

end AZCondensed.Model
