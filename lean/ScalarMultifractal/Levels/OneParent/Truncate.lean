module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.zeroShell
public import AnomalousScaling.Model.Core.Model
public import LagrangianIntermittency.Frozen.Defs.truncateShells
public import ScalarMultifractal.Increments.Viscous.Skew
public import ScalarMultifractal.Levels.Surfaces.ShellEvent
import AnomalousScaling.Exports.ABKCellP3

/-!
# Shells above a cutoff replaced by zero

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). The tests of a surface use the cutoffs
up to `l̄` only. The solution in `D` uses the cutoffs up to `0` only, so for it the shells of positive index can be
replaced by the zero shell. The cutoff `i` of the truncated environment is the cutoff `min i j` of the original one.
-/

public section

open LagrangianIntermittency (truncateShells)
open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Viscous ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

theorem lowerTailGood_truncateShells {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω) (j : ℤ) :
    Cutoff.LowerTailGood (truncateShells j ω) := by
  intro ell m
  obtain ⟨C, hC⟩ := h ell m
  set c := Cutoff.localCubeControl ell (zeroShell : ShellField d)
  have hc : 0 ≤ c := Cutoff.localCubeControl_nonneg ell _
  refine ⟨⌈(C : ℝ) + (m - j).toNat * c⌉₊, fun q ↦ le_trans ?_ (Nat.le_ceil _)⟩
  have hterm : ∀ r ∈ Finset.range q, Cutoff.localCubeControl ell (truncateShells j ω (m - r)) ≤
      Cutoff.localCubeControl ell (ω (m - r)) + if r ∈ Finset.range (m - j).toNat then c else 0 := by
    intro r _
    by_cases h : m - (r : ℤ) ≤ j
    · rw [truncateShells, ite_eq_left h]
      exact le_add_of_nonneg_right (ite_nonneg hc le_rfl)
    · rw [truncateShells, ite_eq_right h, ite_eq_left (Finset.mem_range.2 (by omega))]
      exact le_add_of_nonneg_left (Cutoff.localCubeControl_nonneg ell _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (hC q) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := Finset.card_le_card (show (Finset.range q).filter (· ∈ Finset.range (m - j).toNat) ⊆ Finset.range (m - j).toNat from
    fun r hr ↦ (Finset.mem_filter.1 hr).2)
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- The cutoffs of two environments agree where their shells do. -/
theorem cutoffsAgree_of_shells (M : ABKModel d) {ω ω' : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω)
    (h' : Cutoff.LowerTailGood ω') {L : ℤ} {U : Set (Vec d)} (hU : ∀ k ≤ L, ∀ x ∈ U, ω k x = ω' k x) :
    CutoffsAgree M L U ω ω' := by
  classical
  intro j hj x hx
  simp only [coeffField, dite_eq_left h, dite_eq_left h', Cutoff.coefficientCutoff_apply]
  congr 1
  ext a b
  simp only [Cutoff.cutoff_apply_entry]
  exact tsum_congr fun r ↦ by rw [hU _ (by omega) x hx]

theorem coeffField_truncateShells (M : ABKModel d) {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω) (i j : ℤ) (x : Vec d) :
    coeffField M.nu i (truncateShells j ω) x = coeffField M.nu (min i j) ω x := by
  have h1 (k : ℤ) (hk : k ≤ j) : coeffField M.nu k (truncateShells j ω) x = coeffField M.nu k ω x :=
    cutoffsAgree_of_shells M (lowerTailGood_truncateShells h j) h (L := j) (U := Set.univ)
      (fun k hk y _ ↦ by rw [truncateShells, ite_eq_left hk]) k hk (Set.mem_univ x)
  rcases le_total i j with hi | hi
  · rw [min_eq_left hi, h1 i hi]
  · rw [min_eq_right hi, TwoLevel.coeffField_eq_add_shellBand M.nu _ j i, h1 j le_rfl]
    rcases TwoLevel.shellBand_eq_sum (truncateShells j ω) hi with ⟨-, h2⟩ | h2
    · rw [h2, Finset.sum_eq_zero, add_zero]
      intro k hk
      rw [truncateShells, ite_eq_right (not_le.2 (Finset.mem_Ioc.1 hk).1)]
      rfl
    · rw [h2, add_zero]

/-- The event `S_I` passes to the truncated environment. -/
theorem truncateShells_mem_shellEvent {γ : ℝ} {c : Vec d} {m : ℕ} {ω : ℤ → ShellField d} (h : ω ∈ shellEvent γ c m) (j : ℤ) :
    truncateShells j ω ∈ shellEvent γ c m := by
  intro i hi
  by_cases hij : i ≤ j
  · have e : countZeta γ ∅ (truncateShells j ω) c (4 - (m : ℤ)) i = countZeta γ ∅ ω c (4 - (m : ℤ)) i := by
      rw [countZeta, countZeta, truncateShells, ite_eq_left hij]
    rw [e]
    exact h i hi
  · rw [countZeta, truncateShells, ite_eq_right hij]
    refine iSup₂_le fun z _ ↦ ?_
    have h1 : Book.Ch02.matrixOperatorNorm (0 : Mat d) = 0 := by rw [Book.Ch02.matrixOperatorNorm, map_zero, norm_zero]
    have h2 : countShellSize γ i (zeroShell : ShellField d) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) <| add_nonpos
      (add_nonpos h1.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) Provider.Stream.matrixDerivativeNorm_zero_le))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) Provider.Stream.matrixSecondDerivativeNorm_zero_le)
    exact (ENNReal.ofReal_of_nonpos h2).trans_le zero_le

end ScalarMultifractal.Levels.OneParent
