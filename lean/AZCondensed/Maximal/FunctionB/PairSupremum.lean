module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.ladderScale
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Taking the normalized solution supremum in the pair estimate. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem pair_average_nonneg (y : Vec d) (n i : ℤ) {f : Vec d → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ latticeAverage y n i f := by
  unfold latticeAverage
  refine div_nonneg (finsum_nonneg fun j ↦ ?_) (by positivity)
  exact finsum_nonneg fun _ ↦ hf _

/-- Equation (6.28). Taking the supremum of the pair decomposition, with each child average bounded
by its solution-independent factor, controls the power of the maximal observation. -/
theorem maximalAverage_rpow_le_pair_sum_of_inputs
    (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (γ p : ℝ) (hp : 2 ≤ p) (g₀ : ℤ) (b : ℕ)
    (ω : ℤ → ShellField d) (C D : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (Dchild : ℕ → (Fin d → ℤ) → ℝ≥0∞) :
    let h := blockLength γ
    let g := ladderScale g₀ h
    let W := cube (0 : Vec d) (g b)
    let T (u : H1Function W) (x : Vec d) (i : ℤ) :=
      latticeAverage x n (i - 2)
        (fun y ↦ |observationValue n e' obs y (shrinkingAverageLimit u) u.grad| ^ p)
    let z (a : ℕ) := triadicLatticePoint (g a - 2) (d := d)
    let Z (a : ℕ) (j : Fin d → ℤ) :=
      (ENNReal.ofReal (latticeAverage (z a j) n (g a - 2)
        (fun y ↦ Book.Ch02.vecNorm (observationVector M n e' obs (z a j) (g a) y ω) ^ p))) ^ (1 / p) +
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-(h : ℝ) / 4)) * maximalAverage M n e' obs p (g a) j ω
    let P (a : ℕ) := {q : (Fin d → ℤ) × (Fin d → ℤ) |
      q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧ q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
      (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤ ‖z a q.1 - z a q.2‖ ∧
      ‖z a q.1 - z a q.2‖ ≤ (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)}
    let E := C ^ p * (3 : ℝ) ^ (-(d : ℝ) * b * h +
      C * p * Real.sqrt γ * ((g b : ℝ) - n)) * D ^ (2 * p)
    (∀ (u : H1Function W) (G : VectorL2 W),
      IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u G →
      T u 0 (g b) ^ 2 ≤
        (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
          ∑ᶠ q ∈ P a, T u (z a q.1) (g a) * T u (z a q.2) (g a)) + E) →
    (∀ a < b, ∀ j ∈ cellIndex d (g a - 2) (g b - 2),
      ∀ (u : H1Function W) (G : VectorL2 W),
        IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u G →
        (ENNReal.ofReal (T u (z a j) (g a))) ^ (1 / p) ≤ Dchild a j * Z a j) →
    maximalAverage M n e' obs p (g b) 0 ω ^ (2 * p) ≤
      (∑ a ∈ Finset.range b, ENNReal.ofReal ((3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a))) *
        ∑ᶠ q ∈ P a, (Dchild a q.1 * Dchild a q.2 * Z a q.1 * Z a q.2) ^ p) +
        ENNReal.ofReal E := by
  classical
  intro h g W T z Z P E hpair hchild
  have hp₀ : 0 < p := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hT (u : H1Function W) (x : Vec d) (j : ℤ) : 0 ≤ T u x j :=
    pair_average_nonneg x n _ (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hfin (a : ℕ) (ha : a ∈ Finset.range b) : (P a).Finite := by
    have hg : Monotone g := fun a k hak ↦ add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hak : (a : ℤ) ≤ k)
        (Int.ceil_nonneg (by positivity))) g₀
    have hcard : (cellIndex d (g a - 2) (g b - 2)).ncard ≠ 0 := by
      rw [AZCondensed.Prelim.ncard_cellIndex (sub_le_sub_right (hg (Finset.mem_range.mp ha).le) 2)]
      positivity
    have hf := Set.finite_of_ncard_ne_zero hcard
    exact (hf.prod hf).subset fun q hq ↦ ⟨hq.1, hq.2.1⟩
  let L : ℝ≥0∞ := (∑ a ∈ Finset.range b, ENNReal.ofReal ((3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a))) *
        ∑ᶠ q ∈ P a, (Dchild a q.1 * Dchild a q.2 * Z a q.1 * Z a q.2) ^ p) + ENNReal.ofReal E
  have hbound (u : H1Function W) (G : VectorL2 W)
      (hu : IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u G) :
      ENNReal.ofReal (T u 0 (g b) ^ 2) ≤ L := by
    apply (ENNReal.ofReal_le_ofReal (hpair u G hu)).trans
    rw [ENNReal.ofReal_add]
    · apply add_le_add_left
      have hsum (a : ℕ) (ha : a ∈ Finset.range b) :
          ENNReal.ofReal ((3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
            ∑ᶠ q ∈ P a, T u (z a q.1) (g a) * T u (z a q.2) (g a)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a))) *
            ∑ᶠ q ∈ P a, (Dchild a q.1 * Dchild a q.2 * Z a q.1 * Z a q.2) ^ p := by
        rw [ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' le_rfl ?_
        have hP : (↑(hfin a ha).toFinset : Set ((Fin d → ℤ) × (Fin d → ℤ))) = P a :=
          (hfin a ha).coe_toFinset
        rw [← hP, finsum_mem_coe_finset, finsum_mem_coe_finset,
          ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg (hT ..) (hT ..))]
        apply Finset.sum_le_sum
        intro q hq
        have hq' : q ∈ P a := hP ▸ hq
        have hb := Finset.mem_range.mp ha
        have h1 := ENNReal.rpow_le_rpow (hchild a hb q.1 hq'.1 u G hu) hp₀.le
        have h2 := ENNReal.rpow_le_rpow (hchild a hb q.2 hq'.2.1 u G hu) hp₀.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h1 h2
        rw [ENNReal.ofReal_mul (hT ..)]
        refine (mul_le_mul' h1 h2).trans_eq ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
        congr 1
        ac_rfl
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_le_sum hsum
      · intro a ha
        rw [← (hfin a ha).coe_toFinset, finsum_mem_coe_finset]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hT ..) (hT ..))
    · apply Finset.sum_nonneg
      intro a ha
      rw [← (hfin a ha).coe_toFinset, finsum_mem_coe_finset]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hT ..) (hT ..))
    · exact hE
  have hR : maximalAverage M n e' obs p (g b) 0 ω ≤ L ^ (1 / (2 * p)) := by
    unfold maximalAverage
    have hz : (3 : ℝ) ^ (g b - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
      rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) from
        funext fun _ ↦ Int.cast_zero, smul_zero]
    rw [hz]
    refine iSup_le fun u ↦ iSup_le fun G ↦ iSup_le fun hu ↦ ?_
    have H := ENNReal.rpow_le_rpow (hbound u G hu) (by positivity : 0 ≤ 1 / (2 * p))
    have h2 : (2 : ℝ) * (1 / (2 * p)) = 1 / p := by field_simp
    have hreal : ENNReal.ofReal (T u 0 (g b) ^ 2) = ENNReal.ofReal (T u 0 (g b)) ^ (2 : ℝ) := by
      have H' := (ENNReal.ofReal_rpow_of_nonneg (hT u 0 (g b)) (p := ((2 : ℕ) : ℝ))
        (by positivity)).symm
      rw [Real.rpow_natCast] at H'
      simpa only [Nat.cast_ofNat] using H'
    rw [hreal, ← ENNReal.rpow_mul, h2] at H
    exact H
  have H := ENNReal.rpow_le_rpow hR (by positivity : 0 ≤ 2 * p)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : 2 * p ≠ 0),
    ENNReal.rpow_one] at H

end AZCondensed.Maximal
