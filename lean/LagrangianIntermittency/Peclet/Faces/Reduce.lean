module

public import LagrangianIntermittency.Peclet.Faces.Cell
public import LagrangianIntermittency.Peclet.Faces.Linear

/-! # From the coordinate directions to a unit slope (`sections/05-peclet.tex:122-123`)

By linearity `u_m[ξ] = ∑ₖ ξₖ u_m[eₖ]`, a bound `B k` for the increment of `u_m[eₖ]` across the cell
bounds the `p`-th moment of the increment of `u_m[ξ]` by `(∑ₖ B k)^p` whenever `|ξₖ| ≤ 1`. -/

public section

open MeasureTheory Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lifaces_zint_le [NeZero d] (M : ABKModel d) (m n : ℤ) (z : Fin d → ℤ) (ω : ℤ → ShellField d)
    (i : Fin d) {p : ℝ} (hp : 0 ≤ p) {B : Fin d → ℝ}
    (hB : ∀ k : Fin d, ∀ t ∈ cube (0 : Vec d) 0,
      |(3 : ℝ) ^ (-n) * (continuousSolution M m (Pi.single k 1) ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m (Pi.single k 1) ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤ B k)
    (ξ : Vec d) (hξ : ∀ k, |ξ k| ≤ 1) :
    ∫ t in cube (0 : Vec d) 0, |(3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ^ p ≤
      (∑ k, B k) ^ p := by
  have hpt : ∀ t ∈ cube (0 : Vec d) 0, |(3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ≤
      ∑ k, B k := fun t ht ↦ by
    rw [lifaces_cs_sum M m ω ξ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have := hB k t ht
    calc _ = |ξ k| * |(3 : ℝ) ^ (-n) * (continuousSolution M m (Pi.single k 1) ω
          (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
        continuousSolution M m (Pi.single k 1) ω
          (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ 1 * B k := mul_le_mul (hξ k) this (abs_nonneg _) zero_le_one
      _ = B k := one_mul _
  exact lifaces_setIntegral_le (lifaces_incr_continuous M m n z ξ ω i) hp hpt

end LagrangianIntermittency
