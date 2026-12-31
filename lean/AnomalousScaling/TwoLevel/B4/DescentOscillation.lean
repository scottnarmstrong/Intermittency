module

public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.TwoLevel.B4.Geometry
import AnomalousScaling.TwoLevel.B4.Oscillation
import AnomalousScaling.Frozen.subcube_subset_cube

/-!
# Small-scale window oscillations on the descending chain

Use the parent and child window estimates separately. On the lower chain,
the clipping domains agree at the scales in the weighted sum.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The weighted estimate in 09:554 for the difference of the parent
and child functions, where the parent oscillation is measured in its
original domain. -/
theorem twoRem_descending_weightedOscillation_le {d : ℕ} {n L' L m : ℤ}
    (hLm : L < m) (pair : pairIndex d n L' L m) {i j : ℤ}
    (hj : j ≤ L - 5) (hi : i ≤ j) :
    let b := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n pair.1.1
    let x := latticePt n pair.1.2
    let Q := cube x j
    let S (l : ℤ) := (3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ))
    ∀ {u v : Vec d → ℝ}, MemLp u 2 (volume.restrict (cube b m)) →
      MemLp v 2 (volume.restrict (cube y L)) → Q ⊆ cube y L →
      ∀ {A B : ℝ≥0∞},
      (∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        (S l * averagedOscillation b m l u Q ^ 2)) ≤ A ^ 2 →
      (∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        (S l * averagedOscillation y L l v Q ^ 2)) ≤ B ^ 2 →
      (∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        (S l * averagedOscillation y L l (u - v) Q ^ 2)) ≤ (2 * (A + B)) ^ 2 := by
  intro b y x Q S u v hu hv hQ A B hA hB
  have hy : cube y L ⊆ cube b m :=
    (subcube_subset_cube (x := 0) le_rfl hLm.le (by simpa using pair.2.1)).2.1
  let I := {l : ℤ // l ≤ i}
  let U (l : I) := ENNReal.ofReal (S l * averagedOscillation b m l u Q ^ 2)
  let W (l : I) := ENNReal.ofReal (S l * averagedOscillation y L l v Q ^ 2)
  have hpt (l : I) : ENNReal.ofReal (S l * averagedOscillation y L l (u - v) Q ^ 2) ≤
      2 * U l + 2 * W l := by
    have hu' := hu.mono_measure (Measure.restrict_mono hy le_rfl)
    have h := twoRem_averagedOscillation_sub_le (cube_isDomain x j).1.measurableSet hQ
      (l := (l : ℤ)) hu' hv
    have hl := l.property
    rw [twoRem_averagedOscillation_eq_parent hLm pair hj (by omega) u] at h
    have hn : 0 ≤ averagedOscillation y L l (u - v) Q := by
      unfold averagedOscillation
      positivity
    have hsq := pow_le_pow_left₀ hn h 2
    have hsum : (averagedOscillation b m l u Q + averagedOscillation y L l v Q) ^ 2 ≤
        2 * averagedOscillation b m l u Q ^ 2 + 2 * averagedOscillation y L l v Q ^ 2 := by
      nlinarith only [sq_nonneg (averagedOscillation b m l u Q - averagedOscillation y L l v Q)]
    have hs : 0 ≤ S l := by dsimp only [S]; positivity
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsq.trans hsum) hs)).trans_eq ?_
    have he (a b : ℝ) : S l * (2 * a ^ 2 + 2 * b ^ 2) = 2 * (S l * a ^ 2) + 2 * (S l * b ^ 2) := by
      ring
    rw [he, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB)).trans ?_
  calc
    _ ≤ 2 * (A + B) ^ 2 := by
      rw [← mul_add]
      apply mul_le_mul' le_rfl
      calc
        A ^ 2 + B ^ 2 ≤ A ^ 2 + B ^ 2 + (A * B + B * A) := le_self_add
        _ = (A + B) ^ 2 := by
          simp only [pow_two, mul_add, add_mul, mul_comm B A]
          abel
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul' (by norm_num) le_rfl

end AnomalousScaling.TwoLevel
