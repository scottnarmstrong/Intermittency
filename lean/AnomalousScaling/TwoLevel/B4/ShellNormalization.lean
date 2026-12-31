module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.cube

/-!
# Normalizing the shell factors in Step 4

The geometric factor is removed from the shell maximum and put on the
admissible factor, so the shell maximum has a uniform moment bound.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.Root
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

/-- The factorization in AZ 09:558–560 leaves the pointwise product unchanged.
The identity is valid also when the shell maximum or the admissible factor
is infinite. -/
theorem twoRem_shell_normalization {d : ℕ} (x : Vec d) (c m j : ℤ)
    (ω : ℤ → ShellField d) {γ C : ℝ} (Y : ℝ≥0∞) :
    let S (k : ℤ) := cube x j + Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
    let l (k : ℤ) : ℝ := 1 + ((j - k).toNat : ℝ)
    ENNReal.ofReal (C * Real.sqrt γ) * (∑ k ∈ Finset.Ioc c m, shellSize γ k (S k) (ω k)) * Y =
      ∑ k ∈ Finset.Ioc c m,
        (ENNReal.ofReal (Real.sqrt γ * (l k) ^ (-(1 / 2 : ℝ))) * shellSize γ k (S k) (ω k)) *
          (ENNReal.ofReal (C * (l k) ^ (1 / 2 : ℝ)) * Y) := by
  intro S l
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hl : 0 < l k := by dsimp only [l]; positivity
  have hh : (l k) ^ (-(1 / 2 : ℝ)) * (l k) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hl]
    norm_num
  have hCoeff :
      ENNReal.ofReal (C * Real.sqrt γ) =
        ENNReal.ofReal (Real.sqrt γ * (l k) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (C * (l k) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hl.le _))]
    congr 1
    calc
      _ = C * Real.sqrt γ * 1 := (mul_one _).symm
      _ = C * Real.sqrt γ * ((l k) ^ (-(1 / 2 : ℝ)) * (l k) ^ (1 / 2 : ℝ)) := by rw [hh]
      _ = _ := by ring
  rw [hCoeff]
  ac_rfl

end AnomalousScaling.TwoLevel
