module

public import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Dimension.Kernel
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Lemma 11.2(a) for one cube, with its own mean subtracted

`sections/08-exponents.tex:64-75`. The case `M = 1`, `T_1 = U = x + □_i` of the coefficient tail,
with the top `m` finite and the constants uniform in `m`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- **One-cube coefficient tail.** For `T = x + □_i`, `i ≤ m`, and `H = (k_m - k_i)_T`, the variable
`1 + ℰ_{1/32}(T; a_m - H, σ̄_i)` exceeds `C (1+t)^6` with probability at most `C e^{-θt}`. The
threshold `γ₀` does not depend on `θ`, and `C` does not depend on `m`. -/
theorem exlocal_tail_cube (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ θ : ℝ, 1 ≤ θ → ∃ C : ℝ, 0 < C ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ {i m : ℤ}, i ≤ m → ∀ (x : Vec d) (t : ℝ), 1 ≤ t →
      M.P.toMeasure {ω | C * (1 + t) ^ 6 < 1 + homogErrorS (1 / 32) 1 x i
          (fun y ↦ coeffField M.nu m ω y - volumeAverageMat (cube x i) (shellBand ω i m))
          (Annealed.sigmaBar M i)} ≤
        ENNReal.ofReal (C * Real.exp (-(θ * t))) := by
  have hC₀ : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨γ₀, hγ₀, H⟩ := exproj_tail_unif d hd hcstar hC₀ 0
  refine ⟨γ₀, hγ₀, fun θ hθ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H θ hθ
  refine ⟨C, hC, fun γ M hM hrot hγ i m him x t ht ↦ ?_⟩
  have hdom : IsOpenBoundedConvexDomain (cube x i) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) x i
  have hdiam : ∀ y ∈ cube x i, ∀ z ∈ cube x i, vecNorm (y - z) ≤ Real.sqrt d * (3 : ℝ) ^ i := by
    intro y hy z hz
    rw [mem_cube_iff_norm_sub_lt] at hy hz
    refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h := norm_sub_le (y - x) (z - x)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, hy, hz]
  have h := H γ M hM hrot hγ him hdom.isOpen hdom.convex hdiam (fun _ ↦ x)
    (fun _ ↦ (compare_rotCube_one x i).subset) t ht
  have h1 : ∀ f : Fin (0 + 1) → ℝ, ⨆ j, f j = f 0 := fun f ↦
    le_antisymm (ciSup_le fun j ↦ (congrArg f (Fin.fin_one_eq_zero j)).le)
      (le_ciSup (Finite.bddAbove_range f) 0)
  simpa only [h1, compare_rotCube_one] using h

end IntermittentField
