module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window

/-!
# Transfer of shell sums from a parent to a child

AZ `sections/08-weighted.tex:156,167`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem child_shell_nbhd_subset {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h) :
    (childWindow h w z).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) := by
  have hρ : 1 ≤ rhoC d + 3 := by
    unfold rhoC rho2
    have := pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (cG d)
    linarith
  refine Set.Subset.trans ?_ (w.nbhd_mono hρ)
  rintro x ⟨y, hy, hxy⟩
  refine ⟨y, carrier_childWindow_subset hz hy, hxy.trans_le ?_⟩
  have e : (3 : ℝ) ^ w.scale = 3 ^ h * (3 : ℝ) ^ (childWindow h w z).scale := by
    rw [← zpow_natCast (3 : ℝ) h, ← zpow_add₀ three_ne_zero]
    exact congrArg _ (add_sub_cancel (h : ℤ) w.scale).symm
  rw [one_mul, e]
  calc
    _ ≤ (3 : ℝ) ^ h * Real.sqrt d * (3 : ℝ) ^ (childWindow h w z).scale :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))
        (zpow_nonneg zero_le_three _)
    _ = _ := by ring

/-- Restricting the observation region can only decrease the shell size. -/
theorem windowShellSize_mono_nbhd {w v : Window d}
    (hΩ : v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3))
    (γ : ℝ) (k : ℤ) (j : ShellField d) :
    windowShellSize γ k v j ≤ windowShellSize γ k w j := by
  have bound {f : Vec d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
      sSup (f '' v.nbhd (rhoC d + 3)) ≤ sSup (f '' w.nbhd (rhoC d + 3)) :=
    Real.sSup_le (fun _ hx ↦ le_csSup (bddAbove_image_nbhd hf w _) (Set.image_mono hΩ hx))
      (Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦ he ▸ hn x)
  unfold windowShellSize
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (bound (matrixDerivativeNorm_continuous.comp j.deriv.continuous)
      fun _ ↦ matrixDerivativeNorm_nonneg _) (zpow_nonneg zero_le_three _))
    (mul_le_mul_of_nonneg_left (bound (matrixSecondDerivativeNorm_continuous.comp
      j.secondDeriv.continuous) fun _ ↦ matrixSecondDerivativeNorm_nonneg _)
      (zpow_nonneg zero_le_three _))) (Real.rpow_nonneg zero_le_three _)

/-- **Lemma `l.wt.shells`(a)**: the upper shells inherited by the child have weight `q_h`. -/
theorem windowShellSum_child_le (γ : ℝ) {h : ℕ} {w : Window d} {top : ℤ}
    (htop : w.scale ≤ top) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h) (ω : ℤ → ShellField d) :
    windowShellSum γ top (childWindow h w z) ω ≤
      windowShellSum γ ((childWindow h w z).scale + h) (childWindow h w z) ω +
        shellRatio γ h * windowShellSum γ top w ω := by
  let v := childWindow h w z
  have hv : v.scale = w.scale - (h : ℤ) := rfl
  have hvw : v.scale ≤ w.scale := hv ▸ sub_le_self _ (Int.natCast_nonneg h)
  change windowShellSum γ top v ω ≤ windowShellSum γ (v.scale + h) v ω + _
  have he : v.scale + (h : ℤ) = w.scale := hv ▸ sub_add_cancel _ _
  rw [he]
  unfold windowShellSum
  conv_lhs =>
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hvw htop,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [Finset.mul_sum]
  apply add_le_add_right
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpow : (3 : ℝ) ^ (-((1 - γ) * (k - (v.scale : ℝ)))) =
      shellRatio γ h * (3 : ℝ) ^ (-((1 - γ) * (k - (w.scale : ℝ)))) := by
    rw [hv, Int.cast_sub, Int.cast_natCast, shellRatio, ← Real.rpow_add three_pos]
    congr 1
    ring
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (windowShellSize_mono_nbhd (child_shell_nbhd_subset hz hh) γ k (ω k))
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) (Real.rpow_nonneg zero_le_three _))

end AnomalousScaling.Weighted
