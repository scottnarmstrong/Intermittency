module

public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# Moments for the shell neighbourhoods of the parent-to-child chain

The enlargement (S_{Q,k}) of AZ 09:420 is covered by scale-(k) cubes.
The logarithm of their count grows at most linearly in the positive scale
gap, as needed in the moment bound of 09:434.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem freshForcing_enlargedCube_subset (z : Vec d) (i k : ℤ) :
    cube z i + (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) ⊆
      cube z (max i k + 2) := by
  intro x hx
  obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.1 hx
  have hw' : ‖w‖ ≤ (3 : ℝ) ^ (k + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have hj := Set.mem_univ_pi.1 hw j
    rw [Real.norm_eq_abs]
    exact (abs_lt.2 hj).le
  have hy' : ‖y - z‖ < (3 : ℝ) ^ i / 2 := by
    rwa [show cube z i = Metric.ball z ((3 : ℝ) ^ i / 2) from azDipole_cube_eq_ball z i,
      Metric.mem_ball, dist_eq_norm] at hy
  rw [show cube z (max i k + 2) = Metric.ball z ((3 : ℝ) ^ (max i k + 2) / 2)
      from azDipole_cube_eq_ball z _, Metric.mem_ball, dist_eq_norm,
    show y + w - z = (y - z) + w by abel]
  have hi : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ max i k :=
    zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
  have hk : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ max i k :=
    zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
  have hk' : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ k * 3 :=
    zpow_add_one₀ (by norm_num) _
  rw [hk'] at hw'
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  have ht := norm_add_le (y - z) w
  have hm : 0 < (3 : ℝ) ^ max i k := by positivity
  linarith only [hi, hk, hy', hw', ht, hm]

/-- Shell sizes on the enlarged chain cubes have (L^q) norm bounded by
(C\sqrt{q+h}) when the positive scale gap is at most (N_*h). -/
theorem exists_eLpNorm_shellSize_freshForcing_le (d Nstar : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (z : Vec d) (i k : ℤ) (h : ℕ), 1 ≤ h →
      i - k ≤ (Nstar : ℤ) * h → ∀ q : ℝ, 1 ≤ q →
      let S := cube z i + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      eLpNorm (fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k S (ω k))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q + h)) := by
  obtain ⟨A, hA, hM⟩ := Root.eLpNorm_shellSize_le
  let D : ℝ := Real.log 2 + (d : ℝ) * ((Nstar : ℝ) + 2) * Real.log 3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨A * (1 + Real.sqrt D), by positivity, ?_⟩
  intro M z i k h hh hik q hq S
  let a := (max i k + 2 - k).toNat
  let n := 3 ^ (d * a)
  obtain ⟨f, hf⟩ := Root.exists_countA_cube_cover z (max i k + 2) k
  refine (hM d M k S n f ((freshForcing_enlargedCube_subset z i k).trans hf) q hq).trans ?_
  have hhi : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hna : 1 ≤ n := by dsimp [n]; exact one_le_pow₀ (by norm_num)
  have haI : (a : ℤ) ≤ ((Nstar : ℤ) + 2) * h := by
    have ha := Int.toNat_of_nonneg (show 0 ≤ max i k + 2 - k by omega)
    change (a : ℤ) = _ at ha
    rw [ha]
    have hhI : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have hN : 0 ≤ (Nstar : ℤ) * (h : ℤ) := by positivity
    rw [add_mul]
    omega
  have ha : (a : ℝ) ≤ ((Nstar : ℝ) + 2) * h := by exact_mod_cast haI
  have hlog : Real.log (1 + n) ≤ D * h := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hna
    have hlog₁ := Real.log_le_log (show 0 < 1 + (n : ℝ) by positivity)
      (show 1 + (n : ℝ) ≤ 2 * n by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog₁
    have hlogn : Real.log (n : ℝ) = (d : ℝ) * a * Real.log 3 := by
      simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    rw [hlogn] at hlog₁
    refine hlog₁.trans ?_
    dsimp [D]
    have hh' := mul_le_mul_of_nonneg_left hhi (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have ha' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
    calc
      _ ≤ Real.log 2 * h + ((d : ℝ) * (((Nstar : ℝ) + 2) * h)) * Real.log 3 :=
        add_le_add (by simpa only [mul_one] using hh') ha'
      _ = _ := by ring
  have hlog' : Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt D * Real.sqrt (q + h) := by
    rw [← Real.sqrt_mul hD]
    exact Real.sqrt_le_sqrt (hlog.trans (mul_le_mul_of_nonneg_left (by linarith) hD))
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * (Real.sqrt (q + h) + Real.sqrt D * Real.sqrt (q + h)) := by
      gcongr
      exact le_add_of_nonneg_right (Nat.cast_nonneg h)
    _ = _ := by ring

end AnomalousScaling.TwoLevel
