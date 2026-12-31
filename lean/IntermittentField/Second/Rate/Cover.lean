module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.Shared.Subdivision

/-!
# Covering the cube `□_m` by cubes of scale `m - k`, and the moments of a shell on it

`sections/10-second.tex:54` (Step 3): "`□_m` is covered by `3^{dk_i}` cubes of scale `m - k_i`". We only need
that `n = n(d, K)` cubes of scale `m - k` cover `□_m` for every `k ≤ K`, which gives, by
`AnomalousScaling.Root.eLpNorm_shellSize_le` (AZ (e.root.shell)), `‖M_{m-k}(□_m)‖_{L^p} ≤ C √p`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

variable {d : ℕ}

/-- The closed cube of side `3^l` about `q` is contained in the closure of the open one. -/
private theorem sorate_mem_closure_cube {x q : Vec d} {l : ℤ} (h : ∀ a, |x a - q a| ≤ (3 : ℝ) ^ l / 2) :
    x ∈ closure (cube q l) := by
  have hlim : Tendsto (fun t : ℝ ↦ q + t • (x - q)) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun t : ℝ ↦ q + t • (x - q) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 := hc.tendsto 1
    rw [one_smul, add_sub_cancel] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have h0 : (0 : ℝ) < (3 : ℝ) ^ l / 2 := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [Root.rootNear_mem_cube_iff]
  intro a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_pos ht.1]
  calc t * |x a - q a| ≤ t * ((3 : ℝ) ^ l / 2) := mul_le_mul_of_nonneg_left (h a) ht.1.le
    _ < (3 : ℝ) ^ l / 2 := by nlinarith [ht.2]

/-- For `k ≤ K`, the cube `□_m` is covered by `n = n(d, K)` cubes of scale `m - k`. -/
theorem sorate_cover (d K : ℕ) : ∃ n : ℕ, ∀ (m : ℤ) (k : ℕ), k ≤ K →
    ∃ z : Fin n → Vec d, cube (0 : Vec d) m ⊆ ⋃ i, closure (cube (z i) (m - k)) := by
  set Z : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-((3 : ℤ) ^ K)) ((3 : ℤ) ^ K)
    with hZ
  refine ⟨Z.card, fun m k hk ↦ ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (m - k) := zpow_pos three_pos _
  refine ⟨fun i a ↦ (3 : ℝ) ^ (m - k) * ((Z.equivFin.symm i).1 a : ℝ), fun y hy ↦ ?_⟩
  rw [Root.rootNear_mem_cube_iff] at hy
  set w : Fin d → ℤ := fun a ↦ round (y a / (3 : ℝ) ^ (m - k)) with hw
  have hk3 : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - k) * 3 ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hK3 : (3 : ℝ) ^ k ≤ 3 ^ K := pow_le_pow_right₀ (by norm_num) hk
  have hwZ : w ∈ Z := by
    refine Fintype.mem_piFinset.2 fun a ↦ Finset.mem_Icc.2 ?_
    have h1 : |y a / (3 : ℝ) ^ (m - k)| < 3 ^ k / 2 := by
      rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3]
      have := hy a
      simp only [Pi.zero_apply, sub_zero] at this
      rw [hk3] at this; linarith
    have h2 := abs_le.1 (abs_sub_round (y a / (3 : ℝ) ^ (m - k)))
    have h4 := abs_lt.1 h1
    have h5 : (-((3 : ℤ) ^ K) : ℝ) ≤ (w a : ℝ) ∧ (w a : ℝ) ≤ (3 : ℤ) ^ K := by
      simp only [hw]; push_cast
      have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
    exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  refine Set.mem_iUnion.2 ⟨Z.equivFin ⟨w, hwZ⟩, sorate_mem_closure_cube fun a ↦ ?_⟩
  simp only [Equiv.symm_apply_apply]
  have he : y a - (3 : ℝ) ^ (m - k) * (w a : ℝ) =
      (3 : ℝ) ^ (m - k) * (y a / (3 : ℝ) ^ (m - k) - (w a : ℝ)) := by field_simp
  rw [he, abs_mul, abs_of_pos h3]
  calc (3 : ℝ) ^ (m - k) * |y a / (3 : ℝ) ^ (m - k) - (w a : ℝ)| ≤ (3 : ℝ) ^ (m - k) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round _) h3.le
    _ = _ := by ring

end IntermittentField
