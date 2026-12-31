module

public import SpontaneousStochasticity.Perturb.GridTranslated
public import SpontaneousStochasticity.Perturb.GridOscillation
import SpontaneousStochasticity.Perturb.HolderCalculus
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # From the small-cube estimates to every pair in the interior window -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set
open Algsuperdiff.Section4.Support (triadicLatticePoint normalizedL2On_nonneg)
open SpontaneousStochasticity.Classical
open scoped ENNReal

variable {d : ℕ}

private theorem perturb_cube_mean_from_pairs {z x : Vec d} {r α f D : ℝ}
    (hr : 0 < r) (hα : 0 ≤ α) (hf : 0 < f) (hD : 0 ≤ D)
    {v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict (openCube z r)))
    (hx : x ∈ openCube z r)
    (hpair : ∀ t ∈ openCube z r, f * |v x - v t| ≤ D * euclideanDist x t ^ α) :
    f * |v x - volumeAverage (openCube z r) v| ≤ D * ((d : ℝ) * r) ^ α := by
  let V := openCube z r
  have hVm : MeasurableSet V := by
    change MeasurableSet (openCube z r)
    rw [openCube_eq_supBall z hr]
    exact Metric.isOpen_ball.measurableSet
  have hVvol := volume_openCube_side z hr
  have hVpos : 0 < (volume V).toReal := by
    change 0 < (volume (openCube z r)).toReal
    rw [hVvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
    ⟨by rw [Measure.restrict_apply_univ, hVvol]; exact ENNReal.ofReal_lt_top⟩
  rw [mul_comm f]
  apply (le_div_iff₀ hf).mp
  apply perturb_sub_average_le hVm (hVvol.trans_ne ENNReal.ofReal_ne_top) hVpos
    (hv.integrable one_le_two)
  intro t ht
  apply (le_div_iff₀ hf).mpr
  rw [mul_comm |v x - v t|]
  exact (hpair t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (perturb_cube_diameter hr hx ht) hα) hD)

private theorem perturb_far_mean_scale (m : ℤ) (k : ℕ) {α t L : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (ht : (3 : ℝ) ^ (m - (k : ℤ) - 2) ≤ t) (hL : 0 ≤ L) :
    (3 : ℝ) ^ (-(1 - α) * (m : ℝ)) * ((3 : ℝ) ^ ((d : ℝ) / 2 * ((k : ℝ) + 3)) *
        ((3 : ℝ) ^ (m : ℝ) * L)) ≤
      (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2) * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (k : ℝ)) *
        L * t ^ α := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hp := Real.rpow_le_rpow (by positivity) ht hα.1
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hp
  push_cast at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [show (3 : ℝ) ^ (-(1 - α) * (m : ℝ)) *
      ((3 : ℝ) ^ ((d : ℝ) / 2 * ((k : ℝ) + 3)) * ((3 : ℝ) ^ (m : ℝ) * L)) =
      (3 : ℝ) ^ (-(1 - α) * (m : ℝ) + (d : ℝ) / 2 * ((k : ℝ) + 3) + (m : ℝ)) * L by
        simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        ring]
  rw [mul_right_comm _ L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  apply mul_le_mul_of_nonneg_right _ hL
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hα.2) (show 0 ≤ (k : ℝ) + 2 by positivity)]

/-- The near-pair cover and the two means for a far pair give a bound for
every pair in the smaller concentric window. -/
theorem perturb_step_cover [NeZero d] (m : ℤ) (k : ℕ) (z : Vec d)
    {ρ ρ' α D : ℝ} (hρ : 0 < ρ) (hρ' : ρ' ≤ 7 / 8)
    (hgap : (3 : ℝ) ^ (-(k : ℤ)) ≤ ρ' - ρ) (hα : α ∈ Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    {v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict (openCube z ((3 : ℝ) ^ (m + 2)))))
    (hlocal : ∀ w ∈ perturbGrid d m k,
      let y := triadicLatticePoint (m - (k : ℤ) - 2) w + z
      openCube y ((3 : ℝ) ^ (m - (k : ℤ))) ⊆ openCube z (ρ' * (3 : ℝ) ^ (m + 2)) →
      ∀ a ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)),
      ∀ b ∈ openCube y ((3 : ℝ) ^ (m - (k : ℤ) - 1)),
        (3 : ℝ) ^ (-(1 - α) * (m : ℝ)) * |v a - v b| ≤ D * euclideanDist a b ^ α) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let W := openCube z (ρ * (3 : ℝ) ^ (m + 2))
    let L := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U v
    ∀ x ∈ W, ∀ t ∈ W,
      (3 : ℝ) ^ (-(1 - α) * (m : ℝ)) * |v x - v t| ≤
        (6 * (d : ℝ) * D + 2 * (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2) *
          (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (k : ℝ)) * L) * euclideanDist x t ^ α := by
  intro U W L x hx t ht
  let j := m - (k : ℤ)
  let a := (3 : ℝ) ^ (j - 2)
  let r := (3 : ℝ) ^ (j - 1)
  let f := (3 : ℝ) ^ (-(1 - α) * (m : ℝ))
  have hf : 0 < f := by dsimp [f]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hρlt : ρ < ρ' := sub_pos.mp (lt_of_lt_of_le (by positivity) hgap)
  have hρcap := hρlt.le.trans hρ'
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hCN : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith only [hd]
  by_cases hnear : dist x t < a
  · obtain ⟨w, hw, hdist, hxw, htw⟩ :=
      perturb_grid_near_pair_translate m k hρ hρcap hx hnear
    have hg := perturb_grid_window_subset_translate m k hρ hgap hx hdist
    refine (hlocal w hw hg x hxw t htw).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
    exact (le_mul_of_one_le_left hD hCN).trans (le_add_of_nonneg_right (by positivity))
  · have hfar : a ≤ euclideanDist x t := (le_of_not_gt hnear).trans (dist_le_euclideanDist _ _)
    have hside : (d : ℝ) * r = (3 * (d : ℝ)) * a := by
      have he : (3 : ℝ) ^ (j - 1) = (3 : ℝ) ^ (j - 2) * 3 := by
        rw [show j - 1 = j - 2 + 1 by omega, zpow_add_one₀ (by norm_num)]
      dsimp [r, a]
      rw [he]
      ring
    have hsmall : ((d : ℝ) * r) ^ α ≤ (3 * (d : ℝ)) * euclideanDist x t ^ α := by
      rw [hside, Real.mul_rpow (by positivity) ha.le]
      have hB : 0 ≤ 3 * (d : ℝ) := by positivity
      have hB1 : 1 ≤ 3 * (d : ℝ) := by linarith only [hd]
      refine mul_le_mul ?_ (Real.rpow_le_rpow ha.le hfar hα.1) (by positivity) hB
      exact (Real.rpow_le_rpow_of_exponent_le hB1 hα.2).trans_eq (Real.rpow_one _)
    have hUm (y : Vec d) (hy : y ∈ W) :
        ∃ V : Set (Vec d), f * |v y - volumeAverage V v| ≤
            D * (3 * (d : ℝ)) * euclideanDist x t ^ α ∧
          f * |volumeAverage V v - volumeAverage U v| ≤
            (3 : ℝ) ^ (3 * (d : ℝ) / 2 + 2) * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (k : ℝ)) *
              L * euclideanDist x t ^ α := by
      obtain ⟨w, hw, hdist, hyw, _⟩ :=
        perturb_grid_near_pair_translate m k hρ hρcap hy
          (show dist y y < a by rw [dist_self]; exact ha)
      let b := triadicLatticePoint (m - (k : ℤ) - 2) w + z
      let V := openCube b r
      have hQ := perturb_grid_window_subset_translate m k hρ hgap hy hdist
      have hVU : V ⊆ U :=
        (perturb_cube_mono b (zpow_le_zpow_right₀ (by norm_num) (show j - 1 ≤ j by omega))).trans
          (hQ.trans (perturb_cube_mono z (by
            have hh := mul_le_mul_of_nonneg_right (show ρ' ≤ 1 by linarith only [hρ'])
              (show 0 ≤ (3 : ℝ) ^ (m + 2) by positivity)
            rwa [one_mul] at hh)))
      have hvV := hv.mono_measure (Measure.restrict_mono hVU le_rfl)
      refine ⟨V, ?_, ?_⟩
      · exact (perturb_cube_mean_from_pairs hr hα.1 hf hD hvV hyw (hlocal w hw hQ y hyw)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hD)
      · have hb := perturb_cube_mean_restrict (a := j - 1) (b := m + 2) hVU hv
        have hgap' : ((m + 2 : ℤ) : ℝ) - ((j - 1 : ℤ) : ℝ) = (k : ℝ) + 3 := by
          dsimp [j]
          push_cast
          ring
        rw [hgap'] at hb
        have hL' : normalizedCubeOscillation U v = (3 : ℝ) ^ (m : ℝ) * L := by
          dsimp only [L]
          rw [Real.rpow_intCast, zpow_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [hL'] at hb
        exact (mul_le_mul_of_nonneg_left hb hf.le).trans (perturb_far_mean_scale m k hα hfar hL)
    obtain ⟨V, hxV, hVU⟩ := hUm x hx
    obtain ⟨T, htT, hTU⟩ := hUm t ht
    have htri := abs_sub_le (v x) (volumeAverage V v) (v t)
    have htri' := abs_sub_le (volumeAverage V v) (volumeAverage U v) (v t)
    have htri'' := abs_sub_le (volumeAverage U v) (volumeAverage T v) (v t)
    rw [abs_sub_comm (volumeAverage U v), abs_sub_comm (volumeAverage T v)] at htri''
    obtain ⟨Vx, hxV, hVU⟩ := hUm x hx
    obtain ⟨Vt, htT, hTU⟩ := hUm t ht
    have htri := abs_sub_le (v x) (volumeAverage Vx v) (v t)
    have htri' := abs_sub_le (volumeAverage Vx v) (volumeAverage U v) (v t)
    have htri'' := abs_sub_le (volumeAverage U v) (volumeAverage Vt v) (v t)
    rw [abs_sub_comm (volumeAverage U v) (volumeAverage Vt v),
      abs_sub_comm (volumeAverage Vt v) (v t)] at htri''
    have h₁ := mul_le_mul_of_nonneg_left htri hf.le
    have h₂ := mul_le_mul_of_nonneg_left htri' hf.le
    have h₃ := mul_le_mul_of_nonneg_left htri'' hf.le
    rw [mul_add] at h₁ h₂ h₃
    change f * |v x - v t| ≤ _
    linarith only [h₁, h₂, h₃, hxV, hVU, htT, hTU]

end SpontaneousStochasticity.Perturb
