module

public import AnomalousScaling.TwoLevel.B12.FitMeasure
public import AnomalousScaling.Frozen.Defs.blockFresh
import AnomalousScaling.TwoLevel.Dipole.Energy
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceDirichlet

/-!
# Dipoles on the two domains of a configuration

The dipole datum is the affine-slope readout of the grandchild. The
centre bounds put it in the geometric regime of AZ 09:494 and 09:510.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open AnomalousScaling.LocalStability
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem twoLevel_latticePt_zero (n : ℤ) :
    latticePt n (0 : Fin d → ℤ) = (0 : Vec d) := by
  funext i
  simp [latticePt]

/-- The two inequalities for the grandchild centre used in the dipole estimates. -/
theorem twoLevel_pairIndex_centre_bounds {n L' L m : ℤ} (hLm : L < m)
    (i : pairIndex d n L' L m) :
    let y := latticePt n i.1.1
    let z := latticePt n i.1.2
    ‖z‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2) ∧ ‖z - y‖ ≤ (3 : ℝ) ^ (L - 2) / 2 := by
  intro y z
  have hy : y ∈ openCubeSet (originCube d (m - 2)) := i.2.1.2
  have hz : z - y ∈ openCubeSet (originCube d (L - 2)) := by
    have he : z - y = latticePt n (i.1.2 - i.1.1) := by
      funext a
      simp only [y, z, latticePt, Pi.smul_apply, Pi.sub_apply, Int.cast_sub, smul_eq_mul, mul_sub]
    rw [he]
    exact i.2.2.2
  rw [azDipole_originCube_eq_ball, Metric.mem_ball, dist_zero_right] at hy hz
  have hL : (3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) ^ (m - 2) / 3 := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨?_, hz.le⟩
  have ht := norm_add_le (z - y) y
  rw [sub_add_cancel] at ht
  linarith only [ht, hy, hz, hL]

/-- Existence of the slope dipole in a cube containing the fitting cube. -/
theorem exists_twoLevel_dipole [NeZero d] {b z : Vec d} {m l : ℤ}
    (hV : cube z l ⊆ cube b m) (e : Vec d) :
    ∃ φ : H10Function (cube b m), ∀ v : H10Function (cube b m),
      ∫ x in cube b m, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) *
          vecDot e (x - z) * v x := by
  let U := cube b m
  let V := cube z l
  let s : ℝ := 3 ^ l
  have hs : 0 < s := by positivity
  have hball : V = Metric.ball z (s / 2) := azDipole_cube_eq_ball z l
  have hU : IsOpenBoundedConvexDomain U := (isBox_cube b m).isDomain
  have hg : MemVectorL2 U (fun x ↦ -readoutFlux z l e x) :=
    ((memLp_readoutFlux z l e).restrict U).neg
  obtain ⟨φ, hφ⟩ := exists_h10Function_integral_vecDot_grad_eq hU (cube_isDomain b m).2.2 hg
  refine ⟨φ, fun v ↦ ?_⟩
  rw [hφ v]
  let g (x : Vec d) (i : Fin d) := 6 / s ^ (d + 2) * e i * ((s / 2) ^ 2 - (x i - z i) ^ 2)
  have hv : (volume V).toReal = s ^ d := hball.symm ▸ azDipole_volume_real_ball z hs
  have he (x : Vec d) : -readoutFlux z l e x = V.indicator g x := by
    by_cases hx : x ∈ V
    · have hx' : x ∈ cube z l := hx
      simp only [readoutFlux, Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      funext i
      change -(6 * (3 : ℝ) ^ (-2 * l) * (volume V).toReal⁻¹ * e i *
        ((x i - z i) ^ 2 - (3 : ℝ) ^ (2 * l) / 4)) = g x i
      rw [hv, neg_mul, mul_comm 2 l, zpow_mul, zpow_ofNat, zpow_neg]
      dsimp only [g, s]
      rw [pow_add, show (3 : ℝ) ^ (l * 2) = ((3 : ℝ) ^ l) ^ 2 by rw [zpow_mul, zpow_ofNat]]
      field_simp
      ring
    · have hx' : x ∉ cube z l := hx
      simp only [readoutFlux, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', neg_zero]
  have hi (x : Vec d) : vecDot (-readoutFlux z l e x) (v.toH1Function.grad x) =
      V.indicator (fun x ↦ vecDot (g x) (v.toH1Function.grad x)) x := by
    rw [he]
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hh := integral_congr_ae (μ := volume.restrict U) (.of_forall hi)
  rw [setIntegral_indicator (cube_isDomain z l).1.measurableSet,
    Set.inter_eq_self_of_subset_right hV] at hh
  refine hh.trans ?_
  rw [azDipole_coeff]
  change (∫ x in V, vecDot (g x) (v.toH1Function.grad x)) =
    ∫ x in V, 12 / s ^ (d + 2) * vecDot e (x - z) * v x
  rw [hball]
  exact (azDipole_pairing_eq hs (hball ▸ hV) v e).symm

end AnomalousScaling.TwoLevel
