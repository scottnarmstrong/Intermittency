module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.pathIncrement

import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Frozen.cutoffDiffusion_duality
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Martingale.Basic
import SpontaneousStochasticity.Tight.DiscountedExit
import SpontaneousStochasticity.Viscous.Killed.Cube

/-!
# The path increment started in one cell

`sections/12-paths.tex:36-48`. On the event that the particle started in the cell `P = y + □_l` stays in
`E = y + □_{l+1}` up to the time `t`, its increment is compared with a reference value `u(z)`, `z ∈ P`. By the duality
of the killed diffusions the law of the particle at the time `t` has a density at most one, and the average over
`z ∈ P` gives the double integral of `|u(x) - u(z)|^p` over `P × E`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- `(|a - c| + |c - b|)^p ≤ 2^p (|a - c|^p + |b - c|^p)`, in `[0, ∞]`. -/
theorem ofReal_abs_sub_rpow_le (a b c : ℝ) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (|a - b| ^ p) ≤ ENNReal.ofReal (2 ^ p) *
      (ENNReal.ofReal (|a - c| ^ p) + ENNReal.ofReal (|b - c| ^ p)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : |a - b| ≤ 2 * max |a - c| |b - c| := by
    have := abs_sub_le a c b
    rw [abs_sub_comm c b] at this
    linarith [le_max_left |a - c| |b - c|, le_max_right |a - c| |b - c|]
  refine (Real.rpow_le_rpow (abs_nonneg _) h hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |a - c| |b - c| with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- For a particle killed at the exit from the cube `E`, the integral over the starting points of the mean of `φ(X_t)`
is at most the integral of `φ`. -/
private theorem lintegral_alive_le (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (y : Vec d) (l : ℤ) {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ)
    (t : ℝ≥0) :
    ∫⁻ x in cube y l, ∫⁻ w, {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (cube y l) w}.indicator
      (fun w ↦ φ (w t)) w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure ≤ ∫⁻ x in cube y l, φ x := by
  have hE : matVecMul (1 : Mat d) '' openCube y ((3 : ℝ) ^ l) = cube y l := by
    rw [ivcell_cube_eq_openCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
  have h := cutoffDiffusion_duality hd hγ M m hω (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) y
    (by positivity : (0 : ℝ) < 3 ^ l) φ (fun _ ↦ 1) hφ measurable_const t
  simp only [hE, one_mul] at h
  rw [h]
  refine lintegral_mono fun x ↦ mul_le_of_le_one_right zero_le ?_
  exact (lintegral_mono (Set.indicator_le_self' fun _ _ ↦ zero_le)).trans_eq (by simp)

/-- **One cell.** If the particle started in `P = y + □_l` leaves `E = y + □_{l+1} ⊆ □_m` before `t` with probability at
most `ε`, the integral over `P` of the moment of its increment is at most the double integral of `|u(x) - u(z)|^p` over
`P × E`, up to `2^{p+1} / |P|`, plus `ε |P| (√d 3^m)^p`. -/
theorem lintegral_cell_increment_le (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m l : ℤ}
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) {y : Vec d}
    (hE : cube y (l + 1) ⊆ cube 0 m) {p : ℝ} (hp : 0 < p) {t : ℝ≥0} {ε : ℝ≥0∞}
    (hexit : ∀ x ∈ cube y l, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
      {w | ContinuousPath.exitTime (cube y (l + 1)) w ≤ t} ≤ ε) :
    ∫⁻ x in cube y l, ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w| ^ p)
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure ≤
      ENNReal.ofReal (2 ^ p) * 2 * ((volume (cube y l))⁻¹ * ∫⁻ z in cube y l, ∫⁻ x in cube y (l + 1),
        ENNReal.ofReal (|continuousSolution M m ξ ω x - continuousSolution M m ξ ω z| ^ p)) +
      ε * ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ m) ^ p) * volume (cube y l) := by
  have : NeZero d := ⟨by omega⟩
  set u := continuousSolution M m ξ ω with hu
  have huc : Continuous u := (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  set L := fun x ↦ (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hL
  set A : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (cube y (l + 1)) w} with hA
  set B : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ m) ^ p) with hB
  set φ : Vec d → Vec d → ℝ≥0∞ := fun z x ↦ ENNReal.ofReal (|u x - u z| ^ p) with hφ
  have hφm (z : Vec d) : Measurable (φ z) :=
    ((huc.sub continuous_const).abs.rpow_const fun _ ↦ .inr hp.le).measurable.ennreal_ofReal
  have hAm : MeasurableSet Aᶜ :=
    (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime _ (cube_isDomain y (l + 1)).1)).compl
  have hPE : cube y l ⊆ cube y (l + 1) := TwoLevel.chainA_cube_subset y (by omega)
  have hP0 : volume (cube y l) ≠ 0 := (volume_cube_pos _ _).ne'
  have hPt : volume (cube y l) ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hc2 : ENNReal.ofReal (2 ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the path of a particle which stays in `E`
  have hpath (x z : Vec d) (w : ContinuousPath (Vec d)) (hw : w 0 = x) :
      ENNReal.ofReal (|pathIncrement (cube 0 m) u t w| ^ p) ≤
        ENNReal.ofReal (2 ^ p) * (A.indicator (fun w ↦ φ z (w t)) w + φ z x) + Aᶜ.indicator (fun _ ↦ B) w := by
    by_cases hwA : w ∈ A
    · refine le_trans ?_ le_self_add
      have ht : (t : ℝ≥0∞) ≤ ContinuousPath.exitTime (cube 0 m) w :=
        (le_of_lt hwA).trans (ContinuousPath.exitTime_mono hE w)
      have hst : stoppedTime (cube 0 m) t w = t := by rw [stoppedTime, min_eq_left ht, ENNReal.toNNReal_coe]
      rw [Set.indicator_of_mem hwA, pathIncrement, hst, hw]
      exact ofReal_abs_sub_rpow_le _ _ _ hp
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem (show w ∈ Aᶜ from hwA)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
        (Process.ljmartA_abs_pathIncrement_le M m hξ ω t w) hp.le)
  have hx (z x : Vec d) (hx : x ∈ cube y l) : ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) u t w| ^ p) ∂L x ≤
      ENNReal.ofReal (2 ^ p) * (∫⁻ w, A.indicator (fun w ↦ φ z (w t)) w ∂L x + φ z x) + ε * B := by
    refine (lintegral_mono_ae ((Process.ljmartA_ae_start hd hγ _ m hω x).mono fun w hw ↦ hpath x z w hw)).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hAm), lintegral_const_mul' _ _ hc2,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_const hAm,
      mul_comm B]
    refine add_le_add le_rfl (mul_le_mul' ((measure_mono fun w hw ↦ ?_).trans (hexit x hx)) le_rfl)
    exact not_lt.1 (show ¬(t : ℝ≥0∞) < ContinuousPath.exitTime (cube y (l + 1)) w from hw)
  -- the integral over the starting points, for one reference point
  set X := ∫⁻ x in cube y l, ∫⁻ w, ENNReal.ofReal (|pathIncrement (cube 0 m) u t w| ^ p) ∂L x with hX
  have hz (z : Vec d) : X ≤ ENNReal.ofReal (2 ^ p) * 2 * (∫⁻ x in cube y (l + 1), φ z x) +
      ε * B * volume (cube y l) := by
    refine (setLIntegral_mono' (measurableSet_cube _ _) fun x h ↦ hx z x h).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ hc2,
      lintegral_add_right _ (hφm z), mul_assoc _ 2, two_mul]
    refine add_le_add (mul_le_mul' le_rfl (add_le_add ?_ (lintegral_mono_set hPE))) le_rfl
    exact (lintegral_mono_set hPE).trans (lintegral_alive_le M hd hγ m hω y (l + 1) (hφm z) t)
  have h1 : X * volume (cube y l) ≤ ENNReal.ofReal (2 ^ p) * 2 *
      (∫⁻ z in cube y l, ∫⁻ x in cube y (l + 1), φ z x) + ε * B * volume (cube y l) * volume (cube y l) := by
    rw [← setLIntegral_const, ← setLIntegral_const, ← lintegral_const_mul' _ _ (by finiteness),
      ← lintegral_add_right _ measurable_const]
    exact lintegral_mono fun z ↦ hz z
  calc X = X * volume (cube y l) * (volume (cube y l))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hP0 hPt, mul_one]
    _ ≤ _ := mul_le_mul' h1 le_rfl
    _ = _ := by
        rw [add_mul, mul_assoc _ (volume (cube y l)) (volume (cube y l))⁻¹, ENNReal.mul_inv_cancel hP0 hPt, mul_one]
        ring

end ScalarMultifractal.Paths.Rate
