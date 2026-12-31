module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Model.Core.Model
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
public import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
public import Algsuperdiff.Section4.Support.Events
import Algsuperdiff.Section3.Provider.Stream.TranslatedTransport

/-!
# Gaussian shell tails on a path cube

AZ 05:276. The half-open lattice cubes cover the path cube without any
excluded internal faces. The single-cube bounds use the J2 observable.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

noncomputable def countLocalShellGauge (γ : ℝ) (k : ℤ) (j : ShellField d) : ℝ :=
  (3 : ℝ) ^ (-(γ * k)) * (Cutoff.localCubeControl k j + (3 : ℝ) ^ k * localCubeDerivNorm k j +
    (3 : ℝ) ^ (2 * k) * localCubeSecondDerivNorm k j)

theorem measurable_countLocalShellGauge (γ : ℝ) (k : ℤ) :
    Measurable (countLocalShellGauge (d := d) γ k) :=
  measurable_const.mul (((Cutoff.measurable_localCubeControl k).add
    (measurable_const.mul (measurable_localCubeDerivNorm k))).add
    (measurable_const.mul (measurable_localCubeSecondDerivNorm k)))

theorem countLocalShellGauge_scale_le (M : ABKModel d) (k : ℤ) (j : ShellField d) :
    countLocalShellGauge M.gamma k (ShellField.triadicScale M.gamma k j) ≤
      ShellField.j2Observable d j := by
  have hd : (1 : ℝ) ≤ d := by
    exact_mod_cast (one_le_two.trans M.shellPrefix.dimension : 1 ≤ d)
  have hds : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
  unfold countLocalShellGauge
  rw [Cutoff.localCubeControl_triadicScale, localCubeDerivNorm_triadicScale,
    localCubeSecondDerivNorm_triadicScale, sub_self, Cutoff.localCubeControl_zero_eq_unitCubeValueNorm,
    localCubeDerivNorm_zero, localCubeSecondDerivNorm_zero]
  have hval (a : ℝ) : (3 : ℝ) ^ (-(M.gamma * (k : ℝ))) *
      ((3 : ℝ) ^ (a * (k : ℝ)) * (3 : ℝ) ^ ((M.gamma - a) * (k : ℝ))) = 1 := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    rw [show -(M.gamma * (k : ℝ)) + (a * k + (M.gamma - a) * k) = 0 by ring, Real.rpow_zero]
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_intCast (3 : ℝ) k, ← Real.rpow_intCast (3 : ℝ) (2 * k)]
  push_cast
  let c := (3 : ℝ) ^ (-(M.gamma * (k : ℝ)))
  have hzero : c * (3 : ℝ) ^ (M.gamma * (k : ℝ)) = 1 := by
    dsimp only [c]
    rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
  have hval₁ : c * ((3 : ℝ) ^ (k : ℝ) * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))) = 1 := by
    simpa only [one_mul] using hval 1
  change c * _ ≤ _
  calc
    _ = (c * (3 : ℝ) ^ (M.gamma * (k : ℝ))) * ShellField.unitCubeValueNorm j +
        (c * ((3 : ℝ) ^ (k : ℝ) * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)))) *
          ShellField.unitCubeDerivNorm j +
        (c * ((3 : ℝ) ^ (2 * (k : ℝ)) * (3 : ℝ) ^ ((M.gamma - 2) * (k : ℝ)))) *
          ShellField.unitCubeSecondDerivNorm j := by ring
    _ ≤ _ := by
      rw [hzero, hval₁, hval 2, one_mul, one_mul, one_mul]
      unfold ShellField.j2Observable
      exact add_le_add (add_le_add_right
        (le_mul_of_one_le_left (ShellField.unitCubeDerivNorm_nonneg _) hds) _)
        (le_mul_of_one_le_left (ShellField.unitCubeSecondDerivNorm_nonneg _) hd)

theorem countLocalShellGauge_tail (M : ABKModel d) (k : ℤ) (c : Vec d) (t : ℝ) (ht : 1 ≤ t) :
    M.P.toMeasure {ω | t < countLocalShellGauge M.gamma k (ShellField.translate c (ω k))} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  let F := countLocalShellGauge (d := d) M.gamma k
  have hF : Measurable F := measurable_countLocalShellGauge M.gamma k
  let E := {z : ℝ | t < z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id
  have hm : Measurable (fun ω : ℤ → ShellField d ↦ F (ShellField.translate c (ω k))) :=
    (hF.comp (ShellField.measurable_translate c)).comp (measurable_pi_apply k)
  change M.P.toMeasure ((fun ω : ℤ → ShellField d ↦ F (ShellField.translate c (ω k))) ⁻¹' E) ≤ _
  rw [← Measure.map_apply hm hE, map_shellObservable_translate_eq M k c F hF,
    Cutoff.map_shellObservable_eq_zero_triadicScale M k F hF]
  have hm' : Measurable (fun j ↦ F (ShellField.triadicScale M.gamma k j)) :=
    hF.comp (ShellField.measurable_triadicScale M.gamma k)
  rw [Measure.map_apply hm' hE]
  exact (measure_mono (fun j hj ↦ lt_of_lt_of_le hj (countLocalShellGauge_scale_le M k j))).trans
    (zeroShell_j2Observable_gaussian_tail M t ht)

theorem countZeta_le_gauge_of_lattice (M : ABKModel d) (T : Finset ℤ) (x : Vec d)
    (l k : ℤ) (ω : ℤ → ShellField d) (t : ℝ)
    (h : ∀ w ∈ latticeCubeFinset d k (max l k),
        countLocalShellGauge M.gamma k
          (ShellField.translate (pathCentre T l x + triadicLatticePoint k w) (ω k)) ≤ t) :
    countZeta M.gamma T ω x l k ≤ ENNReal.ofReal t := by
  refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  let c := pathCentre T l x
  have hy₀ : y - c ∈ openCubeSet (originCube d l) := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hy
    exact hy
  have hbig : y - c ∈ openCubeSet (originCube d (max l k)) := by
    rw [mem_openCubeSet_originCube_iff] at hy₀ ⊢
    intro i
    have hh := hy₀ i
    have hpow : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ max l k :=
      zpow_le_zpow_right₀ (by norm_num) (le_max_left ..)
    exact ⟨by linarith only [hh.1, hpow], by linarith only [hh.2, hpow]⟩
  obtain ⟨w, hw, hwin⟩ := exists_mem_latticeCubeSet_sub_mem_cubeSet (le_max_right l k) hbig
  let p := c + triadicLatticePoint k w
  let z := y - c - triadicLatticePoint k w
  let j := ShellField.translate p (ω k)
  have hzy : z + p = y := by dsimp [z, p]; abel
  have h0 := matrixOperatorNorm_le_localCubeControl_cubeSet k j hwin
  have h1 := matrixDerivativeNorm_deriv_le_localCubeDerivNorm_cubeSet k j hwin
  have h2 := matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_cubeSet k j hwin
  dsimp only [j] at h0 h1 h2
  rw [ShellField.translate_apply, hzy] at h0
  rw [ShellField.translate_deriv, hzy] at h1
  rw [ShellField.translate_secondDeriv, hzy] at h2
  have hw' := (mem_latticeCubeFinset_iff (le_max_right l k) w).2 hw
  refine le_trans ?_ (h w hw')
  unfold countLocalShellGauge countShellSize
  gcongr

/-- The first tail bound of AZ 05:276 with a half-open lattice cover. -/
theorem pre_count_zeta_tail (M : ABKModel d) (T : Finset ℤ) (x : Vec d)
    (l k : ℤ) (t : ℝ) (ht : 1 ≤ t) :
    M.P.toMeasure {ω | ENNReal.ofReal t < countZeta M.gamma T ω x l k} ≤
      ENNReal.ofReal (((3 : ℝ) ^ d) ^ (l - k).toNat * Real.exp (-(t ^ 2))) := by
  classical
  let F := latticeCubeFinset d k (max l k)
  let E (w : Fin d → ℤ) := {ω : ℤ → ShellField d | t < countLocalShellGauge M.gamma k
    (ShellField.translate (pathCentre T l x + triadicLatticePoint k w) (ω k))}
  have hsub : {ω | ENNReal.ofReal t < countZeta M.gamma T ω x l k} ⊆ ⋃ w ∈ F, E w := by
    intro ω hω
    by_contra! h
    apply (not_lt_of_ge (countZeta_le_gauge_of_lattice M T x l k ω t ?_)) hω
    intro w hw
    exact le_of_not_gt (fun hbad ↦ h (Set.mem_iUnion₂.2 ⟨w, hw, hbad⟩))
  have hcard : F.card = ((3 : ℕ) ^ d) ^ (l - k).toNat := by
    have h := latticeCubeFinset_card (d := d) (le_max_right l k)
    change F.card = _ at h
    rcases le_total l k with hl | hk
    · have hzero : (l - k).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
      simpa only [max_eq_right hl, sub_self, Int.toNat_zero, hzero] using h
    · simpa only [max_eq_left hk] using h
  calc
    _ ≤ ∑ w ∈ F, M.P.toMeasure (E w) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _w ∈ F, ENNReal.ofReal (Real.exp (-(t ^ 2))) :=
      Finset.sum_le_sum fun w _ ↦ countLocalShellGauge_tail M k _ t ht
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      simp only [hcard, Nat.cast_pow, Nat.cast_ofNat]

end AnomalousScaling
