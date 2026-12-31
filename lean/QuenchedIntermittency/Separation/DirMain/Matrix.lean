module

public import QuenchedIntermittency.Separation.DirField.Expect
public import QuenchedIntermittency.Separation.DirField.Rstar
import QuenchedIntermittency.Separation.Direction.Continuity
import QuenchedIntermittency.Separation.Direction.Moments
import AnomalousScaling.Fresh.Cov.Moments
import AnomalousScaling.Fresh.Fresh.Geometry
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # The strain approximation on the inner cube

The centre is compared with the stationary one-shell matrix, then the increment
estimate controls displacement from the centre. Both comparisons use the same
unit Cameron–Martin witness.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.TwoLevel
open scoped ENNReal Real

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- Replacing the one-shell matrix on the cube of scale `L` by the stationary one-shell matrix changes
its correlation with any unit `L²` variable by at most `B 3^{-d(L-1)/2}`. -/
theorem qidirC_centre_error (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (Mg : ABKModel d) (γ cG : ℝ), IsShellModel Mg γ cG →
      ∀ (L : ℤ) (a b : Fin d), ∀ {Z : (ℤ → ShellField d) → ℝ},
      MemLp Z 2 Mg.P.toMeasure → (∫ ω, Z ω ^ 2 ∂Mg.P.toMeasure) = 1 →
      |(∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) L) (ω 0) 0 a b * Z ω ∂Mg.P.toMeasure) -
        ∫ ω, oneShellStationary 0 (ω 0) a b * Z ω ∂Mg.P.toMeasure| ≤
          B * (3 : ℝ) ^ (-((d : ℝ) * (L - 1 : ℤ) / 2)) := by
  obtain ⟨S, hS, hstat⟩ := exists_oneShellStationary_bounds d
  obtain ⟨_, _, hT⟩ := qidirB_stationary_bounds d
  refine ⟨Real.sqrt S, Real.sqrt_pos.2 hS, fun Mg γ cG hM L a b Z hZ hZ₂ ↦ ?_⟩
  let U := cube_isDomain (0 : Vec d) L
  let P := Mg.P.toMeasure
  let pt (ω : ℤ → ShellField d) := oneShellMatrix U (ω 0) 0
  let lim (ω : ℤ → ShellField d) := oneShellStationary 0 (ω 0)
  have hz (i : ℤ) : (0 : Vec d) ∈ cube (0 : Vec d) i := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hρ := euclideanBall_subset_cube_of_mem_inner (hz (L - 2))
  have hstat' := (hstat Mg γ cG hM 0 0).2.2 _ U _ (zpow_pos three_pos _) hρ
  have hbound := (lintegral_oneShellEntry_sq_le P (fun ω ↦ pt ω - lim ω) a b).trans hstat'
  have hmeas : Measurable fun ω ↦ pt ω a b - lim ω a b :=
    ((measurable_oneShellMatrix U (hz L) a b).comp (measurable_pi_apply 0)).sub
      ((measurable_oneShellStationary_apply 0 a b).comp (measurable_pi_apply 0))
  have hpow : S * ((3 : ℝ) ^ (L - 1))⁻¹ ^ d =
      (Real.sqrt S * (3 : ℝ) ^ (-((d : ℝ) * (L - 1 : ℤ) / 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS.le, ← qidirB_sqrt_inv_pow d (L - 1),
      Real.sq_sqrt (by positivity)]
  have hbound' : ∫⁻ ω, ENNReal.ofReal ((pt ω a b - lim ω a b) ^ 2) ∂P ≤
      ENNReal.ofReal ((Real.sqrt S * (3 : ℝ) ^ (-((d : ℝ) * (L - 1 : ℤ) / 2))) ^ 2) := by
    simpa only [hpow, Matrix.sub_apply, Int.cast_zero, mul_zero, Real.rpow_zero, one_mul, mul_one,
      zpow_zero, one_div] using hbound
  obtain ⟨hΔ, hΔ₂⟩ := memLp_two_and_integral_sq_le_of_lintegral hmeas hbound'
  have hs := ((hT Mg γ cG hM).1 a b).1
  have hp : MemLp (fun ω ↦ pt ω a b) 2 P := by
    convert hΔ.add hs using 1
    ext ω
    exact (sub_add_cancel _ _).symm
  change |(∫ ω, pt ω a b * Z ω ∂P) - ∫ ω, lim ω a b * Z ω ∂P| ≤ _
  have hpZ : Integrable (fun ω ↦ pt ω a b * Z ω) P := hp.integrable_mul hZ
  have hsZ : Integrable (fun ω ↦ lim ω a b * Z ω) P := hs.integrable_mul hZ
  rw [← integral_sub hpZ hsZ]
  simp_rw [← sub_mul]
  have h := qidir_abs_integral_mul_le (f := fun ω ↦ pt ω a b - lim ω a b) hΔ hZ
  rw [hZ₂, Real.sqrt_one, mul_one] at h
  exact h.trans ((Real.sqrt_le_sqrt hΔ₂).trans_eq (Real.sqrt_sq (by positivity)))

/-- The expected direction matrix on `□_{-J}` approximates the strain entrywise at
the sum of the stationary comparison error and the one-shell spatial modulus. -/
theorem qidirC_matrix (d : ℕ) [NeZero d] (cG : ℝ) (hcG : 0 < cG) :
    ∃ (rstar : ℕ) (C : ℝ), 0 < C ∧ ∀ (Mg : ABKModel d) (γ : ℝ), IsShellModel Mg γ cG →
      IsRotationInvariant Mg → ∀ r₀ : ℤ, (rstar : ℤ) ≤ r₀ →
      Real.sqrt d ≤ 4 * (3 : ℝ) ^ r₀ ∧ 0 < qidirB_norm Mg r₀ ∧
      ∀ (f : ShellField d),
      (∀ x i m, f x i m = ∫ j, j x i m * ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j)
        ∂(ShellField.zeroShellLaw Mg.P).toMeasure) →
      MemLp (fun j ↦ (qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j) 2
        (ShellField.zeroShellLaw Mg.P).toMeasure →
      (∫ j, ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j) ^ 2
        ∂(ShellField.zeroShellLaw Mg.P).toMeasure) = 1 →
      ∀ (L J : ℤ), r₀ + 3 ≤ L → 2 ≤ J → ∀ y ∈ cube (0 : Vec d) (-J), ∀ a b : Fin d,
      |oneShellMatrix (cube_isDomain (0 : Vec d) L) f y a b - qidirB_strain d cG a b| ≤
        C * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) := by
  obtain ⟨rstar, A, hA, hstar⟩ := qidirB_exists_rstar d cG hcG
  obtain ⟨B, hB, hcentre⟩ := qidirC_centre_error d
  obtain ⟨D, hD, hinc⟩ := qidir_exists_expect_increment.{0} d
  have hlam : 0 < qidirB_lambdaG d cG := by
    unfold qidirB_lambdaG
    exact Real.sqrt_pos.2 (div_pos (mul_pos hcG (Real.log_pos (by norm_num))) (by positivity))
  let C := A + B + D * (2 * d)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨rstar, C, hC, fun Mg γ hM hI r₀ hr ↦ ?_⟩
  obtain ⟨hgeom, hσ, hstrain⟩ := hstar Mg γ hM hI r₀ hr
  refine ⟨hgeom, (half_pos hlam).trans_le hσ, fun f hf hY hY₂ L J hL hJ y hy a b ↦ ?_⟩
  let Y (j : ShellField d) := (qidirB_norm Mg r₀)⁻¹ * qidirB_X r₀ j
  let P := Mg.P.toMeasure
  let Z (ω : ℤ → ShellField d) := Y (ω 0)
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) P
      (ShellField.zeroShellLaw Mg.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
  have hZ : MemLp Z 2 P := hY.comp_measurePreserving hmp
  have hZ₂ : (∫ ω, Z ω ^ 2 ∂P) = 1 := by
    change (∫ ω, (fun j ↦ Y j ^ 2) (ω 0) ∂P) = 1
    rw [← integral_map hmp.aemeasurable (hY.aemeasurable.pow_const 2).aestronglyMeasurable,
      hmp.map_eq]
    exact hY₂
  have h₀ : (0 : Vec d) ∈ cube (0 : Vec d) L := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hyL := chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega) hy
  let P₀ := ∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) L) (ω 0) 0 a b * Z ω ∂P
  let Pstat := ∫ ω, oneShellStationary 0 (ω 0) a b * Z ω ∂P
  let t := (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2))
  let s := (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)
  have hJr : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs : 0 ≤ s := mul_nonneg (by linarith only [hJr]) (by positivity)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hin := hinc Mg γ cG hM (P' := P) (g := id) measurable_id Measure.map_id L y 0 hyL h₀ hZ a b
  rw [hZ₂, Real.sqrt_one, mul_one] at hin
  have hside : y ∈ sideCube (0 : Vec d) ((3 : ℝ) ^ (-J)) := compare_mem_cube.mp hy
  have hmod := shellModulus_sideCube_le (k := 0) (L := -J) (Nat.pos_of_ne_zero (NeZero.ne d))
    (zpow_pos three_pos _) le_rfl (by omega) hside
  have hmod' : Real.sqrt (vecNormSq (y - 0)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (y - 0)))) ≤
      (2 * (d : ℝ)) * s := by
    rw [show euclideanDist y (0 : Vec d) = Real.sqrt (vecNormSq (y - 0)) from rfl] at hmod
    simpa only [s, zpow_zero, div_one, zero_sub, neg_neg, sub_zero, one_div, mul_assoc] using hmod
  have hy0 : |oneShellMatrix (cube_isDomain (0 : Vec d) L) f y a b - P₀| ≤ D * (2 * d) * s := by
    rw [← qidirB_expect_field Mg hM r₀ f hf L a b y hyL]
    exact hin.trans ((mul_le_mul_of_nonneg_left hmod' hD.le).trans_eq (by ring))
  have hscale : (3 : ℝ) ^ (-((d : ℝ) * (L - 1 : ℤ) / 2)) ≤ t := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (r₀ : ℝ) ≤ ((L - 1 : ℤ) : ℝ) := by exact_mod_cast (show r₀ ≤ L - 1 by omega)
    exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num))
  have h0stat : |P₀ - Pstat| ≤ B * t :=
    (hcentre Mg γ cG hM L a b hZ hZ₂).trans (mul_le_mul_of_nonneg_left hscale hB.le)
  calc
    _ ≤ |oneShellMatrix (cube_isDomain (0 : Vec d) L) f y a b - P₀| +
        |P₀ - Pstat| + |Pstat - qidirB_strain d cG a b| := by
      rw [show oneShellMatrix (cube_isDomain (0 : Vec d) L) f y a b - qidirB_strain d cG a b =
        (oneShellMatrix (cube_isDomain (0 : Vec d) L) f y a b - P₀ + (P₀ - Pstat)) +
          (Pstat - qidirB_strain d cG a b) by ring]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ D * (2 * d) * s + B * t + A * t := add_le_add (add_le_add hy0 h0stat) (hstrain a b)
    _ ≤ C * (t + s) := by
      dsimp only [C]
      nlinarith only [mul_nonneg hA.le hs, mul_nonneg hB.le hs,
        mul_nonneg (show 0 ≤ D * (2 * (d : ℝ)) by positivity) ht]

end QuenchedIntermittency.Separation
