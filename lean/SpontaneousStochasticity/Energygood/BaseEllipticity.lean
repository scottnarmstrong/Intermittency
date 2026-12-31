module

public import SpontaneousStochasticity.Interfaces.Energygood
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section3.Provider.ErrorComparison.OneCube
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import SpontaneousStochasticity.Defect.DefectMeasurable

/-! # The two signed base ellipticity bounds on the block good event -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Energygood
open Algsuperdiff.Section3.Provider.ErrorComparison

private theorem block_defect_scale_factor {j : ℕ} (hj : j ≤ 3) :
    Real.rpow 3 ((1 / 32 : ℝ) * (j : ℝ)) ≤ 2 := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  calc
    _ ≤ Real.rpow 3 (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hj'])
    _ ≤ 2 := by
      change (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.2 (by norm_num)

/-- A bound for the signed defect descends to each of the four concentric cubes. -/
theorem blockLocalDefect_le_two_tolerance {d : ℕ} [NeZero d]
    (ν : {v : ℝ // 0 < v}) (σ : ℝ) {m k : ℤ} (hm : m ≤ k) (hk : k ≤ m + 3)
    (adjoint : Bool) (ω : ShellSequence d) {η : ℝ}
    (hTop : blockLocalDefect ν σ m (m + 3) adjoint ω ≤ η) :
    blockLocalDefect ν σ m k adjoint ω ≤ 2 * η := by
  let κ := blockLocalSkew m ω
  let a := Interfaces.Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
  have h := homogenizationErrorOnCube_infinity_finite_le_of_mem_descendantsAtScale
    a (scalarMatrix σ) (by norm_num : (0 : ℝ) < 1 / 32)
    (by norm_num : (1 : ℝ) ≤ 2) (originCube_mem_descendantsAtScale (d := d) hk)
  change blockLocalDefect ν σ m k adjoint ω ≤
    Real.rpow 3 ((1 / 32 : ℝ) * ((m + 3 - k).toNat : ℝ)) *
      blockLocalDefect ν σ m (m + 3) adjoint ω at h
  exact h.trans (mul_le_mul (block_defect_scale_factor (by omega)) hTop
    (Defect.finiteCutoff_defect_nonneg (originCube d (m + 3)) a (by norm_num) σ)
    (by norm_num))

/-- The good event bounds the base ellipticities for both orientations
on all four cubes, as in sections/06-rate.tex:119–122 and 142. -/
theorem blockGoodIStmt_cond : blockGoodIStmt := by
  intro d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨1, 20 * (d : ℝ), zero_lt_one, le_rfl, by positivity, ?_⟩
  intro gamma cstar _ _ P hP ν m c1 h0 _ η _ hη₁
  dsimp only
  refine Filter.Eventually.of_forall fun ω hω k hmk hk => ?_
  let σ : ℝ := effectiveDiffusivity P hP m ν
  have hTop : max (blockLocalDefect ν σ m (m + 3) false ω)
      (blockLocalDefect ν σ m (m + 3) true ω) ≤ η := hω.1
  have hsign (adjoint : Bool) : blockLocalDefect ν σ m k adjoint ω ≤ 2 * η := by
    refine blockLocalDefect_le_two_tolerance ν σ hmk hk adjoint ω ?_
    cases adjoint
    · exact (le_max_left _ _).trans hTop
    · exact (le_max_right _ _).trans hTop
  refine ⟨max_le (hsign false) (hsign true), fun adjoint => ?_⟩
  let Q := originCube d k
  let κ := blockLocalSkew m ω
  let a := Interfaces.Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hbase := weightedEllipticity_finite_two_le_card_mul_homogenizationError_sq_add_one
    Q a (by norm_num : (0 : ℝ) < 1 / 32) hσ
  have hnonneg : 0 ≤ blockLocalDefect ν σ m k adjoint ω :=
    Defect.finiteCutoff_defect_nonneg Q a (by norm_num) σ
  have hle : blockLocalDefect ν σ m k adjoint ω ≤ 2 :=
    (hsign adjoint).trans (by linarith only [hη₁])
  have hsq := pow_le_pow_left₀ hnonneg hle 2
  change σ⁻¹ * LambdaSq Q (1 / 32) (.finite 2) a +
    σ * (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ ≤ _
  refine hbase.trans ?_
  rw [Fintype.card_fin]
  change 4 * (d : ℝ) * ((blockLocalDefect ν σ m k adjoint ω) ^ 2 + 1) ≤ 20 * d
  calc
    _ ≤ 4 * (d : ℝ) * (2 ^ (2 : ℕ) + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hsq 1) (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Energygood
