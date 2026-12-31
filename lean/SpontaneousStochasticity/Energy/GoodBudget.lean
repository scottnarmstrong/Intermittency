module

public import SpontaneousStochasticity.Radial.PhysicalComparison
public import SpontaneousStochasticity.Energy.AverageMoment
public import SpontaneousStochasticity.Interfaces.Energy

/-! # The radial comparison budget on the common good event -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open MeasureTheory FractionalNecas Radial Algsuperdiff.Section4.Support
open Interfaces.Energy
open scoped ENNReal

/-- On the good event the radial budget on either parent cube is at most
a dimension-dependent multiple of the tolerance times the energy on the
enlarged cube. The constants are the defect factor two and the bound five
on the quadratic defect multiplier. -/
theorem block_good_radial_budget {d : ℕ} [NeZero d] (z : Vec d) (k : ℤ)
    (a : CoeffOn (cubeDomain (originCube d k))) {ν σ η K C U : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (w : H1Function (openCube z ((3 : ℝ) ^ k))) (g : Vec d → Vec d)
    (hdef : HomogenizationErrorOnCube (originCube d k) (1 / 32) .infinity (.finite 2)
      (rootPointwiseCoeffFamily (originCube d k) a) (scalarMatrix σ) ≤ 2 * η)
    (henergy : blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ k)) w.grad ≤ K * U)
    (hload : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g) 2
        ((necasCubeMeasure z ((3 : ℝ) ^ k)).prod (volume.restrict (openCube z ((3 : ℝ) ^ k)))) ≤
        ENNReal.ofReal (C * η * U)) :
    radialPhysicalBudget z k a ν σ w g ≤ ENNReal.ofReal ((2 * K + 5 * C) * η * U) := by
  let r := (3 : ℝ) ^ k
  let Q := openCube z r
  let E := ENNReal.ofReal (HomogenizationErrorOnCube (originCube d k) (1 / 32) .infinity
    (.finite 2) (rootPointwiseCoeffFamily (originCube d k) a) (scalarMatrix σ))
  have hr : 0 < r := by dsimp only [r]; positivity
  have he : E ≤ ENNReal.ofReal (2 * η) := ENNReal.ofReal_le_ofReal hdef
  have he2 : E ≤ 2 := he.trans (by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hη₁]))
  have hmult : 1 + E ^ (2 : ℕ) ≤ 5 := by
    calc
      _ ≤ 1 + (2 : ℝ≥0∞) ^ (2 : ℕ) := add_le_add_right (pow_le_pow_left' he2 _) 1
      _ = 5 := by norm_num
  have hg : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 (necasCubeMeasure z r) := by
    rw [necas_cube_measure_eq_restrict z hr]
    exact ((HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' w.grad_memVectorL2).smul_measure
      ENNReal.ofReal_ne_top
  have hnorm := block_normalizedL2On_eq_eLpNorm z hr hg
  have he' : (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (necasCubeMeasure z r) ≤ ENNReal.ofReal (K * U) := by
    rw [← hnorm, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hν.le hσ.le) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal henergy
  let F := eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g)
    2 ((necasCubeMeasure z r).prod (volume.restrict Q))
  have hf' : ((ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (3 ^ ((3 / 8 : ℝ) * (k : ℝ)))) * F ≤
      ENNReal.ofReal (C * η * U) := by
    rw [← ENNReal.ofReal_inv_of_pos hσ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    exact hload
  change E * _ + (1 + E ^ (2 : ℕ)) * (ENNReal.ofReal σ)⁻¹ *
    ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) * F ≤ _
  rw [mul_assoc (1 + E ^ (2 : ℕ)), mul_assoc (1 + E ^ (2 : ℕ))]
  refine (add_le_add (mul_le_mul' he he') (mul_le_mul' hmult hf')).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 5), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * η),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SpontaneousStochasticity.Energy
