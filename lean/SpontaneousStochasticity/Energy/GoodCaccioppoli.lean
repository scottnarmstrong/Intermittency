module

public import SpontaneousStochasticity.FractionalCaccioppoli.Applications
public import SpontaneousStochasticity.Interfaces.Energy
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Ambient.ScalarMatrix

/-! # The molecular energy estimate on the good base cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch03 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support
open FractionalCaccioppoli MeasureTheory ZeroTraceNegativeNorm
open scoped ENNReal

private theorem energy_of_elliptic_subcube {d : ℕ} (Q : Set (Vec d))
    {A : CoeffField d} {ν σ : ℝ} (hν : 0 ≤ ν) (hσ : 0 < σ)
    (hs : ∀ᵐ y ∂volume.restrict Q, symmPart (A y) = scalarMatrix ν) (f : Vec d → Vec d) :
    volumeAverage Q (coefficientEnergyDensity A f) / σ =
      (Interfaces.Energy.blockNormalizedEnergy ν σ Q f) ^ 2 := by
  have he : volumeAverage Q (coefficientEnergyDensity A f) =
      ν * volumeAverage Q (fun x => ‖HilbertVec.ofVec (f x)‖ ^ 2) := by
    unfold volumeAverage
    rw [mul_left_comm ν]
    apply congrArg ((volume Q).toReal⁻¹ * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    simp only [coefficientEnergyDensity, hy, matVecMul_scalarMatrix, vecDot_smul_right,
      HilbertVec.norm_sq_eq_vecDot]
  rw [he, Interfaces.Common.blockNormalizedEnergy, mul_pow, normalizedL2On_sq,
    Real.sq_sqrt (div_nonneg hν hσ.le)]
  ring

/-- At the two-scale separation used in the rate proof, the good lower
estimate has a dimension-only constant once the coarse ellipticity
factors are bounded. -/
theorem block_good_caccioppoli {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (a : CoeffFamily d) (ν σ T : ℝ),
      0 ≤ ν → 0 < σ → 0 < T →
      let k := m + 2
      let S := originCube d k
      let A : CoeffField d := (a.coeffOn S).toCoeffField
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      Book.Ch02.LambdaSq S (1 / 32) (.finite 2) a / σ ≤ T →
      σ / Book.Ch02.lambdaSq S (1 / 32) (.finite 2) a ≤ T →
      (∀ᵐ y ∂volume.restrict U, symmPart (A y) = scalarMatrix ν) →
      ∀ (w : H1Function Q) (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp S ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
        IsDivFormWeakSolutionOn A Q w g →
        Interfaces.Energy.blockNormalizedEnergy ν σ U w.grad ≤
          C * T ^ (9 / 5 : ℝ) *
            (((3 : ℝ) ^ m)⁻¹ * normalizedL2On Q (fun y => w y - volumeAverage Q w.toFun) +
              σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) *
                (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num, by norm_num⟩
                  FiniteLpExponent.two g).toReal) := by
  obtain ⟨C, hC, HC⟩ := fractionalCaccioppoli_threeSixteenths_good_translate (d := d)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro m a ν σ T hν hσ hT k S A Q U hupper hlower hsym w g hg hw
  have hr : 0 < (3 : ℝ) ^ k := by positivity
  have hsub : openCube (0 : Vec d) ((3 : ℝ) ^ (k - 1)) ⊆ Q := by
    change openCube (0 : Vec d) _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 hr]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hU : openCube (0 : Vec d) ((3 : ℝ) ^ (k - 2)) = U := by
    rw [show k - 2 = m by dsimp only [k]; omega]
  have hg₂ : MemLp (fun y => HilbertVec.ofVec (g (y + 0))) 2 (normalizedCubeMeasure S) := by
    simpa only [add_zero, FiniteLpExponent.two_exponent] using hg.1
  have hgW : MemCubeEuclideanWsp S ⟨3 / 8, by norm_num, by norm_num⟩
      FiniteLpExponent.two (fun y => g (y + 0)) := by simpa only [add_zero] using hg.2
  have hest := HC w hσ (Or.inr rfl) hupper hlower hsub hg₂ hgW
    (fun φ => by simpa only [sub_zero] using hw φ)
  rw [hU] at hest
  simp only [sub_zero, add_zero] at hest
  change volumeAverage U (coefficientEnergyDensity A w.grad) / σ ≤ _ at hest
  rw [energy_of_elliptic_subcube U hν hσ hsym] at hest
  let X := normalizedL2On Q (fun y => w y - volumeAverage Q w.toFun)
  let Y := σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) *
    (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g).toReal
  let t := ((3 : ℝ) ^ m)⁻¹
  have hX : 0 ≤ X := normalizedL2On_nonneg _ _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hmean : integralAverage Q w.toFun = volumeAverage Q w.toFun := rfl
  have hXsq : normalizedL2SqOnSet Q (fun y => w y - integralAverage Q w.toFun) = X ^ 2 := by
    rw [hmean, show X ^ 2 = _ from normalizedL2On_sq _ _]
    rfl
  have hWt : cubeBesovScaleWeight (-(3 / 8)) S = (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ)) := by
    rw [cubeBesovScaleWeight, cubeScaleFactor_originCube, ← Real.rpow_intCast_mul (by norm_num)]
    congr 1
    ring
  have hYeq : cubeBesovScaleWeight (-(3 / 8)) S *
      (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g).toReal / σ = Y := by
    rw [hWt, div_eq_mul_inv]
    dsimp only [Y]
    ring
  have hscale : Real.rpow 3 (-2 * (k : ℝ)) ≤ t ^ 2 := by
    have hg : -2 * (k : ℝ) ≤ -2 * (m : ℝ) := by
      have hh : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by dsimp only [k]; omega)
      linarith only [hh]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hg).trans_eq ?_
    dsimp only [t]
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  rw [hXsq, hYeq] at hest
  have hs : Real.rpow 3 (-2 * (k : ℝ)) * X ^ 2 + Y ^ 2 ≤ (t * X + Y) ^ 2 := by
    calc
      _ ≤ t ^ 2 * X ^ 2 + Y ^ 2 := add_le_add_left (mul_le_mul_of_nonneg_right hscale (sq_nonneg _)) _
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg ht hX) hY]
  have hfac : (Real.sqrt C * T ^ (9 / 5 : ℝ)) ^ 2 = C * T ^ (18 / 5 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_two, ← Real.rpow_mul hT.le]
    norm_num
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT.le _))
    (add_nonneg (mul_nonneg ht hX) hY))
  change (Interfaces.Energy.blockNormalizedEnergy ν σ U w.grad) ^ 2 ≤
    ((Real.sqrt C * T ^ (9 / 5 : ℝ)) * (t * X + Y)) ^ 2
  rw [mul_pow (Real.sqrt C * T ^ (9 / 5 : ℝ)), hfac]
  exact hest.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le (Real.rpow_nonneg hT.le _)))

end SpontaneousStochasticity.Energy
