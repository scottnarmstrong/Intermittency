module

public import SpontaneousStochasticity.FractionalCaccioppoli.Applications
public import SpontaneousStochasticity.Interfaces.Energy
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
import all SpontaneousStochasticity.Energy.GoodCaccioppoli

/-! # The translated Caccioppoli estimate used on good cells -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization Homogenization.Book.Ch03 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Section4.Support
open FractionalCaccioppoli MeasureTheory

private theorem localBlock_caccioppoli_sqrt {D C T X Y a : ℝ} (hC : 0 < C) (hT : 0 ≤ T)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (h : D ^ 2 ≤ C * T ^ (18 / 5 : ℝ) * (a ^ 2 * X ^ 2 + Y ^ 2)) :
    D ≤ Real.sqrt C * T ^ (9 / 5 : ℝ) * (a * X + Y) := by
  have hfac : (Real.sqrt C * T ^ (9 / 5 : ℝ)) ^ 2 = C * T ^ (18 / 5 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_two, ← Real.rpow_mul hT]
    norm_num
  have hs : a ^ 2 * X ^ 2 + Y ^ 2 ≤ (a * X + Y) ^ 2 := by
    nlinarith only [mul_nonneg (mul_nonneg ha hX) hY]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt C * T ^ (9 / 5 : ℝ)), hfac]
  exact h.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- The good coarse tests bound the square root of the normalized energy
two scales inside the outer window. The patch can be off center, as long
as its triple lies in the same outer window. -/
theorem localBlock_windowEnergy {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (z x : Vec d) (a : CoeffFamily d) (ν σ T : ℝ),
      0 ≤ ν → 0 < σ → 0 ≤ T →
      let S := originCube d j
      let A : CoeffField d := fun y => (a.coeffOn S).toCoeffField (y - z)
      let Q := openCube z ((3 : ℝ) ^ j)
      let U := openCube x ((3 : ℝ) ^ (j - 2))
      Book.Ch02.LambdaSq S (1 / 32) (.finite 1) a / σ ≤ T →
      σ / Book.Ch02.lambdaSq S (1 / 32) (.finite 1) a ≤ T →
      openCube x ((3 : ℝ) ^ (j - 1)) ⊆ Q →
      (∀ᵐ y ∂volume.restrict U, symmPart (A y) = scalarMatrix ν) →
      ∀ (w : H1Function Q) (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
          (fun y => g (y + z)) →
        IsDivFormWeakSolutionOn A Q w g →
        Interfaces.Common.blockNormalizedEnergy ν σ U w.grad ≤
          C * T ^ (9 / 5 : ℝ) *
            (((3 : ℝ) ^ j)⁻¹ * normalizedL2On Q (fun y => w y - volumeAverage Q w.toFun) +
              σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ)) *
                (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
                  (fun y => g (y + z))).toReal) := by
  obtain ⟨C, hC, HC⟩ := fractionalCaccioppoli_threeSixteenths_good_translate (d := d)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro j z x a ν σ T hν hσ hT S A Q U hupper hlower hsub hsym w g hg hw
  have hg₂ : MemLp (fun y => HilbertVec.ofVec (g (y + z))) 2 (normalizedCubeMeasure S) :=
    hg.1
  have hest := HC w hσ (Or.inl rfl) hupper hlower hsub hg₂ hg.2 hw
  change volumeAverage U (coefficientEnergyDensity A w.grad) / σ ≤ _ at hest
  rw [SpontaneousStochasticity.Energy.energy_of_elliptic_subcube U hν hσ hsym] at hest
  let X := normalizedL2On Q (fun y => w y - volumeAverage Q w.toFun)
  let Y := σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ)) *
    (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
      (fun y => g (y + z))).toReal
  let b := ((3 : ℝ) ^ j)⁻¹
  have hX : 0 ≤ X := normalizedL2On_nonneg _ _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hmean : integralAverage Q w.toFun = volumeAverage Q w.toFun := rfl
  have hXsq : normalizedL2SqOnSet Q (fun y => w y - integralAverage Q w.toFun) = X ^ 2 := by
    rw [hmean, show X ^ 2 = _ from normalizedL2On_sq _ _]
    rfl
  have hWt : cubeBesovScaleWeight (-(3 / 8)) S = (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ)) := by
    rw [cubeBesovScaleWeight, cubeScaleFactor_originCube, ← Real.rpow_intCast_mul (by norm_num)]
    congr 1
    ring
  have hYeq : cubeBesovScaleWeight (-(3 / 8)) S *
      (cubeEuclideanWspESeminorm S ⟨3 / 8, by norm_num⟩ FiniteLpExponent.two
        (fun y => g (y + z))).toReal / σ = Y := by
    rw [hWt, div_eq_mul_inv]
    dsimp only [Y]
    ring
  have hscale : Real.rpow 3 (-2 * (j : ℝ)) = b ^ 2 := by
    dsimp only [b]
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  rw [hXsq, hYeq, hscale] at hest
  exact localBlock_caccioppoli_sqrt hC hT hX hY hb hest

end SpontaneousStochasticity.LocalBlock
