module

public import SpontaneousStochasticity.Reinsert.Close.FirstCaccioppoli
public import SpontaneousStochasticity.Reinsert.Close.LoadBesov
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Radial.WeakTranslation
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransportNorms

/-! # The physical first-correction energy on the centered inner cube -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book Homogenization.Book.Ch02 Homogenization.Book.Ch03
open MeasureTheory FractionalNecas Radial ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem reinsertion_scalar_energy_readout {d : ℕ} (m : ℤ)
    (z : Vec d) (ν σ : ℝ) (hν : 0 ≤ ν) (hσ : 0 < σ)
    (a : CoeffFamily d)
    (w : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) :
    let Q := originCube d (m + 2)
    let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z (m + 2))).untranslate z
    (∀ x, symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν) →
    Real.sqrt (localizedCoeffEnergyValue (openCubeSet (originCube d m)) (a.coeffOn Q) w₀ / σ) =
      Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ m)) w.grad := by
  intro Q w₀ hA
  have he (x : Vec d) : vecDot (w₀.grad x)
        (matVecMul (symmPart ((a.coeffOn Q).toCoeffField x)) (w₀.grad x)) =
      ν * ‖HilbertVec.ofVec (w.grad (x + z))‖ ^ 2 := by
    rw [hA, matVecMul_scalarMatrix, vecDot_smul_right]
    congr 1
    rw [← euclideanNorm_eq_norm_ofVec]
    have hw₀ : w₀.grad x = w.grad (x + z) := by
      simp only [w₀, H1Function.untranslate_grad, H1Function.grad_castDomain]
    rw [hw₀]
    change vecNormSq (w.grad (x + z)) = _
    rw [euclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  change Real.sqrt (normalizedSetAverage (openCubeSet (originCube d m))
    (fun x => vecDot (w₀.grad x)
      (matVecMul (symmPart ((a.coeffOn Q).toCoeffField x)) (w₀.grad x))) / σ) = _
  rw [funext he]
  have htr := normalizedSetAverage_translateSet z (openCubeSet (originCube d m))
    (fun x => ν * ‖HilbertVec.ofVec (w.grad x)‖ ^ 2)
  rw [← openCube_eq_translateSet_originCube z m] at htr
  rw [← htr]
  change Real.sqrt (volumeAverage _ (fun x => ν * ‖HilbertVec.ofVec (w.grad x)‖ ^ 2) / σ) = _
  unfold Interfaces.Energy.blockNormalizedEnergy normalizedL2On volumeAverage
  rw [integral_const_mul, show ∀ v j : ℝ, v * (ν * j) / σ = (ν / σ) * (v * j) by
    intro v j; ring, Real.sqrt_mul (div_nonneg hν hσ.le)]

private theorem reinsertion_physical_oscillation_eq {d : ℕ} (z : Vec d) (j : ℤ)
    (w : H1Function (openCube z ((3 : ℝ) ^ j))) :
    let Q := openCubeSet (originCube d j)
    let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z j)).untranslate z
    Classical.normalizedCubeOscillation Q w₀.toFun =
      Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ j)) w.toFun := by
  intro Q w₀
  have hw (x : Vec d) : w₀.toFun x = w.toFun (x + z) := by
    simp only [w₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain]
  have hav (f : Vec d → ℝ) :
      volumeAverage (openCube z ((3 : ℝ) ^ j)) f = volumeAverage Q (fun x => f (x + z)) := by
    rw [show openCube z ((3 : ℝ) ^ j) = translateSet z Q from openCube_eq_translateSet_originCube z j]
    exact Ch01.volumeAverage_translateSet_eq_comp_addRight z Q f
  have hmean : volumeAverage Q w₀.toFun = volumeAverage (openCube z ((3 : ℝ) ^ j)) w.toFun := by
    rw [hav]
    exact congrArg (volumeAverage Q) (funext hw)
  unfold Classical.normalizedCubeOscillation normalizedL2On
  rw [hmean]
  rw [hav (fun x => (w.toFun x - volumeAverage (openCube z ((3 : ℝ) ^ j)) w.toFun) ^ 2)]
  simp only [hw]

/-- At every center the first-correction energy is controlled by its
parent oscillation and scaled physical load, times the square of the
normalized cutoff ellipticity factor. -/
theorem exists_reinsertion_physical_caccioppoli (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d),
    let j := m + 2
    let Q := originCube d j
    let U := openCube z ((3 : ℝ) ^ j)
    let η := necasCubeMeasure z ((3 : ℝ) ^ j)
    ∀ (a : CoeffFamily d) (A : CoeffField d) (ν σ : ℝ), 0 ≤ ν → 0 < σ →
    (∀ x, (a.coeffOn Q).toCoeffField x = A (x + z)) →
    (∀ x, symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν) →
    ∀ M : ℝ, 1 ≤ M → LambdaS Q (3 / 16) a ≤ M * σ →
      (lambdaS Q (3 / 16) a)⁻¹ ≤ M * σ⁻¹ →
    ∀ (w : H1Function U) (g : Vec d → Vec d),
    IsDivFormWeakSolutionOn A U w g →
    MemLp (fun x => HilbertVec.ofVec (g x)) 2 η →
    let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    let μ := η.prod (volume.restrict U)
    MemLp (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 μ →
    let O := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U w.toFun
    let L := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 μ
    ENNReal.ofReal (Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ m)) w.grad) ≤
      ENNReal.ofReal C * ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal O + L) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_reinsertion_first_caccioppoli d
  let c := besovGagliardoConstant d * (d : ℝ) ^ (3 / 8 + (d : ℝ) / 2)
  have hc : 0 ≤ c := mul_nonneg (besovGagliardoConstant_nonneg d) (Real.rpow_nonneg (by positivity) _)
  let C := C₀ * max 1 c
  have hmC : 0 ≤ max 1 c := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, mul_nonneg hC₀ hmC, ?_⟩
  intro m z j Q U η a A ν σ hν hσ ha hsymm M hM hUpper hLower w g hw hg s μ hgs O L
  let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z j)).untranslate z
  let gs (x : Vec d) := -g (x + z)
  have hw₀ := radial_untranslate_weak z j A w g hw
  change IsDivFormWeakSolutionOn (fun x => A (x + z)) (openCubeSet Q) w₀ (fun x => g (x + z)) at hw₀
  have hEq := isForcedEquation_neg_of_isDivFormWeakSolutionOn
    (a := a) (Q := Q) (by rwa [← funext ha] at hw₀)
  obtain ⟨hB, hBn⟩ := reinsertion_caccioppoli_load_besov z j g hg hgs
  have hh := H m a σ hσ M hM hUpper hLower gs w₀ hEq hB
  have he := reinsertion_scalar_energy_readout m z ν σ hν hσ a w hsymm
  have ho := reinsertion_physical_oscillation_eq z j w
  dsimp only at hh he ho
  rw [he, ho] at hh
  have hO0 : 0 ≤ O := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hB0 : 0 ≤ scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) gs :=
    cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove Q _ gs hB.partialSeminorms_bddAbove
  have hLn : ENNReal.ofReal (σ⁻¹ * scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) gs) ≤
      ENNReal.ofReal c * L := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), ENNReal.ofReal_inv_of_pos hσ]
    have hb' : ENNReal.ofReal (scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) gs) ≤
        ENNReal.ofReal c * ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
          eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2 μ := hBn
    exact (mul_le_mul_right hb' _).trans_eq (by dsimp only [L]; ac_rfl)
  let X := ENNReal.ofReal O
  let Y := ENNReal.ofReal c
  let Z := ENNReal.ofReal (max 1 c)
  have hxz : 1 ≤ Z := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hyz : Y ≤ Z := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hC₀ (sq_nonneg _)), ENNReal.ofReal_mul hC₀,
    ENNReal.ofReal_add hO0 (mul_nonneg (inv_nonneg.mpr hσ.le) hB0)]
  dsimp only [C]
  rw [ENNReal.ofReal_mul hC₀]
  calc
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (M ^ 2) * (X + Y * L) :=
      mul_le_mul_right (add_le_add_right hLn _) _
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (M ^ 2) * (Z * X + Z * L) := by
      exact mul_le_mul_right (add_le_add (by simpa only [one_mul] using mul_le_mul_left hxz X)
        (mul_le_mul_left hyz L)) _
    _ = _ := by
      rw [← mul_add]
      change _ = ENNReal.ofReal C₀ * Z * ENNReal.ofReal (M ^ 2) * (X + L)
      ac_rfl

end SpontaneousStochasticity.Reinsert
