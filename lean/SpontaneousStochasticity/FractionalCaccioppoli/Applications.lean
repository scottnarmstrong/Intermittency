module

public import SpontaneousStochasticity.FractionalCaccioppoli.Translation
public import SpontaneousStochasticity.FractionalCaccioppoli.Load
public import Homogenization.PDE.EnergyIdentities
import SpontaneousStochasticity.FractionalCaccioppoli.Ellipticity

/-! # The translated three-sixteenths estimate and its good-cell inputs -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory

private theorem cacc_threeSixteenths_exponents :
    (2 * (3 / 16) : ℝ) = 3 / 8 ∧
      (2 * ((1 - 3 / 16) / (1 - 2 * (3 / 16))) + 1 : ℝ) = 18 / 5 := by norm_num

/-- The order-(3/8) Euclidean load estimate for the translated
contraction and rate patches, with the two ellipticity factors at (3/16). -/
theorem fractionalCaccioppoli_threeSixteenths_translate {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℤ} {z x : Vec d} {a : CoeffFamily d} {g : Vec d → Vec d}
        (u : H1Function (openCube z ((3 : ℝ) ^ m))) {S T : ℝ},
        0 < S →
        Ch02.LambdaS (originCube d m) (3 / 16) a / S ≤ T →
        S / Ch02.lambdaS (originCube d m) (3 / 16) a ≤ T →
        openCube x ((3 : ℝ) ^ (m - 1)) ⊆ openCube z ((3 : ℝ) ^ m) →
        MemLp (fun y => HilbertVec.ofVec (g (y + z))) 2
          (normalizedCubeMeasure (originCube d m)) →
        MemCubeEuclideanWsp (originCube d m) ⟨3 / 8, by norm_num⟩
          FiniteLpExponent.two (fun y => g (y + z)) →
        (∀ φ : H10Function (openCube z ((3 : ℝ) ^ m)),
          ∫ y in openCube z ((3 : ℝ) ^ m),
            vecDot (matVecMul ((a.coeffOn (originCube d m)).toCoeffField (y - z)) (u.grad y))
              (φ.toH1Function.grad y) ∂volume =
            -(∫ y in openCube z ((3 : ℝ) ^ m),
              vecDot (g y) (φ.toH1Function.grad y) ∂volume)) →
        volumeAverage (openCube x ((3 : ℝ) ^ (m - 2)))
            (coefficientEnergyDensity (fun y => (a.coeffOn (originCube d m)).toCoeffField (y - z))
              u.grad) / S ≤
          C * Real.rpow T (18 / 5) *
            (Real.rpow 3 (-2 * (m : ℝ)) *
                normalizedL2SqOnSet (openCube z ((3 : ℝ) ^ m))
                  (fun y => u.toFun y - integralAverage (openCube z ((3 : ℝ) ^ m)) u.toFun) +
              (cubeBesovScaleWeight (-(3 / 8)) (originCube d m) *
                (cubeEuclideanWspESeminorm (originCube d m) ⟨3 / 8, by norm_num⟩
                  FiniteLpExponent.two (fun y => g (y + z))).toReal / S) ^ 2) := by
  obtain ⟨C, hC, h⟩ := fractionalCaccioppoli_diagonal_translate (d := d) (3 / 16)
    (by norm_num) (by norm_num)
  obtain ⟨K, hK, hbridge⟩ := caccLoad_euclidean_to_legacy (d := d)
  let A := max 1 (K ^ 2)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro m z x a g u S T hS hu hl hp hLp hW hw
  let Q := originCube d m
  let r : FractionalOrder := ⟨3 / 8, by norm_num⟩
  let F : CubeEuclideanWspField Q r FiniteLpExponent.two :=
    ⟨⟨fun y => g (y + z), hLp⟩, hW⟩
  obtain ⟨hreg, hnorm⟩ := hbridge F
  have he := h u hS hu hl hp
    (by rw [cacc_threeSixteenths_exponents.1]; exact hreg) hw
  rw [cacc_threeSixteenths_exponents.2, cacc_threeSixteenths_exponents.1] at he
  let X := Real.rpow 3 (-2 * (m : ℝ)) *
    normalizedL2SqOnSet (openCube z ((3 : ℝ) ^ m))
      (fun y => u.toFun y - integralAverage (openCube z ((3 : ℝ) ^ m)) u.toFun)
  let Y := cubeBesovScaleWeight (-r.1) Q *
    (cubeEuclideanWspESeminorm Q r FiniteLpExponent.two F.toField).toReal / S
  let L := Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q r.1 F.toField / S
  have hX : 0 ≤ X := by
    unfold X normalizedL2SqOnSet normalizedSetAverage volumeAverage
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => sq_nonneg _))
  have hL : 0 ≤ L := div_nonneg
    (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo_nonneg _ _ _) hS.le
  have hY : L ≤ K * Y := by
    calc
      _ ≤ (K * cubeBesovScaleWeight (-r.1) Q *
          (cubeEuclideanWspESeminorm Q r FiniteLpExponent.two F.toField).toReal) / S :=
        div_le_div_of_nonneg_right hnorm hS.le
      _ = _ := by dsimp only [Y]; ring
  have hsq : L ^ 2 ≤ A * Y ^ 2 :=
    (pow_le_pow_left₀ hL hY 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  have hlambda : 0 < Ch02.lambdaS Q (3 / 16) a :=
    Ch02.lambdaSq_finite_pos Q a (by norm_num) (by norm_num)
  have hT : 0 < T := (div_pos hS hlambda).trans_le hl
  have hAX : X ≤ A * X := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (K ^ 2)) hX
  change _ ≤ C * A * Real.rpow T (18 / 5) * (X + Y ^ 2)
  calc
    _ ≤ C * Real.rpow T (18 / 5) * (X + L ^ 2) := he
    _ ≤ C * Real.rpow T (18 / 5) * (A * X + A * Y ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hAX hsq)
        (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
    _ = _ := by ring

/-- The good-cell specialization. The contraction uses (q=1) and
the rate good block uses (q=2), both at order (1/32). -/
theorem fractionalCaccioppoli_threeSixteenths_good_translate {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℤ} {z x : Vec d} {a : CoeffFamily d} {g : Vec d → Vec d}
        (u : H1Function (openCube z ((3 : ℝ) ^ m))) {S T q : ℝ},
        0 < S → (q = 1 ∨ q = 2) →
        Ch02.LambdaSq (originCube d m) (1 / 32) (.finite q) a / S ≤ T →
        S / Ch02.lambdaSq (originCube d m) (1 / 32) (.finite q) a ≤ T →
        openCube x ((3 : ℝ) ^ (m - 1)) ⊆ openCube z ((3 : ℝ) ^ m) →
        MemLp (fun y => HilbertVec.ofVec (g (y + z))) 2
          (normalizedCubeMeasure (originCube d m)) →
        MemCubeEuclideanWsp (originCube d m) ⟨3 / 8, by norm_num⟩
          FiniteLpExponent.two (fun y => g (y + z)) →
        (∀ φ : H10Function (openCube z ((3 : ℝ) ^ m)),
          ∫ y in openCube z ((3 : ℝ) ^ m),
            vecDot (matVecMul ((a.coeffOn (originCube d m)).toCoeffField (y - z)) (u.grad y))
              (φ.toH1Function.grad y) ∂volume =
            -(∫ y in openCube z ((3 : ℝ) ^ m),
              vecDot (g y) (φ.toH1Function.grad y) ∂volume)) →
        volumeAverage (openCube x ((3 : ℝ) ^ (m - 2)))
            (coefficientEnergyDensity (fun y => (a.coeffOn (originCube d m)).toCoeffField (y - z))
              u.grad) / S ≤
          C * Real.rpow T (18 / 5) *
            (Real.rpow 3 (-2 * (m : ℝ)) *
                normalizedL2SqOnSet (openCube z ((3 : ℝ) ^ m))
                  (fun y => u.toFun y - integralAverage (openCube z ((3 : ℝ) ^ m)) u.toFun) +
              (cubeBesovScaleWeight (-(3 / 8)) (originCube d m) *
                (cubeEuclideanWspESeminorm (originCube d m) ⟨3 / 8, by norm_num⟩
                  FiniteLpExponent.two (fun y => g (y + z))).toReal / S) ^ 2) := by
  obtain ⟨C, hC, h⟩ := fractionalCaccioppoli_threeSixteenths_translate (d := d)
  refine ⟨C, hC, ?_⟩
  intro m z x a g u S T q hS hq hU hL hp hLp hW hw
  let Q := originCube d m
  have he : Ch02.LambdaS Q (3 / 16) a ≤ Ch02.LambdaSq Q (1 / 32) (.finite q) a ∧
      (Ch02.lambdaS Q (3 / 16) a)⁻¹ ≤ (Ch02.lambdaSq Q (1 / 32) (.finite q) a)⁻¹ := by
    rcases hq with rfl | rfl
    · exact caccEllipticity_threeSixteenths_le_oneThirtySecond_one Q a
    · exact caccEllipticity_threeSixteenths_le_oneThirtySecond_two Q a
  refine h u hS ((div_le_div_of_nonneg_right he.1 hS.le).trans hU) ?_ hp hLp hW hw
  rw [div_eq_mul_inv] at hL ⊢
  exact (mul_le_mul_of_nonneg_left he.2 hS.le).trans hL

end SpontaneousStochasticity.FractionalCaccioppoli
