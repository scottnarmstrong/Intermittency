module

public import SpontaneousStochasticity.Omit.HalfLoad
public import SpontaneousStochasticity.Interfaces.Energy
public import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Forced remainder bounds with the Chapter 2 cutoff ellipticity -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory
open Pairing Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-half zero-trace estimate in the coefficient-family
normalization of the fixed-cutoff moment theorem. The dimension factor
comes from passing to the pointwise coefficient representative. -/
theorem exists_omission_forced_family_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : ℤ) (a : CoeffFamily d) (F : Vec d → Vec d) (ν σ β B : ℝ),
        0 < ν → 0 < σ → 0 < β → β ≤ 1 / 4 → 0 ≤ B →
        let Q := originCube d j
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
        let A := (a.coeffOn Q).toCoeffField
        ∀ w : H10Function U,
          (∀ᵐ x ∂volume.restrict U, symmPart (A x) = ν • (1 : Mat d)) →
          IsZeroTraceDirichletRhsWeakSolution A U w (-F) →
          ContinuousOn F (closure U) →
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
          let L := σ * (Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
          blockNormalizedEnergy ν σ U w.toH1Function.grad ≤ C * Real.sqrt L * B ∧
            (3 : ℝ) ^ (-j) * normalizedL2On U w.toH1Function.toFun ≤ C * L * B := by
  obtain ⟨C, hC, HC⟩ := FractionalForcing.exists_half_zero_trace_openCube d
  obtain ⟨D, hD, HD⟩ := exists_omission_half_load_bound d
  let c := (d : ℝ)
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let K := C * D * c
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro j a F ν σ β B hν hσ hβ hβ₁ hB Q U A w hA hw hF hload L
  have hU : U = openCubeSet Q := by
    change openCube (0 : Vec d) ((3 : ℝ) ^ j) = openCubeSet (originCube d j)
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  let a' := publicCoeffField Q a
  have haEq : a' =ᵐ[volume.restrict U] A := hU ▸ publicCoeffField_ae_eq_openCubeSet Q a
  have ha : IsEllipticFieldOn (a.coeffOn Q).lam (a.coeffOn Q).Lam U a' :=
    hU ▸ publicCoeffField_isEllipticFieldOn_openCubeSet Q a
  have hw' : IsZeroTraceDirichletRhsWeakSolution a' U w (-F) := by
    intro v
    have H := hw v
    refine (integral_congr_ae (haEq.mono fun x hx => ?_)).trans H
    rw [hx]
  let J := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
  let r := (3 : ℝ) ^ ((1 - β) * (j : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < σ⁻¹ * r := by positivity
  have hJ : J < ⊤ := by
    by_contra hn
    have ht : J = ⊤ := top_unique (le_of_not_gt hn)
    change ENNReal.ofReal (σ⁻¹ * r) * J ≤ _ at hload
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne'] at hload
    exact ENNReal.ofReal_ne_top (top_unique hload)
  have hJB : σ⁻¹ * r * J.toReal ≤ B := by
    have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top hload
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hB] at HH
  obtain ⟨hm, he, hf⟩ := HD 0 j F β hβ hβ₁ hF hJ
  let M := (3 : ℝ) ^ ((j : ℝ) / 2) *
    ((∫⁻ p : Vec d × Vec d,
      ENNReal.ofReal (euclideanNorm (F p.1 - F p.2) ^ 2 /
        euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure Q) ^ ((2 : ℝ)⁻¹)).toReal
  simp only [add_zero] at hf
  let L' := (Homogenization.lambdaSq Q (1 / 4) (.finite 2) a')⁻¹
  have hL : 0 ≤ L := mul_nonneg hσ.le
    (inv_nonneg.mpr (Ch02.lambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)))
  have hLL : σ * L' ≤ c * L := by
    have H := lambdaSq_publicCoeffField_finite_two_inv_le_dim_mul_public_rpow_neg_one Q a
      (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [Real.rpow_eq_pow, Real.rpow_neg_one] at H
    calc
      _ ≤ σ * (c * (Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) :=
        mul_le_mul_of_nonneg_left H hσ.le
      _ = _ := by dsimp [L]; ring
  have hM : σ⁻¹ * M ≤ D * B := by
    calc
      _ ≤ σ⁻¹ * (D * r * J.toReal) := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hσ.le)
      _ = D * (σ⁻¹ * r * J.toReal) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJB hD.le
  obtain ⟨hwD, hwO⟩ := HC 0 j a' F w _ _ ha hw' hm he
  simp only [add_zero] at hwD hwO
  have hEsymm : volumeAverage U (coefficientEnergyDensity a' w.toH1Function.grad) =
      ν * volumeAverage U (fun x => ‖HilbertVec.ofVec (w.toH1Function.grad x)‖ ^ 2) := by
    have e : (∫ x in U, coefficientEnergyDensity a' w.toH1Function.grad x) =
        ∫ x in U, ν * ‖HilbertVec.ofVec (w.toH1Function.grad x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [haEq, hA] with x hx hx'
      rw [coefficientEnergyDensity, hx, hx', smul_matVecMul, matVecMul_one, vecDot_smul_right,
        HilbertVec.norm_sq_eq_vecDot]
    unfold volumeAverage
    rw [e, integral_const_mul]
    ring
  change Real.sqrt (volumeAverage U (coefficientEnergyDensity a' w.toH1Function.grad)) ≤
    C * Real.sqrt L' * M at hwD
  rw [hEsymm, Real.sqrt_mul hν.le] at hwD
  have hLS : Real.sqrt (σ * L') ≤ c * Real.sqrt L := by
    refine (Real.sqrt_le_sqrt hLL).trans ?_
    rw [Real.sqrt_mul (zero_le_one.trans hc)]
    have hh : Real.sqrt c ≤ c := by
      nth_rw 2 [← Real.sqrt_sq (zero_le_one.trans hc)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hc, sq_nonneg (c - 1)])
    exact mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
  have hMo : 0 ≤ M := by dsimp [M]; positivity
  have hD' : blockNormalizedEnergy ν σ U w.toH1Function.grad ≤
      C * Real.sqrt (σ * L') * (σ⁻¹ * M) := by
    unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On
    rw [Real.sqrt_div hν.le, Real.sqrt_mul hσ.le]
    have hs' : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    have hInv : Real.sqrt σ * σ⁻¹ = (Real.sqrt σ)⁻¹ := by
      field_simp [hσ.ne', hs']
      exact Real.sq_sqrt hσ.le
    calc
      _ = (Real.sqrt ν * Real.sqrt (volumeAverage U (fun x =>
          ‖HilbertVec.ofVec (w.toH1Function.grad x)‖ ^ 2))) / Real.sqrt σ := by ring
      _ ≤ (C * Real.sqrt L' * M) / Real.sqrt σ :=
        div_le_div_of_nonneg_right hwD (Real.sqrt_nonneg _)
      _ = C * (Real.sqrt σ * σ⁻¹) * Real.sqrt L' * M := by rw [hInv]; ring
      _ = _ := by ring
  have hMn : 0 ≤ σ⁻¹ * M := mul_nonneg (inv_nonneg.mpr hσ.le) hMo
  constructor
  · refine hD'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hLS hC.le) hM hMn
      (by positivity)).trans_eq ?_)
    dsimp [K]
    ring
  · change _ ≤ C * L' * M at hwO
    refine hwO.trans ?_
    calc
      _ = C * (σ * L') * (σ⁻¹ * M) := by field_simp
      _ ≤ C * (c * L) * (D * B) := mul_le_mul
        (mul_le_mul_of_nonneg_left hLL hC.le) hM hMn (by positivity)
      _ = _ := by dsimp [K]; ring

end SpontaneousStochasticity.Omit
