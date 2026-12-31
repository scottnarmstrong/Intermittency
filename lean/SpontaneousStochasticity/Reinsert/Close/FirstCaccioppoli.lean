module

public import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Algsuperdiff.Section4.Provider.Regularity.StepSevenCaccFinalInterior
public import SpontaneousStochasticity.Classical.CampanatoAverages

/-! # The interior forced Caccioppoli estimate at indices 3/16 -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book Homogenization.Book.Ch02 Homogenization.Book.Ch03
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Regularity

private theorem reinsertion_caccioppoli_power_cap {M Θ : ℝ} (hM : 1 ≤ M)
    (hΘ : 0 ≤ Θ) (hcap : Θ ≤ M ^ 2) :
    Θ ^ (13 / 10 : ℝ) * M ≤ M ^ 4 := by
  calc
    _ ≤ (M ^ 2) ^ (13 / 10 : ℝ) * M :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΘ hcap (by norm_num)) (by positivity)
    _ = M ^ (18 / 5 : ℝ) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add_one (zero_lt_one.trans_le hM).ne']
      norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast M 4]
      exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

private theorem reinsertion_caccioppoli_size {E σ M A O L Θ lam b c : ℝ}
    (hσ : 0 < σ) (hM : 1 ≤ M) (hA : 0 ≤ A) (hO : 0 ≤ O) (hL : 0 ≤ L)
    (hΘ : 0 ≤ Θ) (hcap : Θ ≤ M ^ 2) (hlam : 0 ≤ lam)
    (hu : lam ≤ M * σ) (hl : lam⁻¹ ≤ M * σ⁻¹) (_hb : 0 ≤ b) (hc : 1 ≤ c)
    (hbc : b ≤ c)
    (hE : E ≤ A * Θ ^ (13 / 10 : ℝ) * (lam * O ^ 2 + b * lam⁻¹ * (σ * L) ^ 2)) :
    Real.sqrt (E / σ) ≤ Real.sqrt (A * c) * M ^ 2 * (O + L) := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hsum : lam * O ^ 2 + b * lam⁻¹ * (σ * L) ^ 2 ≤ M * σ * (c * (O + L) ^ 2) := by
    calc
      _ ≤ (M * σ) * O ^ 2 + c * (M * σ⁻¹) * (σ * L) ^ 2 := by gcongr
      _ = M * σ * (O ^ 2 + c * L ^ 2) := by field_simp [hσ.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg O),
          mul_nonneg hc' (mul_nonneg hO hL)]
  have he : E / σ ≤ A * c * (M ^ 4 * (O + L) ^ 2) := by
    apply (div_le_iff₀ hσ).2
    refine hE.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
    calc
      _ = (A * c * (O + L) ^ 2 * σ) * (Θ ^ (13 / 10 : ℝ) * M) := by ring
      _ ≤ (A * c * (O + L) ^ 2 * σ) * M ^ 4 :=
        mul_le_mul_of_nonneg_left (reinsertion_caccioppoli_power_cap hM hΘ hcap) (by positivity)
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  have hpow : M ^ 4 = (M ^ 2) ^ 2 := by ring
  rw [hpow, Real.sqrt_mul (mul_nonneg hA hc'), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (add_nonneg hO hL), mul_assoc]

/-- At the origin, the forced energy on scale m uses the centered
oscillation and the scaled order-3/8 Besov load on scale m+2.
Two normalized ellipticity caps bounded by M incur at most M²
in the normalized energy estimate. -/
theorem exists_reinsertion_first_caccioppoli (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ),
    let Q := originCube d (m + 2)
    ∀ (a : CoeffFamily d) (σ : ℝ), 0 < σ →
    ∀ (M : ℝ), 1 ≤ M →
    LambdaS Q (3 / 16) a ≤ M * σ →
    (lambdaS Q (3 / 16) a)⁻¹ ≤ M * σ⁻¹ →
    ∀ (g : Vec d → Vec d) (u : H1Function (Ch02.cubeDomain Q : Set (Vec d))),
    IsForcedEquation Q a u g →
    ForceBesovRegularity Q (3 / 8) g →
    let O := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation (openCubeSet Q) u.toFun
    let L := σ⁻¹ * scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) g
    Real.sqrt (localizedCoeffEnergyValue (openCubeSet (originCube d m)) (a.coeffOn Q) u / σ) ≤
      C * M ^ 2 * (O + L) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_interiorCaccioppoliEnergy_subConst d
  let δ : ℝ := 3 / 16
  let A := (C₀ / (1 - δ - δ)) ^ (2 + 4 * δ / (1 - δ - δ)) * δ ^ (-(2 * δ / (1 - δ - δ)))
  let b := δ ^ (-8 : ℝ) / (1 - 2 * δ)
  let c := max 1 b
  let C := Real.sqrt (A * c)
  have hδ : 0 < δ := by norm_num [δ]
  have hA : 0 ≤ A := by dsimp only [A, δ]; positivity
  have hb : 0 ≤ b := by dsimp only [b, δ]; positivity
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro m Q a σ hσ M hM hUp hLow g u hu hg O L
  have hpar : 2 * δ = (3 / 8 : ℝ) := by norm_num [δ]
  have hforce : ForceBesovRegularity Q (2 * δ) g := hpar.symm ▸ hg
  have hpatch : openCubeAtScale (0 : Vec d) (Q.scale - 1) ⊆ openCubeSet Q :=
    openCubeAtScale_zero_pred_subset (m + 2)
  have hcore : caccioppoliCoreSet Q (0 : Vec d) = openCubeSet (originCube d m) := by
    rw [show Q = originCube d (m + 2) from rfl, caccioppoliCoreSet_originCube_zero]
    congr 2
    omega
  have hest := H (Q := Q) (a := a) (s := δ) (t := δ) (x := 0)
    u (volumeAverage (openCubeSet Q) u.toFun) hu hδ (by norm_num [δ]) hδ
    (by norm_num [δ]) (by norm_num [δ]) hpatch hforce
  rw [hcore, hpar] at hest
  let Θ := ThetaRatio Q δ δ a
  let lam := lambdaS Q δ a
  let L₀ := scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) g
  let U := openCubeSet Q
  have hL₀ : 0 ≤ L₀ :=
    cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove Q _ g hg.partialSeminorms_bddAbove
  have hL : 0 ≤ L := mul_nonneg (inv_nonneg.mpr hσ.le) hL₀
  have hlam : 0 ≤ lam := lambdaSq_finite_nonneg Q a hδ (by norm_num)
  have hΘ : 0 ≤ Θ := zero_le_one.trans (one_le_ThetaRatio_of_pos Q a hδ hδ)
  have hcap : Θ ≤ M ^ 2 := by
    refine (thetaRatio_le_of_caps Q a hδ hδ hUp hLow).trans_eq ?_
    field_simp [hσ.ne']
  have hlamU : lam ≤ M * σ := (lambdaS_le_LambdaS Q a hδ hδ).trans hUp
  have hO : 0 ≤ O := by
    dsimp only [O, Classical.normalizedCubeOscillation]
    exact mul_nonneg (by positivity) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
  have hLscale : σ * L = L₀ := by
    change σ * (σ⁻¹ * L₀) = _
    rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have hosc : normalizedL2SqOnSet U (fun x => u.toFun x - volumeAverage U u.toFun) =
      (Classical.normalizedCubeOscillation U u.toFun) ^ 2 := by
    change _ = (Real.sqrt (normalizedL2SqOnSet U (fun x => u.toFun x - volumeAverage U u.toFun))) ^ 2
    exact (Real.sq_sqrt (normalizedL2SqOnSet_nonneg _ _ (measurableSet_openCubeSet Q))).symm
  have hsc : (3 : ℝ) ^ (-2 * (Q.scale : ℝ)) ≤ ((3 : ℝ) ^ (-m)) ^ 2 := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (-2 : ℝ) * ((m + (2 : ℤ) : ℤ) : ℝ) ≤ ((-m : ℤ) : ℝ) * (2 : ℕ)
    push_cast
    linarith
  have hfactor : caccioppoliWithRHSPrefactor C₀ Q a δ δ = A * Θ ^ (13 / 10 : ℝ) := by
    unfold caccioppoliWithRHSPrefactor
    rw [show (1 - δ) / (1 - δ - δ) = (13 / 10 : ℝ) by norm_num [δ]]
    rfl
  rw [hfactor, hosc, show (lambdaS Q δ a).rpow (-1) = lam⁻¹ from Real.rpow_neg_one _] at hest
  have hb_eq : δ.rpow (-8) / (1 - 3 / 8) = b := by rw [← hpar]; rfl
  rw [hb_eq, show scaleNormalizedPositiveBesovVectorSeminormTwo Q (3 / 8) g = L₀ from rfl, ← hLscale] at hest
  refine reinsertion_caccioppoli_size hσ hM hA hO hL hΘ hcap hlam hlamU hLow hb
    (le_max_left _ _) (le_max_right _ _) (hest.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq : (3 : ℝ) ^ (-2 * (Q.scale : ℝ)) * (Classical.normalizedCubeOscillation U u.toFun) ^ 2 ≤ O ^ 2 := by
    rw [show O = _ from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right hsc (sq_nonneg _)
  exact add_le_add_left ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hsq hlam)) _

end SpontaneousStochasticity.Reinsert
