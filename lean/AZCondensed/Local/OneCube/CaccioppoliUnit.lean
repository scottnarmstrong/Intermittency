module

public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Frozen.Defs.homogenizationError
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Local.OneCube.CoarseEllipticity
import AZCondensed.Local.OneCube.ForcingBesov
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum
import Algsuperdiff.Section4.Provider.Regularity.StepSevenCaccFinalInterior
import Homogenization.Ambient.BlockMatrix

/-! # Interior forced Caccioppoli on the unit cube

The ABK interior estimate at `s=t=1/8` is combined with the coarse
ellipticity bound and the fractional seminorm of the forcing.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported AZCondensed.Prelim
open scoped ENNReal Pointwise

namespace AZCondensed.Local.OneCube

private theorem unit_caccioppoli_scalar {L l σ P : ℝ} (hL : 0 ≤ L) (hl : 0 < l)
    (hσ : 0 < σ) (hP : 1 ≤ P) (hup : σ⁻¹ * L ≤ P) (hlo : σ * l⁻¹ ≤ P)
    (A B : ℝ) :
    (L / l) ^ (7 / 6 : ℝ) * (l * A ^ 2 + l⁻¹ * B ^ 2) / σ ≤
      P ^ (10 / 3 : ℝ) * (A ^ 2 + (σ⁻¹ * B) ^ 2) := by
  let p := σ⁻¹ * L
  let q := σ * l⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hpq : L / l = p * q := by
    dsimp [p, q]
    field_simp
  have hqp : l / σ = q⁻¹ := by
    dsimp only [q]
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have hq1 : l⁻¹ / σ = q * σ⁻¹ ^ 2 := by
    dsimp only [q]
    field_simp
  have hpa (b : ℝ) (hb : 0 ≤ b) (hb' : 7 / 6 + b ≤ (10 / 3 : ℝ)) :
      p ^ (7 / 6 : ℝ) * q ^ b ≤ P ^ (10 / 3 : ℝ) := by
    refine (mul_le_mul (Real.rpow_le_rpow hp hup (by norm_num))
      (Real.rpow_le_rpow hq.le hlo hb) (Real.rpow_nonneg hq.le _) (by positivity)).trans ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hP)]
    exact Real.rpow_le_rpow_of_exponent_le hP hb'
  have he (t : ℝ) : q ^ (7 / 6 : ℝ) * q ^ t = q ^ (7 / 6 + t) :=
    (Real.rpow_add hq _ _).symm
  have hprod :
      (L / l) ^ (7 / 6 : ℝ) * (l * A ^ 2 + l⁻¹ * B ^ 2) / σ =
        (p ^ (7 / 6 : ℝ) * q ^ (1 / 6 : ℝ)) * A ^ 2 +
          (p ^ (7 / 6 : ℝ) * q ^ (13 / 6 : ℝ)) * (σ⁻¹ * B) ^ 2 := by
    rw [hpq, Real.mul_rpow hp hq.le, mul_add, add_div]
    calc
      _ = p ^ (7 / 6 : ℝ) * (q ^ (7 / 6 : ℝ) * (l / σ)) * A ^ 2 +
          p ^ (7 / 6 : ℝ) * (q ^ (7 / 6 : ℝ) * (l⁻¹ / σ)) * B ^ 2 := by ring
      _ = _ := by
        have hleft : q ^ (7 / 6 : ℝ) * q⁻¹ = q ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_neg_one q, he]
          norm_num
        have hright : q ^ (7 / 6 : ℝ) * q = q ^ (13 / 6 : ℝ) := by
          calc
            _ = q ^ (7 / 6 : ℝ) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [he]; norm_num
        rw [hqp, hq1, hleft, ← mul_assoc (q ^ (7 / 6 : ℝ)), hright]
        ring
  rw [hprod, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hpa _ (by norm_num) (by norm_num)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hpa _ (by norm_num) (by norm_num)) (sq_nonneg _))

/-- Equation (3.34) (unit estimate). On the unit cube, the interior gradient is controlled by the
oscillation and the fractional forcing, with error exponent `10/3`. -/
theorem exists_unitCube_forced_caccioppoli (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffField d) (ν σ : ℝ), 0 < ν → 0 < σ →
      (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube 0 0))) →
      (∀ᵐ x ∂volume.restrict (cube 0 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (w : H1Function (cube (0 : Vec d) 0)) (g : Vec d → Vec d),
        MemVectorL2 (cube 0 0) g → fracSeminorm (1 / 4) (cube 0 0) g < ⊤ →
        volumeAverage (cube 0 0) w.toFun = 0 → volumeAverageVec (cube 0 0) g = 0 →
        IsDivFormWeakSolutionOn a (cube 0 0) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube 0 (-2)) w.grad ≤
          C * (1 + homogenizationError 0 0 (1 / 16) a σ) ^ (10 / 3 : ℝ) *
            (oscillationScaled 0 (cube 0 0) w.toFun +
              σ⁻¹ * (fracSeminorm (1 / 4) (cube 0 0) g).toReal) := by
  obtain ⟨C₀, hC₀, hABK⟩ := exists_interiorCaccioppoliEnergy_subConst d
  obtain ⟨C₁, hC₁, hEll⟩ := exists_unitCube_coarseEllipticity_le d
  obtain ⟨C₂, hC₂, hBesov⟩ := exists_forceBesov_le_fracSeminorm d
  let K := (C₀ / (3 / 4)) ^ (8 / 3 : ℝ) * (1 / 8 : ℝ) ^ (-1 / 3 : ℝ)
  let T := (1 / 8 : ℝ) ^ (-8 : ℝ) / (3 / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let P₀ := max 1 C₁
  have hP₀ : 0 < P₀ := zero_lt_one.trans_le (le_max_left _ _)
  let D := K * (1 + T * C₂ ^ 2) * P₀ ^ (10 / 3 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro a ν σ hν hσ hmem hs w g hg hgfrac hwmean _hgmean hw
  obtain ⟨F, hF, hell⟩ := hEll a ν σ hν hσ hmem hs
  let Q := originCube d 0
  have hQ : cube (0 : Vec d) 0 = openCubeSet Q := by rw [cube, zero_vadd]
  have hU : (Book.Ch02.cubeDomain Q : Set (Vec d)) = cube 0 0 := hQ.symm
  let u : H1Function (Book.Ch02.cubeDomain Q : Set (Vec d)) := hU.symm ▸ w
  have cast_fun {V W : Set (Vec d)} (e : V = W) (v : H1Function V) :
      (e ▸ v : H1Function W).toFun = v.toFun := by subst W; rfl
  have cast_grad {V W : Set (Vec d)} (e : V = W) (v : H1Function V) :
      (e ▸ v : H1Function W).grad = v.grad := by subst W; rfl
  have huf : u.toFun = w.toFun := cast_fun hU.symm w
  have hug : u.grad = w.grad := cast_grad hU.symm w
  have hforcing : IsForcedEquation Q F u (-g) := by
    intro test
    let ψ : H10Function (cube (0 : Vec d) 0) := hU ▸ test
    have cast_grad₀ {V W : Set (Vec d)} (e : V = W) (v : H10Function V) :
        (e ▸ v : H10Function W).grad = v.grad := by subst W; rfl
    have hψ : ψ.grad = test.grad := cast_grad₀ hU test
    change (∫ x in (Book.Ch02.cubeDomain Q : Set (Vec d)),
      vecDot (matVecMul ((F.coeffOn Q).toCoeffField x) (u.grad x)) (test.grad x)) =
      ∫ x in (Book.Ch02.cubeDomain Q : Set (Vec d)), vecDot (-g x) (test.grad x)
    rw [hug, ← hψ]
    rw [hU]
    simp_rw [vecDot_neg_left, integral_neg]
    refine Eq.trans ?_ (hw ψ)
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx]
  have hfneg : fracSeminorm (1 / 4) (cube 0 0) (-g) =
      fracSeminorm (1 / 4) (cube 0 0) g := by
    unfold fracSeminorm
    have hneg (x y : Vec d) : (-g) x - (-g) y = -(g x - g y) := by
      change -(g x) - -(g y) = -(g x - g y)
      abel
    have hsq (v : Vec d) : vecNormSq (-v) = vecNormSq v := by
      simp [vecNormSq, vecDot]
    simp_rw [hneg, hsq]
  obtain ⟨hbreg, hbscale⟩ := hBesov 0 (1 / 4) (by norm_num) (by norm_num) (-g)
    (hQ ▸ hg.neg) (by rw [← hQ, hfneg]; exact hgfrac.ne)
  rw [← hQ, hfneg] at hbscale
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hbscale
  have hpatch : openCubeAtScale (0 : Vec d) (Q.scale - 1) ⊆ openCubeSet Q := by
    rw [openCubeAtScale_zero_eq_openCubeSet_originCube, ← hQ]
    rw [show openCubeSet (originCube d (Q.scale - 1)) = cube 0 (-1) by rw [cube, zero_vadd]; rfl]
    exact (cube_subset_cube_iff (by norm_num : (-1 : ℤ) ≤ 0) 0 0).2 (by norm_num)
  have hreg : ForceBesovRegularity Q (2 * (1 / 8 : ℝ)) (-g) := by norm_num; exact hbreg
  have h := hABK u 0 hforcing (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num) hpatch hreg
  have hcore : caccioppoliCoreSet Q (0 : Vec d) = cube 0 (-2) := by
    rw [caccioppoliCoreSet, openCubeAtScale_zero_eq_openCubeSet_originCube, ← hQ]
    rw [show openCubeSet (originCube d (Q.scale - 2)) = cube 0 (-2) by rw [cube, zero_vadd]; rfl]
    exact Set.inter_eq_right.2 ((cube_subset_cube_iff (by norm_num : (-2 : ℤ) ≤ 0) 0 0).2 (by norm_num))
  let M := oscillationScaled 0 (cube 0 0) w.toFun
  let H := (fracSeminorm (1 / 4) (cube 0 0) g).toReal
  let G := vectorNormalizedL2On (cube 0 (-2)) w.grad
  let E := homogenizationError 0 0 (1 / 16) a σ
  let P := P₀ * (1 + E) ^ 2
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_pow₀ (by linarith only [hE]))
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := oscillationScaled_nonneg _ _ _
  have hG : 0 ≤ G := normalizedL2On_nonneg _ _
  have hcap : _ ≤ P := hell.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hpow : localizedCoeffEnergyValue (caccioppoliCoreSet Q 0) (F.coeffOn Q) u =
      ν * G ^ 2 := by
    rw [hcore, localizedCoeffEnergyValue, hug]
    dsimp only [G, vectorNormalizedL2On, normalizedL2On]
    simp only [euclideanNorm_sq]
    have hpos : 0 ≤ volumeAverage (cube (0 : Vec d) (-2)) (fun x ↦ vecNormSq (w.grad x)) :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _)
    change volumeAverage (cube (0 : Vec d) (-2)) _ =
      ν * Real.sqrt (volumeAverage (cube (0 : Vec d) (-2)) (fun x ↦ vecNormSq (w.grad x))) ^ 2
    rw [Real.sq_sqrt hpos]
    have hcongr : (fun x ↦ vecDot (w.grad x)
          (matVecMul (symmPart ((F.coeffOn Q).toCoeffField x)) (w.grad x))) =ᵐ[
            volume.restrict (cube (0 : Vec d) (-2))] (fun x ↦ ν * vecNormSq (w.grad x)) := by
      have hsub := (cube_subset_cube_iff (d := d) (by norm_num : (-2 : ℤ) ≤ 0) 0 0).2 (by norm_num)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF,
        ae_restrict_of_ae_restrict_of_subset hsub hs] with x hx hxs
      rw [hx, hxs, smul_matVecMul, show matVecMul 1 (w.grad x) = w.grad x from Matrix.one_mulVec _,
        vecDot_smul_right]
      rfl
    unfold volumeAverage
    rw [integral_congr_ae hcongr, integral_const_mul, mul_left_comm]
  have hmarg : normalizedL2SqOnSet (openCubeSet Q) (fun x ↦ u.toFun x - 0) = M ^ 2 := by
    rw [← hQ, huf]
    have hMdef : M = normalizedL2On (cube (0 : Vec d) 0) w.toFun := by
      simp only [M, oscillationScaled, hwmean, sub_zero, neg_zero, zpow_zero, one_mul]
    rw [hMdef, normalizedL2On]
    simp only [sub_zero, normalizedL2SqOnSet]
    have hpos : 0 ≤ volumeAverage (cube (0 : Vec d) 0) (fun x ↦ w.toFun x ^ 2) :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg (w.toFun x))
    exact (Real.sq_sqrt hpos).symm
  let l := Book.Ch02.lambdaS Q (1 / 8) F
  let L := Book.Ch02.LambdaS Q (1 / 8) F
  have hunit : (Book.Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hl : 0 < l := Book.Ch02.lambdaSq_pos Q F (by norm_num) hunit
  have hL : 0 ≤ L := Book.Ch02.LambdaSq_nonneg Q F (by norm_num) hunit
  let S := scaleNormalizedPositiveBesovVectorSeminormTwo Q (1 / 4) (-g)
  have hS0 : 0 ≤ S := cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove _ _ _
    hbreg.partialSeminorms_bddAbove
  have hS : S ≤ C₂ * H := hbscale
  rw [hpow, hmarg, caccioppoliWithRHSPrefactor, Book.Ch02.ThetaRatio] at h
  norm_num only [show Q.scale = 0 from rfl, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one,
    Real.rpow_neg_one, Book.Ch02.ThetaRatio] at h
  have henergy : ν * G ^ 2 ≤ K * (L / l) ^ (7 / 6 : ℝ) * (l * M ^ 2 + T * l⁻¹ * S ^ 2) := by
    dsimp only [K, T, S, L, l]
    simpa only [Real.rpow_eq_pow, Real.rpow_neg_one, Real.rpow_zero, mul_one,
      neg_div] using h
  have hh : T * l⁻¹ * S ^ 2 ≤ l⁻¹ * (Real.sqrt T * C₂ * H) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) (by positivity : 0 ≤ T * l⁻¹)
    refine h.trans_eq ?_
    rw [mul_pow (Real.sqrt T * C₂) H, mul_pow (Real.sqrt T) C₂, Real.sq_sqrt hT.le]
    ring
  have hu : σ⁻¹ * L ≤ P := (le_max_left _ _).trans hcap
  have hl' : σ * l⁻¹ ≤ P := (le_max_right _ _).trans hcap
  have hscaled : (ν / σ) * G ^ 2 ≤ D * (1 + E) ^ (20 / 3 : ℝ) * (M + σ⁻¹ * H) ^ 2 := by
    have hstep := (div_le_div_of_nonneg_right henergy hσ.le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right hh _) (by positivity)) hσ.le)
    have hscalar := unit_caccioppoli_scalar hL hl hσ hP hu hl' M (Real.sqrt T * C₂ * H)
    have h2 := mul_le_mul_of_nonneg_left hscalar hK.le
    have h3 : (ν / σ) * G ^ 2 ≤ K * P ^ (10 / 3 : ℝ) *
        (M ^ 2 + (σ⁻¹ * (Real.sqrt T * C₂ * H)) ^ 2) := by
      calc
        _ ≤ K * (L / l) ^ (7 / 6 : ℝ) * (l * M ^ 2 + l⁻¹ * (Real.sqrt T * C₂ * H) ^ 2) / σ := by
          simpa only [div_eq_mul_inv, mul_right_comm ν (G ^ 2) σ⁻¹] using hstep
        _ ≤ _ := by simpa only [div_eq_mul_inv, mul_assoc] using h2
    have hsquare : M ^ 2 + (σ⁻¹ * (Real.sqrt T * C₂ * H)) ^ 2 ≤
        (1 + T * C₂ ^ 2) * (M + σ⁻¹ * H) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT.le]
      have hsum : M ^ 2 + (σ⁻¹ * H) ^ 2 ≤ (M + σ⁻¹ * H) ^ 2 := by
        nlinarith only [mul_nonneg hM (mul_nonneg (inv_nonneg.mpr hσ.le) hH)]
      have hsum' := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ T * C₂ ^ 2)
      nlinarith only [hsum, hsum', mul_nonneg (by positivity : 0 ≤ T * C₂ ^ 2) (sq_nonneg M)]
    refine (h3.trans (mul_le_mul_of_nonneg_left hsquare (by positivity))).trans_eq ?_
    dsimp only [D, P]
    rw [Real.mul_rpow hP₀.le (sq_nonneg _), ← Real.rpow_two (1 + E),
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + E), show (2 : ℝ) * (10 / 3) = 20 / 3 by ring]
    ring
  change Real.sqrt (ν / σ) * G ≤ Real.sqrt D * (1 + E) ^ (10 / 3 : ℝ) * (M + σ⁻¹ * H)
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (div_nonneg hν.le hσ.le), mul_pow, mul_pow,
    Real.sq_sqrt hD.le, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + E)]
  rw [show (10 / 3 : ℝ) * (2 : ℕ) = 20 / 3 by norm_num]
  simpa only [mul_assoc] using hscaled

end AZCondensed.Local.OneCube
