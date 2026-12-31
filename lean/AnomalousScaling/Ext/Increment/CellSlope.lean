module

public import AnomalousScaling.Ext.Increment.Comparison
import AnomalousScaling.Block.Defect12.Harmonic
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import Homogenization.Sobolev.Foundations.MeanZero
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Homogenization.Sobolev.PotentialSolenoidalL2
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# Comparing cell gradients with affine fits

AZ, Section 14, line 175. The indicator test reads the averaged gradient error between the solution
and its harmonic replacement.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_const_h10_eq_zero)
open scoped ENNReal

namespace AnomalousScaling

open FirstOrder TwoLevel Block

variable {d : ℕ}

private theorem inc_cell_test_average {y : Vec d} {n : ℤ}
    (w : H10Function (cube y (n + 1))) (k : Fin d) :
    volumeAverage (cube y (n + 1)) (fun x ↦ vecDot (w.toH1Function.grad x)
        (((cube y n).indicator (fun _ ↦ (3 : ℝ) ^ d) x - 1) • basisVec k)) =
      volumeAverage (cube y n) (fun x ↦ w.toH1Function.grad x k) := by
  let f := fun x ↦ w.toH1Function.grad x k
  let U := cube y (n + 1)
  let V := cube y n
  have hU := isBox_cube y (n + 1)
  have hV := isBox_cube y n
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hf : IntegrableOn f U := (w.toH1Function.gradMemL2 k).integrable one_le_two
  have hzero : ∫ x in U, f x = 0 := by
    simpa only [f, vecDot_basisVec_left] using integral_vecDot_const_h10_eq_zero (basisVec k) w
  have hdot (x : Vec d) : vecDot (w.toH1Function.grad x)
        ((V.indicator (fun _ ↦ (3 : ℝ) ^ d) x - 1) • basisVec k) =
        V.indicator (fun t ↦ (3 : ℝ) ^ d * f t) x - f x := by
    rw [vecDot_smul_right, vecDot_basisVec_right]
    by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx, f]; ring
    · simp only [Set.indicator_of_notMem hx, f]; ring
  have hsub : V ⊆ U := compare_cube_mono y (by omega)
  have hvol : (volume U).toReal = 3 ^ d * (volume V).toReal := by
    dsimp only [U, V]
    rw [chain_volume_cube, chain_volume_cube, zpow_add_one₀ three_ne_zero, mul_pow, mul_comm]
  change volumeAverage U (fun x ↦ vecDot (w.toH1Function.grad x)
    ((V.indicator (fun _ ↦ (3 : ℝ) ^ d) x - 1) • basisVec k)) = volumeAverage V f
  simp only [hdot, volumeAverage]
  rw [integral_sub ((hf.const_mul _).indicator hV.measurableSet) hf, hzero, sub_zero,
    setIntegral_indicator hV.measurableSet, Set.inter_eq_right.2 hsub, integral_const_mul,
    hvol, mul_inv, mul_right_comm, ← mul_assoc, inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ d ≠ 0),
    one_mul, mul_comm]

/-- Comparison with an affine approximant on the parent of the central
cell. Its slope error is controlled by its scaled distance and the
harmonic comparison error. -/
theorem inc_cell_slope_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      let U := cube y (n + 1)
      IsUniformlyElliptic U a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ u : H1Function U, IsDivFormWeakSolutionOn a U u 0 →
      ∀ (c : ℝ) (g : Vec d),
        vecNorm (volumeAverageVec (cube y n) u.grad - g) ≤
          C * ((3 : ℝ) ^ (-(n + 1)) * affineDistOn U u.toFun c g +
            homogErrorS (1 / 16) 1 y (n + 1) a σ * foEnergy σ ν U u.grad) := by
  obtain ⟨Cm, hCm, hcmp⟩ := inc_compare_harmonic d hd
  obtain ⟨Ct, hCt, htest⟩ := blk_exists_indicator_test d
  obtain ⟨Ch, hCh, hharm⟩ := blk_exists_harmonic_cell_slope d
  let C := Ch + Cm * (Ch + (d : ℝ) * Ct)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro y n a U ha ν hν hs σ hσ u hu c g
  let V := cube y n
  have hU := isBox_cube y (n + 1)
  have hV := isBox_cube y n
  have hsub : V ⊆ U := compare_cube_mono y (by omega)
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hV.isBounded.measure_lt_top.ne
  obtain ⟨v, hv, ⟨w, hw⟩, -⟩ := harmonic_replacement u
  let T := homogErrorS (1 / 16) 1 y (n + 1) a σ * foEnergy σ ν U u.grad
  have hT : 0 ≤ T := mul_nonneg (homogErrorS_nonneg (by norm_num) ..) (foEnergy_nonneg ..)
  obtain ⟨hL2, hp⟩ := hcmp y (n + 1) a ha ν hν hs σ hσ u v hu hv ⟨w, hw⟩
  have hgrad := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isDomain.isOpen hw
  have hcell (k : Fin d) : |volumeAverage V (fun x ↦ w.toH1Function.grad x k)| ≤ Ct * (Cm * T) := by
    have hk : vecNorm (basisVec k : Vec d) ≤ 1 := by
      refine (sq_le_sq₀ (vecNorm_nonneg _) zero_le_one).1 (le_of_eq ?_)
      rw [vecNorm_sq_eq_vecNormSq, one_pow]
      simp [vecNormSq, vecDot, basisVec_apply]
    obtain ⟨htm, htf, htn⟩ := htest y n (basisVec k) hk
    let ψ : Vec d → Vec d := fun x ↦ (V.indicator (fun _ ↦ (3 : ℝ) ^ d) x - 1) • basisVec k
    have hh := hp ψ htm htf
    have heq : volumeAverage U (fun x ↦ vecDot (u.grad x - v.grad x) (ψ x)) =
        volumeAverage U (fun x ↦ vecDot (w.toH1Function.grad x) (ψ x)) := by
      unfold volumeAverage
      refine congrArg ((volume U).toReal⁻¹ * ·) (integral_congr_ae ?_)
      filter_upwards [hgrad] with x hx
      exact congrArg (fun z ↦ vecDot z (ψ x)) (by simpa only [H1Function.sub_grad] using hx.symm)
    rw [heq, inc_cell_test_average] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left htn
      (mul_nonneg (mul_nonneg hCm.le hT) (Real.rpow_nonneg zero_le_three _))).trans_eq ?_)
    set β : ℝ := ((n + 1 : ℤ) : ℝ) / 4
    calc
      _ = Ct * (Cm * T) * ((3 : ℝ) ^ β * (3 : ℝ) ^ (-β)) := by ring
      _ = _ := by rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hU.isDomain.isSobolevRegularDomain g +
    H1Function.const (U := U) c
  have hℓ (x) : ℓ.toFun x = affineEval c g x := by
    rw [H1Function.add_toFun]
    change (H1Function.affineOnIsSobolevRegularDomain _ g).toFun x + c = _
    rw [H1Function.affineOnIsSobolevRegularDomain_apply]
    exact add_comm _ _
  have hg (x) : ℓ.grad x = g := by
    simp only [ℓ, H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad]
    exact add_zero _
  let H := v - ℓ
  have hH : IsWeaklyHarmonicOn U H := by
    intro φ
    simp only [H, H1Function.sub_grad]
    have hsplit (x : Vec d) : vecDot (v.grad x - ℓ.grad x) (φ.toH1Function.grad x) =
        vecDot (v.grad x) (φ.toH1Function.grad x) - vecDot g (φ.toH1Function.grad x) := by
      rw [hg]
      exact sub_dotProduct (u := v.grad x) (v := g) (w := φ.toH1Function.grad x)
    rw [setIntegral_congr_fun hU.measurableSet (fun x _ ↦ hsplit x),
      integral_sub (integrableOn_vecDot_of_memVectorL2 v.grad_memVectorL2 φ.toH1Function.grad_memVectorL2)
        (integrableOn_vecDot_of_memVectorL2 (memLp_const g) φ.toH1Function.grad_memVectorL2),
      hv φ, integral_vecDot_const_h10_eq_zero, sub_zero]
  have hval : normalizedL2On U H.toFun ≤
      affineDistOn U u.toFun c g + normalizedL2On U (fun x ↦ u.toFun x - v.toFun x) := by
    have heq : H.toFun = fun x ↦ (u - ℓ).toFun x + (v - u).toFun x := by
      funext x
      simp only [H, H1Function.sub_toFun]
      ring
    rw [heq]
    refine (normalizedL2On_add_le (u - ℓ).memL2 (v - u).memL2).trans_eq ?_
    have heq' : (v - u).toFun = fun x ↦ -(u.toFun x - v.toFun x) := by
      funext x
      rw [H1Function.sub_toFun, neg_sub]
    simp only [affineDistOn, H1Function.sub_toFun, hℓ, heq', normalizedL2On_neg]
  have hosc : cubeOscillation U (n + 1) H.toFun ≤
      (3 : ℝ) ^ (-(n + 1)) * affineDistOn U u.toFun c g + Cm * T := by
    unfold cubeOscillation
    have hmean := normalizedL2On_sub_volumeAverage_le hU.measurableSet hU.volume_toReal_pos
      hU.isBounded.measure_lt_top.ne (H.memL2.integrable one_le_two) H.memL2.integrable_sq 0
    simp only [sub_zero] at hmean
    calc
      _ ≤ (3 : ℝ) ^ (-(n + 1)) * (affineDistOn U u.toFun c g +
          normalizedL2On U (fun x ↦ u.toFun x - v.toFun x)) :=
        mul_le_mul_of_nonneg_left (hmean.trans hval) (zpow_nonneg zero_le_three _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add_right hL2 _
  have havg : volumeAverageVec V u.grad - g =
      volumeAverageVec V H.grad + volumeAverageVec V w.toH1Function.grad := by
    ext k
    have hint (f : H1Function U) :
        IntegrableOn (fun x ↦ f.grad x k) V :=
      ((f.gradMemL2 k).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable one_le_two
    change volumeAverage V (fun x ↦ u.grad x k) - g k =
      volumeAverage V (fun x ↦ H.grad x k) +
        volumeAverage V (fun x ↦ w.toH1Function.grad x k)
    rw [← volumeAverage_add_eq (hint H) (hint _), ← volumeAverage_sub_const_eq
      hV.volume_toReal_pos hV.isBounded.measure_lt_top.ne (hint u)]
    unfold volumeAverage
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgrad] with x hx
    simp only [H, H1Function.sub_grad, hg, hx, Pi.sub_apply]
    ring
  rw [havg]
  refine (chain_vecNorm_add_le _ _).trans ((add_le_add
    ((hharm y n H hH).trans (mul_le_mul_of_nonneg_left hosc hCh.le))
    (blk_vecNorm_le_of_forall_abs_le hcell)).trans ?_)
  dsimp only [C]
  set D := (3 : ℝ) ^ (-(n + 1)) * affineDistOn U u.toFun c g
  have hD : 0 ≤ D := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  change Ch * (D + Cm * T) + d * (Ct * (Cm * T)) ≤ _ * (D + T)
  have hK : 0 ≤ Cm * (Ch + (d : ℝ) * Ct) := by positivity
  convert le_add_of_nonneg_right (a := Ch * (D + Cm * T) + d * (Ct * (Cm * T)))
    (add_nonneg (mul_nonneg hK hD) (mul_nonneg hCh.le hT)) using 1
  ring

end AnomalousScaling
