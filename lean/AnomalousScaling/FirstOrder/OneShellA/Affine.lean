module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Model.BlockLinear.AffineSlope
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Pythagoras

/-!
# Comparison with the affine datum

Three facts used in Step 1 of the proof of Proposition `p.oneshell`(a)
(`sections/13-first-order.tex:434-441`) and in the cap `(e.fo.cap)`: the affine slope is bounded
by the oscillation, and a solution with affine datum differs from the datum by at most the
homogenization error times its energy.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `|∇ℓ(F, U)| ≤ 14 M(U; F)` on a cube. -/
theorem osa_vecNorm_affineSlope_le (x : Vec d) (l : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x l))) :
    vecNorm (affineSlope (cube x l) (AnomalousScaling.TwoLevel.isBox_cube x l).affineDomain (hF.toLp F)) ≤
      14 * cubeOscillation (cube x l) l F := by
  set g := affineSlope (cube x l) (AnomalousScaling.TwoLevel.isBox_cube x l).affineDomain (hF.toLp F) with hgdef
  obtain ⟨c, hc⟩ := (eq_affineSlope_iff (cube x l) (AnomalousScaling.TwoLevel.isBox_cube x l).affineDomain
    (hF.toLp F) g).1 hgdef
  have hdist : ∀ (c : ℝ) (g : Vec d),
      affineDistOn (cube x l) (hF.toLp F) c g = affineDistOn (cube x l) F c g := fun c g ↦ by
    unfold affineDistOn normalizedL2On volumeAverage
    exact congrArg Real.sqrt (congrArg _ (integral_congr_ae
      (hF.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])))
  have hex : affineExcessRaw (cube x l) (hF.toLp F) = affineExcessRaw (cube x l) F := by
    unfold affineExcessRaw affineDistSet
    simp only [hdist]
  have hmin : IsAffineMinimizer (cube x l) F c g := (hdist _ _).symm.trans (hc.trans hex)
  have hlo := (AnomalousScaling.TwoLevel.two_pyth (AnomalousScaling.TwoLevel.isBox_cube x l) hF hmin).1
  have hM : 0 ≤ cubeOscillation (cube x l) l F :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hg : vecNorm g ^ 2 = vecNormSq g := vecNorm_sq_eq_vecNormSq g
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hM) ?_
  nlinarith only [hlo, hg, sq_nonneg (affineExcessScaled l (cube x l) F),
    sq_nonneg (cubeOscillation (cube x l) l F)]

/-- `w ↦ ∇ℓ(w, U)` is a linear map. -/
theorem osa_isLinearMap_affineSlope {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
    IsLinearMap ℝ (affineSlope U hU) := by
  have hadd : ∀ a b : ScalarL2 U, affineSlope U hU (a + b) =
      affineSlope U hU a + affineSlope U hU b := fun a b ↦ by
    have h := Model.affineSlope_smul_add hU (1 : ℝ) a b
    rwa [one_smul, one_smul] at h
  have h0 : affineSlope U hU 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  refine ⟨hadd, fun c a ↦ ?_⟩
  have h := Model.affineSlope_smul_add hU c a 0
  rwa [add_zero, h0, add_zero] at h

/-- `M(U; f - g) ≤ M(U; f) + M(U; g)`. -/
theorem osa_cubeOscillation_sub_le (x : Vec d) (l : ℤ) {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x l))) (hg : MemLp g 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l (fun y ↦ f y - g y) ≤
      cubeOscillation (cube x l) l f + cubeOscillation (cube x l) l g := by
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  have hav : volumeAverage (cube x l) (fun y ↦ f y - g y) =
      volumeAverage (cube x l) f - volumeAverage (cube x l) g := by
    simp only [volumeAverage]
    rw [integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two), mul_sub]
  unfold cubeOscillation
  rw [← mul_add, hav]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_three _)
  have h := normalizedL2On_add_le (W := cube x l)
    (hf.sub (memLp_const (volumeAverage (cube x l) f)))
    (hg.sub (memLp_const (volumeAverage (cube x l) g))).neg
  replace h := h.trans_eq (congrArg _ (normalizedL2On_neg (cube x l)
    (g - fun _ ↦ volumeAverage (cube x l) g)))
  refine le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_)) h
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

/-- The affine function with gradient `ξ` solves the constant coefficient equation on every
cube on which it is restricted. -/
theorem osa_affine_solution (x : Vec d) (l : ℤ) (σ : ℝ) (ξ : Vec d) (w : H1Function (cube x l))
    (hw : ∀ y, w.grad y = ξ) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x l) w 0 := fun φ ↦ by
  have hc := (compare_cube_domain x l).1
  have : IsFiniteMeasure (volumeMeasureOn (cube x l)) :=
    hc.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  have hvol : (volume (cube x l)).toReal ≠ 0 := by
    rw [(compare_cube_domain x l).2.2.2]
    positivity
  have h := IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
    hc.isSobolevRegularDomain hvol (matVecMul (σ • (1 : Mat d)) ξ) φ
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans h
  rw [hw]

/-- A solution with the affine datum `ξ` is within `C ε 𝖾` of the datum in oscillation
(Lemma `l.fo.propagation`(a) with `ψ = ℓ_ξ`). -/
theorem osa_oscillation_affine (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube x l) η → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ y ∂volume.restrict (cube x l), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (ξ : Vec d) (u : H1Function (cube x l)),
      IsDivFormWeakSolutionOn η (cube x l) u 0 →
      (∃ z : H10Function (cube x l), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube x l)] fun y ↦ u.toFun y - vecDot ξ y) →
      MemLp (fun y ↦ u.toFun y - vecDot ξ y) 2 (volume.restrict (cube x l)) ∧
        cubeOscillation (cube x l) l (fun y ↦ u.toFun y - vecDot ξ y) ≤
          C * (foError (1 / 16) σ x l η * foEnergy σ ν (cube x l) u.grad) := by
  obtain ⟨C, hC, H⟩ := fo_propagation_dirichlet d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨C, hC, fun x l η hη ν hν hsymm σ hσ ξ u hu hbc ↦ ?_⟩
  have hdom := (compare_cube_domain x l).1
  have : IsFiniteMeasure (volumeMeasureOn (cube x l)) :=
    hdom.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓ
  have hℓfun : ℓ.toFun = fun y ↦ vecDot ξ y := funext fun y ↦
    H1Function.affineOnIsSobolevRegularDomain_apply hdom.isSobolevRegularDomain ξ y
  have hmem : MemLp (fun y ↦ u.toFun y - vecDot ξ y) 2 (volume.restrict (cube x l)) :=
    u.memL2.sub (show MemLp (fun y ↦ vecDot ξ y) 2 _ from hℓfun ▸ ℓ.memL2)
  have h0 : MemVectorL2 (cube x l) (0 : Vec d → Vec d) := MemLp.zero
  have hfin : fracSeminorm (1 / 8) (cube x l) (0 : Vec d → Vec d) ≠ ∞ := by
    rw [foGood_fracSeminorm_zero]
    exact ENNReal.zero_ne_top
  have hf : foForcing σ (1 / 8) x l (0 : Vec d → Vec d) = 0 := by
    simp [foForcing, foGood_fracSeminorm_zero]
  have hq : foNegForcing σ x l (0 : Vec d → Vec d) ≤ 0 := by
    refine (foNegForcing_le hσ x l MemLp.zero).trans_eq ?_
    have h : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    simp [h, normalizedL2On, volumeAverage]
  have h := H x l η hη ν hν hsymm σ hσ 0 0 h0 hfin h0 u ℓ hu (by
      rw [sub_zero]
      exact osa_affine_solution x l σ ξ ℓ fun y ↦
        H1Function.affineOnIsSobolevRegularDomain_grad hdom.isSobolevRegularDomain ξ y)
    (by
      obtain ⟨z, hz⟩ := hbc
      exact ⟨z, by rw [hℓfun]; exact hz⟩) (1 / 16) (Or.inr ⟨rfl, rfl⟩)
  rw [hf, mul_zero, add_zero, hℓfun] at h
  refine ⟨hmem, le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hq).trans_eq
    (add_zero _)) hC.le))⟩
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zpow_nonneg zero_le_three _)
  refine mul_le_mul_of_nonneg_left (foVariance_le ?_ hmem) (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [(compare_cube_domain x l).2.2.2]
  positivity

end AnomalousScaling.FirstOrder
