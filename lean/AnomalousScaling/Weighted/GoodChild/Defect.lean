module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# Affine defect of a good child

The last assertion of AZ Lemma `l.wt.goodchild` (sections/08-weighted.tex:281,295–298).
The comparator can be any positive diffusivity.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- The window defect is bounded by the homogenization error of index `1/16` times one plus
that error. Constant skew shifts do not change the affine Dirichlet solution. -/
theorem exists_defectObservable_le_homogErrorS (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Window d) (a : CoeffField d),
      IsUniformlyElliptic V.carrier a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict V.carrier, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ : ℝ, 0 < σ →
      let e := homogErrorS (1 / 16) (V.rot : Mat d) V.centre V.scale (fun x ↦ a x - H) σ
      defectObservable V a ≤ ENNReal.ofReal (C * e * (1 + e)) := by
  obtain ⟨K, hK, hcmp⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨1 + 2 * K, by linarith only [hK], ?_⟩
  intro V a ha ν hν hs H hH σ hσ e
  have hdom : IsOpen V.carrier ∧ Bornology.IsBounded V.carrier ∧ V.carrier.Nonempty :=
    rotCube_isDomain V.rot.2 V.centre V.scale
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have : IsFiniteMeasure (volumeMeasureOn V.carrier) :=
    hconv.isBoundedDomain.isFiniteMeasure_restrict_volume
  let b : CoeffField d := fun x ↦ a x - H
  have hb : IsUniformlyElliptic V.carrier b := by
    have hneg : matTranspose (-H) = -(-H) := by
      rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
    simpa only [b, sub_eq_add_neg] using ha.add_constant_skew hneg
  have hsb : ∀ᵐ x ∂volume.restrict V.carrier, symmPart (b x) = ν • (1 : Mat d) :=
    hs.mono fun x hx ↦ (symmPart_sub_const_of_skew hH (a x)).trans hx
  rw [defectObservable_eq ha]
  refine iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
  set w := solutionZeroTrace V.carrier hdom a ha ξ 0
  obtain ⟨u, ⟨ψ, hψ⟩, hufun, -, husol⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff _ hdom a ha ξ 0 w).1 rfl)
  have hu : IsDivFormWeakSolutionOn a V.carrier u 0 := fun φ ↦ by
    refine (husol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier)] with x hx
    exact congrArg (fun F ↦ vecDot F (φ.toH1Function.grad x)) hx
  have hub : IsDivFormWeakSolutionOn b V.carrier u 0 :=
    isDivFormWeakSolutionOn_sub_const_of_skew hH hu
  let v := H1Function.affineOnIsSobolevRegularDomain hconv.isSobolevRegularDomain ξ
  have hv (x : Vec d) : v.toFun x = vecDot ξ x :=
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ x
  have hvsol : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) V.carrier v 0 := by
    intro φ
    have heq (x : Vec d) : vecDot (matVecMul (σ • (1 : Mat d)) (v.grad x))
        (φ.toH1Function.grad x) =
        vecDot (σ • ξ) (φ.toH1Function.grad x) := by
      rw [show v.grad x = ξ from H1Function.affineOnIsSobolevRegularDomain_grad _ _ x,
        matVecMul_scalarMatrix]
    simp only [heq, Pi.zero_apply]
    have hz : (fun x ↦ vecDot 0 (φ.toH1Function.grad x)) = fun _ ↦ 0 := by
      funext x
      simp [vecDot]
    rw [hz, integral_zero, neg_zero]
    have hvol : 0 < (volume V.carrier).toReal := by
      change 0 < (volume (rotCube _ _ _)).toReal
      rw [volume_toReal_rotCube V.rot.2]
      positivity
    exact IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      hconv.isSobolevRegularDomain hvol.ne' _ φ
  have hbc : ψ.toH1Function.toFun =ᵐ[volume.restrict V.carrier] fun x ↦ u.toFun x - vecDot ξ x :=
    .of_forall fun x ↦ by rw [hψ]; ring
  have hbc' : ψ.toH1Function.toFun =ᵐ[volume.restrict V.carrier] fun x ↦ u.toFun x - v.toFun x :=
    hbc.mono fun x hx ↦ by simpa only [hv x] using hx
  have hzero : fracSeminorm (1 / 8) V.carrier (0 : Vec d → Vec d) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have hcmp' := hcmp V.rot V.rot.2 V.centre V.scale
  change (∀ a, IsUniformlyElliptic V.carrier a → _) at hcmp'
  have h := (hcmp' b hb ν hν hsb σ hσ 0 MemLp.zero
    (hzero ▸ ENNReal.zero_ne_top) u v hub hvsol ⟨ψ, hbc'⟩ _ rfl).1
  have hzero' : fracSeminorm (1 / 8) (rotCube (V.rot : Mat d) V.centre V.scale)
      (0 : Vec d → Vec d) = 0 := hzero
  rw [hzero', ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at h
  change (3 : ℝ) ^ (-V.scale) * normalizedL2On V.carrier (fun x ↦ u.toFun x - v.toFun x) ≤
    K * (e * (Real.sqrt σ)⁻¹ *
      (Real.sqrt ν * Real.sqrt (volumeAverage V.carrier fun x ↦ vecNormSq (u.grad x)))) at h
  have hw : w.toL2 =ᵐ[volume.restrict V.carrier] fun x ↦ u.toFun x - v.toFun x :=
    hufun.mono fun x hx ↦ by
      change u.toFun x = vecDot ξ x + w.toL2 x at hx
      change w.toL2 x = u.toFun x - v.toFun x
      rw [hx, hv]
      ring
  rw [← Schauder.normalizedL2On_congr_ae hw] at h
  have hen := compare_energy_affine_le V.rot.2 hb hσ ξ u hub ⟨ψ, hbc⟩
    (t := 1 / 16) (by norm_num)
  rw [compare_sqrt_energy hν.le (show ∀ᵐ x ∂volume.restrict
    (rotCube (V.rot : Mat d) V.centre V.scale), symmPart (b x) = ν • (1 : Mat d) from hsb),
    hξ, mul_one] at hen
  have he : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have hsig := Real.sqrt_pos.2 hσ
  calc
    _ ≤ K * (e * (Real.sqrt σ)⁻¹ *
        (Real.sqrt ν * Real.sqrt (volumeAverage V.carrier fun x ↦ vecNormSq (u.grad x)))) := h
    _ ≤ K * (e * (Real.sqrt σ)⁻¹ * ((1 + 2 * e) * Real.sqrt σ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen (by positivity)) hK.le
    _ = K * e * (1 + 2 * e) := by field_simp
    _ ≤ (1 + 2 * K) * e * (1 + e) := by
      nlinarith only [mul_nonneg hK.le he, he, sq_nonneg e]

end AnomalousScaling.Weighted
