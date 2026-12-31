module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Exports.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import IntermittentField.Local.Base.Comparison

/-! Proof of `IntermittentField.localComparison_caccioppoli`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(1): Caccioppoli. -/
theorem localComparison_caccioppoli (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (x : Vec d) (k : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x k) a →
    ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d)) →
    ∀ σ : ℝ, 0 < σ →
    ∀ w : H1Function (cube x k), IsDivFormWeakSolutionOn a (cube x k) w 0 →
      haveI : NeZero d := ⟨by omega⟩
      (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x (k - 2))
          fun p ↦ vecNormSq (w.grad p))) ≤
        C * (1 + homogErrorS (1 / 8) 1 x k a σ) ^ 2 * cubeOscillation (cube x k) k w.toFun := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, hCacc⟩ := exists_caccioppoli_rotCube d
  refine ⟨2 * (2 * K) ^ 2, ?_⟩
  intro x k a ha ν hν hsym σ hσ w hw
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have haR : IsUniformlyElliptic (rotCube 1 x k) a := by
    rwa [compare_rotCube_one]
  let V := cube x k
  let U := cube x (k - 2)
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x k).2.2.1
  have hUV : U ⊆ V := compare_cube_mono x (by omega)
  let u := w.addConst (-volumeAverage V w.toFun)
  have hgrad : u.grad = w.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
  have hu : IsDivFormWeakSolutionOn a V u 0 := fun φ ↦ by
    rw [hgrad]
    exact hw φ
  have hz : (0 : Vec d) ∈ openCubeSet (originCube d k) := by
    rw [compare_mem_originCube]
    intro i
    rw [Pi.zero_apply, abs_zero]
    positivity
  have hpatch : cube (0 : Vec d) (k - 1) ⊆ cube 0 k := compare_cube_mono 0 (by omega)
  have htrace := localizedZeroTraceFunctionOn_rotCube hR x hpatch
  have hc := hCacc 1 hR x k a haR (1 / 4) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 hz
  generalize hrot : rotCube (1 : Mat d) x k = W at hc htrace
  have hW : W = cube x k := hrot.symm.trans (compare_rotCube_one x k)
  clear hrot
  subst W
  simp only [add_zero, compare_rotCube_one] at hc htrace
  rw [Set.inter_eq_right.mpr hUV] at hc
  specialize hc u hu (htrace u)
  have hscaled : (3 : ℝ) ^ (-2 * (k : ℝ)) * volumeAverage V (fun p ↦ u.toFun p ^ 2) =
      cubeOscillation V k w.toFun ^ 2 := by
    have hexp : (3 : ℝ) ^ (-2 * (k : ℝ)) = ((3 : ℝ) ^ (-k)) ^ 2 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
      push_cast
      congr 1
      ring
    have hnonneg : 0 ≤ volumeAverage V (fun p ↦ (w.toFun p - volumeAverage V w.toFun) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hexp, cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt hnonneg]
    simp only [sub_eq_add_neg]
    rfl
  change _ ≤ _ * _ * _ * _ * volumeAverage V _ at hc
  rw [mul_assoc (_ * _ * _), hscaled] at hc
  rw [hgrad] at hc
  have henergy : volumeAverage U (fun p ↦ vecDot (w.grad p) (matVecMul (a p) (w.grad p))) =
      ν * volumeAverage U (fun p ↦ vecNormSq (w.grad p)) := by
    unfold volumeAverage
    rw [integral_congr_ae (localBase_energy_eq (ae_restrict_of_ae_restrict_of_subset hUV hsym) _),
      integral_const_mul]
    ring
  change volumeAverage U _ ≤ _ at hc
  rw [henergy] at hc
  norm_num only [show (1 - 1 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num,
    show (2 + 4 * (1 / 4) / (1 / 2) : ℝ) = 4 by norm_num,
    show ((1 / 4) / (1 / 2) : ℝ) = 1 / 2 by norm_num,
    div_div_eq_mul_div, mul_one, div_one] at hc
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hc
  let E := homogErrorS (1 / 8) 1 x k a σ
  let L := upperEllipticity (1 / 4) (.finite 1) 1 x k a
  let l := lowerEllipticity (1 / 4) (.finite 1) 1 x k a
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) 1 x k a σ
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR haR
  have hL : 0 ≤ L := by
    change 0 ≤ upperEllipticity _ _ _ _ _ _
    rw [upperEllipticity_eq hF]
    exact Book.Ch02.LambdaSq_nonneg _ _ (by norm_num) (by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible])
  have hl : 0 < l := by
    change 0 < lowerEllipticity _ _ _ _ _ _
    rw [lowerEllipticity_eq hF]
    exact Book.Ch02.lambdaSq_pos _ _ (by norm_num) (by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible])
  let A : ℝ := 2 * (1 + E) ^ 2
  have hA : 0 ≤ A := by positivity
  have hpoly : 1 + Real.sqrt 2 * E + 2 * E ^ 2 ≤ A := by
    have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have hp := mul_le_mul_of_nonneg_right hs hE
    dsimp [A]
    nlinarith only [hp, hE]
  have hb := Exports.ellipticity_le_homogErrorS hR haR hσ (t := 1 / 8) (by norm_num)
  rw [show (2 * (1 / 8) : ℝ) = 1 / 4 by norm_num] at hb
  have hLa : L ≤ σ * A := by
    have h := mul_le_mul_of_nonneg_left (hb.1.trans hpoly) hσ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at h
  have hratio : L / l ≤ A ^ 2 := by
    calc
      L / l = (σ⁻¹ * L) * (σ * l⁻¹) := by field_simp
      _ ≤ A * A := mul_le_mul (hb.1.trans hpoly) (hb.2.1.trans hpoly)
        (mul_nonneg hσ.le (inv_nonneg.mpr hl.le)) hA
      _ = A ^ 2 := (sq A).symm
  have hfactor : Real.sqrt (L / l) * L ≤ σ * A ^ 2 := by
    have hs := Real.sqrt_le_sqrt hratio
    rw [Real.sqrt_sq hA] at hs
    exact (mul_le_mul hs hLa hL hA).trans_eq (by ring)
  let M := cubeOscillation V k w.toFun
  have hm : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hc' : ν * volumeAverage U (fun p ↦ vecNormSq (w.grad p)) ≤
      (2 * K) ^ (4 : ℕ) * (Real.sqrt (L / l) * L) * M ^ 2 := by
    change _ ≤ (K * 2) ^ (4 : ℕ) * Real.sqrt (L / l) * L * M ^ 2 at hc
    rwa [mul_comm K 2, mul_assoc ((2 * K) ^ (4 : ℕ))] at hc
  have hsq : ν * volumeAverage U (fun p ↦ vecNormSq (w.grad p)) ≤
      σ * ((2 * (2 * K) ^ 2) * (1 + E) ^ 2 * M) ^ 2 := by
    refine (hc'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by positivity) _)) (sq_nonneg _))).trans_eq ?_
    dsimp [A]
    ring
  have hnorm : 0 ≤ (2 * (2 * K) ^ 2) * (1 + E) ^ 2 * M := by positivity
  have hf := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hν.le, Real.sqrt_mul hσ.le, Real.sqrt_sq hnorm] at hf
  exact (inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)).2 hf

end

end IntermittentField.Provider
