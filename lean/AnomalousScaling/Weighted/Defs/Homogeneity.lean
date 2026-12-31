module

public import AnomalousScaling.Weighted.Defs.Observables

/-!
# Homogeneity of the cell moment and of the admissible pairs

`𝒞_V` is homogeneous of degree `p` and `𝒩_V` of degree one, and `𝒜_V(a)` is a cone
(AZ `sections/08-weighted.tex:91`); both depend on the functions only up to null sets.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

theorem windowCellMoment_congr_ae {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale) (e' : Vec d)
    (p : ℝ) {G G' : Vec d → Vec d} (h : G =ᵐ[volume.restrict V.carrier] G') :
    windowCellMoment n e' p V G = windowCellMoment n e' p V G' := by
  refine congrArg (· / _) (finsum_mem_congr rfl fun z hz ↦ ?_)
  have h' := ae_restrict_of_ae_restrict_of_subset (cell_subset_carrier hn hz) h
  have : volumeAverageVec (rotCube (V.rot : Mat d)
      (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G = volumeAverageVec
        (rotCube (V.rot : Mat d) (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G' := by
    funext i
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [h'] with y hy
    rw [hy]
  rw [this]

theorem windowCellMoment_smul (n : ℤ) (e' : Vec d) {p c : ℝ} (hc : 0 ≤ c) {V : Window d}
    (hn : n + 2 ≤ V.scale) (G : Vec d → Vec d) :
    windowCellMoment n e' p V (fun y ↦ c • G y) = c ^ p * windowCellMoment n e' p V G := by
  have hfin := finite_cellIndex_window (d := d) (show n ≤ V.scale - 2 by lia)
  have key : ∀ S : Set (Vec d), vecDot (matVecMul (V.rot : Mat d) e')
      (volumeAverageVec S fun y ↦ c • G y) =
        c * vecDot (matVecMul (V.rot : Mat d) e') (volumeAverageVec S G) := fun S ↦ by
    have : volumeAverageVec S (fun y ↦ c • G y) = c • volumeAverageVec S G := by
      funext i
      change volumeAverage S (fun y ↦ c * G y i) = c * volumeAverage S fun y ↦ G y i
      simp only [volumeAverage, integral_const_mul]
      ring
    rw [this]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  simp only [windowCellMoment, key, abs_mul, abs_of_nonneg hc,
    Real.mul_rpow hc (abs_nonneg _)]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.mul_sum, mul_div_assoc]

theorem IsAdmissiblePair.smul {V : Window d} {a : CoeffField d} {u : H1Function V.carrier}
    {g : Vec d → Vec d} (h : IsAdmissiblePair V a u g) (c : ℝ) :
    IsAdmissiblePair V a (c • u) (fun y ↦ c • g y) := by
  refine ⟨h.1.const_smul c, fun φ ↦ ?_⟩
  have e1 : ∀ y, vecDot (matVecMul (a y) ((c • u).grad y)) (φ.toH1Function.grad y) =
      c * vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
    change vecDot (matVecMul (a y) (c • u.grad y)) _ = _
    rw [show matVecMul (a y) (c • u.grad y) = c • matVecMul (a y) (u.grad y) from
      Matrix.mulVec_smul _ _ _]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have e2 : ∀ y, vecDot (c • g y) (φ.toH1Function.grad y) =
      c * vecDot (g y) (φ.toH1Function.grad y) := fun y ↦ by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp only [e1, e2, integral_const_mul]
  rw [h.2 φ, mul_neg]

private theorem wtHolderHalfSeminorm_smul_le {c : ℝ} (hc : 0 < c) (U : Set (Vec d))
    (g : Vec d → Vec d) :
    holderHalfSeminorm U (fun y ↦ c • g y) ≤ ENNReal.ofReal c * holderHalfSeminorm U g := by
  have hsup : ∀ f : Vec d → Vec d,
      holderHalfSup U (fun y ↦ c • f y) = ENNReal.ofReal c * holderHalfSup U f := fun f ↦ by
    have e : ∀ x y : Vec d, ENNReal.ofReal (vecNorm (c • f x - c • f y) /
        vecNorm (x - y) ^ (1 / 2 : ℝ)) = ENNReal.ofReal c *
          ENNReal.ofReal (vecNorm (f x - f y) / vecNorm (x - y) ^ (1 / 2 : ℝ)) := fun x y ↦ by
      rw [← ENNReal.ofReal_mul hc.le, ← smul_sub, ← mul_div_assoc]
      congr 2
      simp only [vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc.le]
    simp only [holderHalfSup, e, ENNReal.mul_iSup]
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  conv_rhs => rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun g' hg' ↦ (iInf₂_le (fun y ↦ c • g' y) ?_).trans_eq (hsup g')
  filter_upwards [hg'] with y hy
  rw [hy]

/-- `𝒩_W` is homogeneous of degree one. -/
theorem normalizedSize_smul (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (W : Set (Vec d)) {c : ℝ}
    (hc : 0 < c) (u : Vec d → ℝ) (g : Vec d → Vec d) :
    normalizedSize σbar Cδ l W (fun y ↦ c * u y) (fun y ↦ c • g y) =
      ENNReal.ofReal c * normalizedSize σbar Cδ l W u g := by
  have hhol : holderHalfSeminorm W (fun y ↦ c • g y) =
      ENNReal.ofReal c * holderHalfSeminorm W g := by
    refine le_antisymm (wtHolderHalfSeminorm_smul_le hc W g) ?_
    have h := wtHolderHalfSeminorm_smul_le (inv_pos.2 hc) W fun y ↦ c • g y
    simp only [inv_smul_smul₀ hc.ne'] at h
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
      one_mul]
  have hosc : cubeOscillation W l (fun y ↦ c * u y) = c * cubeOscillation W l u := by
    have hav : volumeAverage W (fun y ↦ c * u y) = c * volumeAverage W u := by
      simp only [volumeAverage, integral_const_mul]
      ring
    have hsq : volumeAverage W (fun y ↦ (c * u y - c * volumeAverage W u) ^ 2) =
        c ^ 2 * volumeAverage W fun y ↦ (u y - volumeAverage W u) ^ 2 := by
      simp only [← mul_sub, mul_pow, volumeAverage, integral_const_mul]
      ring
    simp only [cubeOscillation, normalizedL2On, hav, hsq]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring
  simp only [normalizedSize, sizeDelta, hhol, hosc, ENNReal.ofReal_mul hc.le]
  ring

end AnomalousScaling.Weighted
