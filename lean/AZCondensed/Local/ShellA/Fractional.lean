module

public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.LocalStability.Fresh.Seminorm
import Homogenization.Geometry.ConvexDomain
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Scaled fractional norm of a bounded Lipschitz field -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local

/-- Equation (7.16). The mixed fractional norm is bounded by the supremum of the field plus the
cutoff length times the supremum of its weak Jacobian. -/
theorem exists_fracFullNorm_le_w1infty (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)}, IsOpenBoundedConvexDomain U →
      U.Nonempty → ∀ (f : Fin d → W1pFunction U ⊤) (L : ℤ),
      let F (x : Vec d) := fun i ↦ f i x
      let DF (x : Vec d) := LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (fun i j ↦ (f i).grad x j : Mat d))
      Prelim.fracFullNorm L U F ≤ ENNReal.ofReal
        (C * ((eLpNorm (fun x ↦ HilbertVec.ofVec (F x)) ⊤ (volume.restrict U)).toReal +
          (3 : ℝ) ^ L * (eLpNorm DF ⊤ (volume.restrict U)).toReal)) := by
  obtain ⟨D, hD, hsplit⟩ := LocalStability.exists_fracSeminorm_quarter_sq_le d
  refine ⟨1 + Real.sqrt D, by positivity, ?_⟩
  intro U hU hne f L F DF
  let μ : Measure (Vec d) := volume.restrict U
  let H : Vec d → HilbertVec d := fun x ↦ HilbertVec.ofVec (F x)
  let B := (eLpNorm H ⊤ μ).toReal
  let G := (eLpNorm DF ⊤ μ).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hvol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU.isOpen.measure_ne_zero volume hne) hU.volume_lt_top.ne
  have : IsFiniteMeasure μ := hU.isFiniteMeasure_restrict_volume
  have hHmem : MemLp H ⊤ μ := by
    have hmem : MemLp F ⊤ μ := memLp_pi_iff.mpr fun i ↦ (f i).memLp
    exact (HilbertVec.ofVecL d).comp_memLp' hmem
  have hb : ∀ᵐ x ∂μ, ‖H x‖ ≤ B := by
    have h := ae_le_eLpNormEssSup (f := H) (μ := μ)
    rw [← eLpNorm_exponent_top hHmem.aestronglyMeasurable] at h
    filter_upwards [h] with x hx
    simpa [B] using ENNReal.toReal_mono hHmem.eLpNorm_ne_top hx
  have hL2 : normalizedL2On U (fun x ↦ euclideanNorm (F x)) ≤ B := by
    apply normalizedL2On_le_of_sq_le hB
    have hm : MemLp (fun x ↦ euclideanNorm (F x)) 2 μ := by
      simpa only [euclideanNorm_eq_norm_ofVec] using
        (hHmem.norm.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top))
    unfold volumeAverage
    rw [← Measure.restrict_apply_univ, ← measureReal_def]
    change (μ.real Set.univ)⁻¹ * (∫ x, euclideanNorm (F x) ^ 2 ∂μ) ≤ B ^ 2
    have hi : (∫ x, euclideanNorm (F x) ^ 2 ∂μ) ≤ ∫ _ : Vec d, B ^ 2 ∂μ := by
      apply integral_mono_ae hm.integrable_sq (integrable_const _)
      filter_upwards [hb] with x hx
      rw [euclideanNorm_eq_norm_ofVec]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
    simpa [μ, measureReal_def, Measure.restrict_apply_univ] using hvol.ne'
  have hsem := hsplit (m := d) le_rfl hU hne f L
  let R : ℝ := (3 : ℝ) ^ ((L : ℝ) / 4)
  have hR : 0 < R := by dsimp [R]; positivity
  have hsem' : (volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U,
      ENNReal.ofReal (vecNormSq (F x - F y)) *
        ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * (1 / 4))) ≤
      ENNReal.ofReal (D * (3 : ℝ) ^ (3 * (L : ℝ) / 2) * G ^ 2 +
        D * (3 : ℝ) ^ (-(L : ℝ) / 2) * B ^ 2) := by
    refine le_of_eq_of_le ?_ hsem
    congr 1
    apply lintegral_congr fun x ↦ ?_
    apply lintegral_congr fun y ↦ ?_
    change ENNReal.ofReal (vecNormSq (F x - F y)) * ENNReal.ofReal (euclideanDist x y) ^
      (-((d : ℝ) + 2 * (1 / 4))) =
        ENNReal.ofReal (‖H x - H y‖ ^ 2 * euclideanDist x y ^ (-(d : ℝ) - 1 / 2))
    by_cases hxy : x = y
    · subst y
      simp [vecNormSq, vecDot]
    have hdist : 0 < euclideanDist x y :=
      lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (fun h ↦ hxy (euclideanDist_eq_zero_iff.mp h)))
    rw [ENNReal.ofReal_rpow_of_pos hdist, ← ENNReal.ofReal_mul (vecNormSq_nonneg _)]
    congr 1
    rw [show -(↑d + 2 * (1 / 4 : ℝ)) = -(d : ℝ) - 1 / 2 by ring]
    have hsub : HilbertVec.ofVec (F x - F y) = H x - H y := by rfl
    rw [← hsub, ← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq]
  have hscale₁ : R ^ 2 * (3 : ℝ) ^ (3 * (L : ℝ) / 2) = ((3 : ℝ) ^ L) ^ 2 := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have hscale₂ : R ^ 2 * (3 : ℝ) ^ (-(L : ℝ) / 2) = 1 := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    rw [show (L : ℝ) / 4 * (2 : ℕ) + -(L : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  let S := D * (3 : ℝ) ^ (3 * (L : ℝ) / 2) * G ^ 2 +
    D * (3 : ℝ) ^ (-(L : ℝ) / 2) * B ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hbound : R * Real.sqrt S ≤ Real.sqrt D * (B + (3 : ℝ) ^ L * G) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hS, mul_pow, Real.sq_sqrt hD.le]
    dsimp [S]
    rw [mul_add]
    calc
      _ = D * ((R ^ 2 * (3 : ℝ) ^ (3 * (L : ℝ) / 2)) * G ^ 2 +
        (R ^ 2 * (3 : ℝ) ^ (-(L : ℝ) / 2)) * B ^ 2) := by ring
      _ ≤ _ := by
        rw [hscale₁, hscale₂, one_mul]
        apply mul_le_mul_of_nonneg_left _ hD.le
        have hcross : 0 ≤ B * ((3 : ℝ) ^ L * G) := mul_nonneg hB (by positivity)
        nlinarith only [hcross]
  have hsqrt : Prelim.fracSeminorm (1 / 4) U F ≤ ENNReal.ofReal (Real.sqrt S) := by
    unfold Prelim.fracSeminorm
    refine (ENNReal.rpow_le_rpow hsem' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    change ENNReal.ofReal S ^ (1 / 2 : ℝ) = _
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hS (by norm_num)]
  change Prelim.fracFullNorm L U F ≤ ENNReal.ofReal ((1 + Real.sqrt D) * (B + (3 : ℝ) ^ L * G))
  unfold Prelim.fracFullNorm
  calc
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal R * ENNReal.ofReal (Real.sqrt S) :=
      add_le_add (ENNReal.ofReal_le_ofReal hL2) (mul_le_mul' le_rfl hsqrt)
    _ = ENNReal.ofReal (B + R * Real.sqrt S) := by
      rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add hB (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hn : 0 ≤ (3 : ℝ) ^ L * G := by positivity
      linarith only [hbound, hn])

end AZCondensed.Local
