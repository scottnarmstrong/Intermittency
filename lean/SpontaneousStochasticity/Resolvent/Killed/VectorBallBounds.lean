module

public import SpontaneousStochasticity.Resolvent.Killed.VectorBall
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.HarmonicReplacement

/-!
# Bounded forcing in the ball estimate

The finite measure of the unit ball gives the required finite-exponent source
bound from the essential supremum of the vector load.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open MeasureTheory Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

private theorem killed_vector_chart_bound (x : Vec d) {R : ℝ} (hR : 0 < R)
    {G : Vec d → Vec d} {N p : ℝ} (hN : 0 ≤ N)
    (hG : AEStronglyMeasurable (fun y => HilbertVec.ofVec (G y))
      (volume.restrict (euclideanBall x R)))
    (hGN : ∀ᵐ y ∂volume.restrict (euclideanBall x R), euclideanNorm (G y) ≤ N) :
    MemVectorLpOn (smallContrastUnitBall d) p (fun y => G (ballChart x R y)) ∧
      vectorLpSizeOn (smallContrastUnitBall d) p (fun y => G (ballChart x R y)) ≤
        (((volume.restrict (smallContrastUnitBall d)) Set.univ) ^
          (ENNReal.ofReal p).toReal⁻¹).toReal * N := by
  let μ : Measure (Vec d) := volume.restrict (smallContrastUnitBall d)
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (euclideanBall (0 : Vec d) 1))
    exact (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
      (by norm_num : (0 : ℝ) < 1)).isFiniteMeasure_restrict_volume
  have hchart := quasiMeasurePreserving_ballChart x hR
  have hm : AEStronglyMeasurable (fun y => HilbertVec.ofVec (G (ballChart x R y))) μ :=
    hG.comp_quasiMeasurePreserving hchart
  have hb : ∀ᵐ y ∂μ, ‖HilbertVec.ofVec (G (ballChart x R y))‖ ≤ N := by
    simpa only [euclideanNorm_eq_norm_ofVec] using hchart.ae hGN
  have ht := memLp_top_of_bound hm N hb
  have hpow : μ Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  constructor
  · exact ht.mono_exponent le_top
  · have hLp := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hm hb
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top) hLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN] at h
    unfold vectorLpSizeOn
    simp only [euclideanNorm_eq_norm_ofVec]
    rw [eLpNorm_norm _ hm]
    exact h

/-- On each fixed ball the half-Hölder seminorm is controlled linearly by
gradient energy and the two essential-supremum bounds. -/
theorem killed_schauder_ball_bounded_loads [NeZero d] (hd : 2 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Vec d) {a : CoeffField d} {u : H1Function (euclideanBall x R)}
      {g : Vec d → ℝ} {G : Vec d → Vec d} {M N : ℝ},
      0 ≤ M → 0 ≤ N → Measurable a →
      CoefficientIdentityDistanceLE (euclideanBall x R) a (smallContrastThreshold d (1 / 2)) →
      IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall x R) u g G →
      AEStronglyMeasurable g (volume.restrict (euclideanBall x R)) →
      AEStronglyMeasurable (fun y => HilbertVec.ofVec (G y))
        (volume.restrict (euclideanBall x R)) →
      (∀ᵐ y ∂volume.restrict (euclideanBall x R), |g y| ≤ M) →
      (∀ᵐ y ∂volume.restrict (euclideanBall x R), euclideanNorm (G y) ≤ N) →
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall x (R / 2)) ∧
        V =ᵐ[volume.restrict (euclideanBall x R)] u.toFun ∧
        EuclideanHolderBoundOn (euclideanBall x (R / 2)) (1 / 2)
          (C * (vectorLpSizeOn (euclideanBall x R) 2 u.grad + M + N)) V := by
  let A := R ^ (-(d : ℝ) / 2)
  let B := (((volume.restrict (smallContrastUnitBall d)) Set.univ) ^
    (ENNReal.ofReal (schauderSourceExponent d (1 / 2))).toReal⁻¹).toReal
  let D := R ^ (1 - 1 / 2 : ℝ) * smallContrastZerothSchauderConstant d
  have hA : 0 ≤ A := Real.rpow_nonneg hR.le _
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hR.le _)
    (smallContrastZerothSchauderConstant_nonneg d)
  refine ⟨D * (A + R + 2 * B), by positivity, ?_⟩
  intro x a u g G M N hM hN ha hcontrast heq hgm hGm hgM hGN
  have hg := memLp_top_of_bound hgm M (by simpa only [Real.norm_eq_abs] using hgM)
  obtain ⟨hG, hSizeG⟩ := killed_vector_chart_bound x hR (p := schauderSourceExponent d (1 / 2))
    hN hGm hGN
  have hδ : 0 ≤ smallContrastThreshold d (1 / 2) := by
    unfold smallContrastThreshold
    positivity
  obtain ⟨V, hVc, hVae, hVH⟩ := killed_schauder_ball x hR hd
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1) hδ le_rfl
    ha hcontrast heq hg hG
  have hSizeg : scalarLInfSizeOn (euclideanBall x R) g ≤ M := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (f := g) (by simpa only [Real.norm_eq_abs] using hgM))
    rw [ENNReal.toReal_ofReal hM] at h
    simpa only [scalarLInfSizeOn, eLpNorm_exponent_top hgm] using h
  refine ⟨V, hVc, hVae, fun y hy z hz => (hVH y hy z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
  rw [← mul_assoc, smallContrastZerothOrderDataSize, smallContrastDataSize,
    vectorLpSizeOn_two_ballTransfer_grad x hR, scalarLInfSizeOn_ballScalarSource x hR]
  change D * (_ + _ + _) ≤ (D * (A + R + 2 * B)) * _
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  have hi : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [hi]
  let E := vectorLpSizeOn (euclideanBall x R) 2 u.grad
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hbound : A * E + 2 * (B * N) + R * M ≤ (A + R + 2 * B) * (E + M + N) := by
    nlinarith only [mul_nonneg hA hM, mul_nonneg hA hN, mul_nonneg hR.le hE,
      mul_nonneg hR.le hN, mul_nonneg hB hE, mul_nonneg hB hM]
  have hVector : 2 * vectorLpSizeOn (smallContrastUnitBall d)
      (schauderSourceExponent d (1 / 2)) (fun y => G (ballChart x R y)) ≤ 2 * (B * N) :=
    mul_le_mul_of_nonneg_left hSizeG (by norm_num)
  exact (add_le_add (add_le_add (le_refl (A * E)) hVector)
    (mul_le_mul_of_nonneg_left hSizeg hR.le)).trans hbound

end SpontaneousStochasticity.Resolvent
