module

public import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction

/-!
# Interior regularity at a common local radius

On the interior window, freeze the coefficient at each centre. A single bound on the
energy on the enclosing cube supplies the local energy and forcing budgets.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory Metric
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open DivergenceFormProcess.Form
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- An interior gradient bound at radius `R` on a cube of radius `Rm`.
The coefficient is scalar in its symmetric part and has a Lipschitz bound relative
to the lower scalar bound `σ`. -/
theorem exists_regRepresentative_onInterior [NeZero d] :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ (c : Vec d) {Rm R : ℝ}, 0 < R → R ≤ Rm →
        ∀ {S : Set (Vec d)}, IsOpen S → (∀ z ∈ S, ball z R ⊆ ball c Rm) →
        ∀ {b : CoeffField d} {u : H1Function (ball c Rm)} {f : Vec d → ℝ} {σ L : ℝ},
        0 < σ → 0 ≤ L → L * R ≤ η → ContinuousOn b (ball c Rm) →
        (∀ z ∈ S, ∃ s : ℝ, σ ≤ s ∧ symmPart (b z) = s • (1 : Mat d)) →
        (∀ z ∈ S, ∀ x ∈ ball c Rm,
          ‖matrixToHilbertOperator (b x - b z)‖ ≤ σ * L * dist x z) →
        IsScalarForcedWeakSolution b (ball c Rm) f u →
        MemScalarLInfOn (ball c Rm) f →
        let G := (Rm / R) ^ ((d : ℝ) / 2) * vectorNormalizedL2On (ball c Rm) u.grad +
          R * (σ⁻¹ * scalarLInfSizeOn (ball c Rm) f)
        ∃ g : Vec d → Vec d, ContinuousOn g S ∧ g =ᵐ[volume.restrict S] u.grad ∧
          (∀ x ∈ S, euclideanNorm (g x) ≤ C * G) ∧
          ∀ x ∈ S, ∀ y ∈ S,
            euclideanNorm (g x - g y) ≤ C * (G / Real.sqrt R) *
              Real.sqrt (euclideanNorm (x - y)) := by
  obtain ⟨η, t, C₀, hη, ht, ht₁, hC₀, hdec⟩ := exists_gradientDecay_frozen (d := d)
  let P := metricToEuclideanVolumePrice d * Real.sqrt ((t ^ 2)⁻¹ ^ d)
  let T := campanatoTailConstant (1 / 2) * ballVolumePrice 6 d
  let K := (d : ℝ) * P * (1 + T / t)
  let H := (d : ℝ) * clipLocalHolderConstant d (1 / 2) * P * (Real.sqrt d / t) +
    2 * K * Real.sqrt (3 * d)
  let V₁ := (volume (smallContrastUnitBall d)).toReal
  let Vp := Real.sqrt ((2 : ℝ) ^ d / V₁)
  let A := max 1 Vp
  have hP : 0 ≤ P := mul_nonneg (metricToEuclideanVolumePrice_nonneg d) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := mul_nonneg (campanatoTailConstant_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
    (ballVolumePrice_nonneg _ _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by
    have := clipLocalHolderConstant_nonneg d (by norm_num : (0 : ℝ) < 1 / 2)
    dsimp [H]
    positivity
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  refine ⟨η, max K H * (C₀ * A), hη, by positivity, ?_⟩
  intro c Rm R hR hRm S hS hmargin b u f σ L hσ hL hLR hb hsym hosc hu hf G
  let W := ball c Rm
  have hdiv : 0 ≤ Rm / R := div_nonneg (hR.trans_le hRm).le hR.le
  have hW : 0 < (volume W).toReal := volume_metricBall_toReal_pos c (hR.trans_le hRm)
  have hvec : 0 ≤ vectorNormalizedL2On W u.grad := normalizedL2On_nonneg _ _
  have hforce : 0 ≤ scalarLInfSizeOn W f := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := add_nonneg
    (mul_nonneg (Real.rpow_nonneg hdiv _) hvec)
    (mul_nonneg hR.le (mul_nonneg (inv_nonneg.mpr hσ.le) hforce))
  have hdec' (z : Vec d) (hz : z ∈ S) (n : ℕ) :
      let V := euclideanBall z ((t ^ 2) ^ n * R)
      vectorNormalizedL2On V u.grad ≤ C₀ * A * G ∧
        ∃ p : Vec d, vectorNormalizedL2On V (fun y ↦ u.grad y - p) ≤
          t ^ n * (C₀ * A * G) := by
    let V := euclideanBall z R
    have hV : 0 < (volume V).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero z hR))
    have hsub : V ⊆ W := (euclideanBall_subset_metricBall hR).trans (hmargin z hz)
    obtain ⟨s, hs, hsk⟩ := hsym z hz
    have hs₀ := hσ.trans_le hs
    have hcontrast (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
        CoefficientIdentityDistanceLE (euclideanBall z r) (normalizedFrozenCoeff s b z) (L * r) := by
      filter_upwards [self_mem_ae_restrict (isOpen_euclideanBall z r).measurableSet] with x hx
      have hxW := ball_subset_ball hrR (euclideanBall_subset_metricBall hr hx) |> hmargin z hz
      have hxD := (mem_ball.1 (euclideanBall_subset_metricBall hr hx)).le
      have heq : normalizedFrozenCoeff s b z x - (1 : Mat d) = s⁻¹ • (b x - b z) := by
        unfold normalizedFrozenCoeff
        rw [show b x - (b z - s • (1 : Mat d)) = (b x - b z) + s • (1 : Mat d) by abel,
        smul_add, smul_smul, inv_mul_cancel₀ hs₀.ne', one_smul, add_sub_cancel_right]
      rw [heq]
      change ‖matrixToHilbertOperator (s⁻¹ • (b x - b z))‖ ≤ _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs₀.le)]
      calc
        _ ≤ s⁻¹ * (σ * L * dist x z) :=
          mul_le_mul_of_nonneg_left (hosc z hz x hxW) (inv_nonneg.mpr hs₀.le)
        _ ≤ s⁻¹ * (σ * L * r) := by gcongr
        _ = (σ / s) * (L * r) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hs₀).2 hs)
    have hopen := isOpen_euclideanBall z R
    have hforceV : scalarLInfSizeOn V f ≤ scalarLInfSizeOn W f :=
      ENNReal.toReal_mono hf.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    have hnorm := vectorNormalizedL2On_le_of_subset hsub hW hV
      (memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2)
    have hVp : 0 ≤ Vp := Real.sqrt_nonneg _
    have hratio : Real.sqrt ((volume W).toReal / (volume V).toReal) =
        Vp * (Rm / R) ^ ((d : ℝ) / 2) := by
      rw [volume_metricBall_toReal c (hR.trans_le hRm),
        volume_euclideanBall_toReal_eq_unit_mul_pow z hR, mul_pow]
      have hV₁ : V₁ ≠ 0 := Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero
        (0 : Vec d) (by norm_num)
      rw [show (2 : ℝ) ^ d * Rm ^ d / (V₁ * R ^ d) =
          ((2 : ℝ) ^ d / V₁) * (Rm / R) ^ d by rw [div_pow]; field_simp [hV₁, hR.ne']]
      rw [Real.sqrt_mul (by positivity)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdiv]
      congr 1
      ring
    rw [hratio] at hnorm
    have hbud : vectorNormalizedL2On V u.grad + R * (s⁻¹ * scalarLInfSizeOn V f) ≤ A * G := by
      have hnorm' : vectorNormalizedL2On V u.grad ≤
          A * ((Rm / R) ^ ((d : ℝ) / 2) * vectorNormalizedL2On W u.grad) := by
        refine hnorm.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (Real.rpow_nonneg hdiv _) hvec)
      have hforce' : R * (s⁻¹ * scalarLInfSizeOn V f) ≤
          A * (R * (σ⁻¹ * scalarLInfSizeOn W f)) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_inv₀ hs₀ hσ |>.2 hs)
          hforceV ENNReal.toReal_nonneg (inv_nonneg.mpr hσ.le)) hR.le).trans ?_
        exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      exact (add_le_add hnorm' hforce').trans_eq (by dsimp only [G]; ring)
    have h := hdec z hR hs₀ hsk (hb.mono hsub) hL hLR hcontrast
      (hu.restrictSubset hopen hsub) (hf.mono_measure (Measure.restrict_mono hsub le_rfl)) n
    have hgrad : (u.restrict hopen hsub).grad = u.grad := rfl
    simp only [hgrad] at h
    obtain ⟨hm, p, hp⟩ := h
    exact ⟨hm.trans ((mul_le_mul_of_nonneg_left hbud hC₀).trans_eq (by ring)), p,
      hp.trans ((mul_le_mul_of_nonneg_left hbud (by positivity)).trans_eq (by ring))⟩
  obtain ⟨g, hg, hae, hsup, hhol⟩ := exists_regRepresentative_of_gradientDecay hR hRm ht ht₁
    hS hmargin u.grad_memVectorL2 (show 0 ≤ C₀ * A * G by positivity) hdec'
  refine ⟨g, hg, hae, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (hsup x hx).trans ((mul_le_mul_of_nonneg_right (le_max_left K H)
      (show 0 ≤ C₀ * A * G by positivity)).trans_eq (by ring))
  · refine (hhol x hx y hy).trans ?_
    calc
      H * (C₀ * A * G / Real.sqrt R) * Real.sqrt (euclideanNorm (x - y)) =
          H * ((C₀ * A * G / Real.sqrt R) * Real.sqrt (euclideanNorm (x - y))) := mul_assoc _ _ _
      _ ≤ max K H * ((C₀ * A * G / Real.sqrt R) * Real.sqrt (euclideanNorm (x - y))) :=
        mul_le_mul_of_nonneg_right (le_max_right K H) (by positivity)
      _ = _ := by ring

end

end AnomalousScaling.LocalStability.Reg
