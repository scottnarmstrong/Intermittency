module

public import AnomalousScaling.Proof.Recurrence.Sampling
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # The fresh multiplier with an independent direction -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrating the fresh multiplier estimate against the law of an independent direction
preserves the relative error, including for a direction of variable length. -/
theorem recurrence_fresh_moment_transfer {p mult ε : ℝ} (hp : 0 < p) (hεmult : ε < mult)
    {X : Ω → Vec d} {T : Ω → Mat d} (hX : AEMeasurable X μ) (hT : AEMeasurable T μ)
    (hind : IndepFun X T μ) (hXp : Integrable (fun ω ↦ vecNorm (X ω) ^ p) μ)
    (hfix : ∀ x : Vec d,
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + T ω)) x) ^ p ∂μ) - mult * vecNorm x ^ p| ≤
        ε * vecNorm x ^ p) :
    Integrable (fun ω ↦ vecNorm (matVecMul (matTranspose (1 + T ω)) (X ω)) ^ p) μ ∧
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + T ω)) (X ω)) ^ p ∂μ) -
        mult * (∫ ω, vecNorm (X ω) ^ p ∂μ)| ≤ ε * (∫ ω, vecNorm (X ω) ^ p ∂μ) := by
  let F (z : Vec d × Mat d) := vecNorm (matVecMul (matTranspose (1 + z.2)) z.1) ^ p
  have hF0 (z : Vec d × Mat d) : 0 ≤ F z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hF : Continuous F := by
    refine (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.comp ?_).rpow_const (fun _ ↦ Or.inr hp.le)
    show Continuous (fun z : Vec d × Mat d ↦ matVecMul (matTranspose (1 + z.2)) z.1)
    unfold matVecMul matTranspose
    fun_prop
  have hfixInt (x : Vec d) : Integrable (fun ω ↦ F (x, T ω)) μ := by
    by_cases hx : x = 0
    · subst x
      simp only [F, show ∀ A : Mat d, matVecMul A 0 = 0 from Matrix.mulVec_zero,
        show vecNorm (0 : Vec d) = 0 from norm_zero, Real.zero_rpow hp.ne']
      exact integrable_zero _ _ _
    by_contra hn
    have hh := hfix x
    change |(∫ ω, F (x, T ω) ∂μ) - _| ≤ _ at hh
    have hxnorm : 0 < vecNorm x := by
      change 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
      exact norm_pos_iff.mpr (fun h ↦ hx (congrArg WithLp.ofLp h))
    have hxpow : 0 < vecNorm x ^ p := Real.rpow_pos_of_pos hxnorm _
    have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh) hxpow
    rw [integral_undef hn, zero_sub, abs_neg, abs_of_nonneg
      (mul_nonneg (hε.trans hεmult.le) hxpow.le)] at hh
    exact (hεmult.not_ge (le_of_mul_le_mul_right hh hxpow))
  let G (x : Vec d) := ∫ ω, F (x, T ω) ∂μ
  have hGbound (x : Vec d) : G x ≤ (mult + ε) * vecNorm x ^ p := by
    have h := le_abs_self (G x - mult * vecNorm x ^ p)
    have hh := hfix x
    change |G x - _| ≤ _ at hh
    linarith only [h.trans hh]
  have hG0 (x : Vec d) : 0 ≤ G x := integral_nonneg fun ω ↦ hF0 _
  have hFmeas : AEStronglyMeasurable (fun ω ↦ F (X ω, T ω)) μ :=
    (hF.measurable.comp_aemeasurable (hX.prodMk hT)).aestronglyMeasurable
  have hFint : Integrable (fun ω ↦ F (X ω, T ω)) μ := by
    refine ⟨hFmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ hF0 (X ω, T ω))).2 ?_⟩
    rw [recurrence_lintegral_indepFun hX hT hind hF.measurable.ennreal_ofReal]
    have hle (ω : Ω) : (∫⁻ ω', ENNReal.ofReal (F (X ω, T ω')) ∂μ) ≤
        ENNReal.ofReal ((mult + ε) * vecNorm (X ω) ^ p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfixInt (X ω)) (ae_of_all _ fun _ ↦ hF0 _)]
      exact ENNReal.ofReal_le_ofReal (hGbound (X ω))
    refine (lintegral_mono hle).trans_lt ?_
    have hi := hXp.const_mul (mult + ε)
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ (mult + ε) * vecNorm (X ω) ^ p :=
      ae_of_all _ fun ω ↦ (hG0 _).trans (hGbound (X ω))
    exact (hasFiniteIntegral_iff_ofReal hnn).1 hi.2
  have hGmeas : AEStronglyMeasurable (fun ω ↦ G (X ω)) μ := by
    have he (x : Vec d) :
        (∫ t, F (x, t) ∂μ.map T) = G x :=
      integral_map hT (hF.stronglyMeasurable.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    simp_rw [← he]
    exact (hF.stronglyMeasurable.integral_prod_right').measurable.comp_aemeasurable hX |>.aestronglyMeasurable
  have hGint : Integrable (fun ω ↦ G (X ω)) μ := by
    refine (hXp.const_mul (mult + ε)).mono' hGmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hG0 _)]
    exact hGbound _
  refine ⟨hFint, ?_⟩
  change |(∫ ω, F (X ω, T ω) ∂μ) - _| ≤ _
  rw [recurrence_integral_indepFun hX hT hind hF.stronglyMeasurable hFint]
  change |(∫ ω, G (X ω) ∂μ) - _| ≤ _
  rw [← integral_const_mul, ← integral_sub hGint (hXp.const_mul mult), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hGint.sub (hXp.const_mul mult)).abs)
    (hXp.const_mul ε) fun ω ↦ hfix (X ω))

end AnomalousScaling.Proof
