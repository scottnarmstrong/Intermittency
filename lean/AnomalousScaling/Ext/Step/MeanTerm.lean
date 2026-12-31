module

public import AnomalousScaling.Ext.Decor.Scalar
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Ext.Decor.Taylor
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.LinearIdentity
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The deterministic mean-slope pairing

Independence of the lagged factor permits applying the cutoff Taylor estimate
at each fixed grandchild observation. Its linear term has mean zero.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Step

open AnomalousScaling.Decor AnomalousScaling.FirstOrder AnomalousScaling.Proof

private theorem step_matInner_norm_le {d : ℕ} (T K : Mat d) :
    |matInner T K| ≤ (d : ℝ) ^ 2 * ‖T‖ * ‖K‖ := by
  rw [dec_matInner_eq]
  calc
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, |T a b * K a b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, ‖T‖ * ‖K‖ := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm T) (Matrix.norm_entry_le_entrywise_sup_norm K)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring

private theorem step_integral_matInner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {T : Ω → Mat d} (hT : Integrable T μ) (K : Mat d) :
    (∫ ω, matInner (T ω) K ∂μ) = matInner (∫ ω, T ω ∂μ) K := by
  simp only [dec_matInner_eq]
  let ev (a b : Fin d) : Mat d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : Vec d →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : Mat d →L[ℝ] Vec d)
  have hi (a b : Fin d) : Integrable (fun ω ↦ T ω a b) μ := (ev a b).integrable_comp hT
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_mul_const]
      congr 1
      exact (ev a b).integral_comp_comm hT
    · exact fun b _ ↦ (hi a b).mul_const _
  · exact fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hi a b).mul_const _

/-- Pairing the cutoff test with a deterministic matrix incurs a second-moment
error when the lagged factor is independent and has mean identity. -/
private theorem step_cutoff_mean_pairing (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {p : ℝ}, 1 ≤ p → p ≤ 2 →
    ∀ {x : Ω → Vec d} {P : Ω → Mat d}, AEMeasurable x μ → AEMeasurable P μ →
      IndepFun x P μ → Integrable (fun ω ↦ vecNorm (x ω) ^ p) μ →
      MemLp (fun ω ↦ P ω - 1) 2 μ → (∫ ω, P ω ∂μ) = 1 →
    ∀ K : Mat d,
      Integrable (fun ω ↦ matInner (cutoffSlopeTest p (x ω) (P ω)) K) μ ∧
      Integrable (fun ω ↦ matInner (cutoffSlopeTest p (x ω) 1) K) μ ∧
      |(∫ ω, matInner (cutoffSlopeTest p (x ω) (P ω)) K ∂μ) -
        (∫ ω, matInner (cutoffSlopeTest p (x ω) 1) K ∂μ)| ≤
        C * ‖K‖ * (∫ ω, ‖P ω - 1‖ ^ 2 ∂μ) * ∫ ω, vecNorm (x ω) ^ p ∂μ := by
  obtain ⟨C, hC, hT⟩ := cutoffSlopeTest_mean_estimate d
  obtain ⟨D, hD, hDtest⟩ := cutoffSlopeTest_estimates d
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro Ω _ μ _ p hp hp₂ x P hx hP hind hxP hPD hmean K
  let F (z : Vec d × Mat d) := matInner (cutoffSlopeTest p z.1 z.2) K
  have hp₀ : 0 < p := by linarith
  have hPair : Measurable (fun A : Mat d ↦ matInner A K) := by
    rw [show (fun A : Mat d ↦ matInner A K) = fun A ↦ ∑ a : Fin d, ∑ b : Fin d, A a b * K a b by
      funext A; exact dec_matInner_eq A K]
    exact Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
      Matrix.measurable_apply.mul_const _
  have hF : Measurable F := hPair.comp (measurable_cutoffSlopeTest hp₀)
  have hsize (z : Vec d × Mat d) : |F z| ≤ (d : ℝ) ^ 2 * D * ‖K‖ * vecNorm z.1 ^ p := by
    have h := (hDtest p hp hp₂ z.1).1 z.2 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h
    exact (step_matInner_norm_le _ K).trans (by
      calc
        _ ≤ (d : ℝ) ^ 2 * (D * vecNorm z.1 ^ p) * ‖K‖ := by gcongr
        _ = _ := by ring)
  have hi {Q : Ω → Mat d} (hQ : AEMeasurable Q μ) : Integrable (fun ω ↦ F (x ω, Q ω)) μ :=
    (hxP.const_mul _).mono' (hF.comp_aemeasurable (hx.prodMk hQ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hsize (x ω, Q ω))
  refine ⟨hi hP, hi aemeasurable_const, ?_⟩
  change |(∫ ω, F (x ω, P ω) ∂μ) - (∫ ω, F (x ω, 1) ∂μ)| ≤ _
  rw [recurrence_integral_indepFun hx hP hind hF.stronglyMeasurable (hi hP)]
  have he (ω : Ω) : |(∫ ω', F (x ω, P ω') ∂μ) - F (x ω, 1)| ≤
      ((d : ℝ) ^ 2 * C * ‖K‖ * (∫ ω', ‖P ω' - 1‖ ^ 2 ∂μ)) * vecNorm (x ω) ^ p := by
    obtain ⟨hI, hbound⟩ := hT p hp hp₂ (x ω) μ P hPD hmean
    dsimp only [F]
    rw [step_integral_matInner hI]
    have hsub :
        matInner (∫ ω', cutoffSlopeTest p (x ω) (P ω') ∂μ) K -
          matInner (cutoffSlopeTest p (x ω) 1) K =
        matInner ((∫ ω', cutoffSlopeTest p (x ω) (P ω') ∂μ) - cutoffSlopeTest p (x ω) 1) K := by
      simp only [dec_matInner_eq, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    calc
      _ ≤ _ := step_matInner_norm_le _ _
      _ ≤ (d : ℝ) ^ 2 * (C * vecNorm (x ω) ^ p * (∫ ω', ‖P ω' - 1‖ ^ 2 ∂μ)) * ‖K‖ := by gcongr
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun ω ↦ (∫ ω', F (x ω, P ω') ∂μ) - F (x ω, 1)) μ := by
    -- Replace P by its measurable version inside the section integral.
    have h1' : StronglyMeasurable (fun z : Vec d × Ω ↦ F (z.1, hP.mk P z.2)) :=
      (hF.comp (measurable_fst.prodMk (hP.measurable_mk.comp measurable_snd))).stronglyMeasurable
    have heq (z : Vec d) : (∫ ω', F (z, hP.mk P ω') ∂μ) = ∫ ω', F (z, P ω') ∂μ :=
      integral_congr_ae (hP.ae_eq_mk.symm.mono fun ω hω ↦ congrArg (fun A ↦ F (z, A)) hω)
    simp_rw [← heq]
    exact (h1'.integral_prod_right' (ν := μ)).measurable.comp_aemeasurable hx |>.aestronglyMeasurable.sub
      (hF.comp_aemeasurable (hx.prodMk aemeasurable_const)).aestronglyMeasurable
  have hmajor := hxP.const_mul ((d : ℝ) ^ 2 * C * ‖K‖ * (∫ ω, ‖P ω - 1‖ ^ 2 ∂μ))
  have hdif := hmajor.mono' hmeas (ae_of_all _ he)
  rw [← integral_sub (hdif.add (hi aemeasurable_const) |>.congr
    (ae_of_all _ fun ω ↦ sub_add_cancel _ _)) (hi aemeasurable_const)]
  exact abs_integral_le_integral_abs.trans ((integral_mono hdif.abs hmajor he).trans_eq
    (integral_const_mul _ _))

/-- The expected cutoff test against the mean slopes reduces to the scalar
mean plus the second-moment error of the lagged factor. -/
theorem step_cutoff_mean_slope (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (M : ABKModel d) {γ cstar : ℝ},
    0 < γ ∧ γ ≤ 1 / 256 → 0 < cstar ∧ cstar ≤ 3 / 2 →
    IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {n L' L m : ℤ} {e e' : Vec d}, vecNorm e = 1 → vecNorm e' = 1 →
    ∀ {p : ℝ}, 1 ≤ p → p ≤ 2 → ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
    (let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤) →
    ∀ {B D : ℝ}, 0 ≤ D →
    ∀ (K : pairIndex d n L' L m → Mat d),
    (∀ i, ‖K i‖ ≤ D) →
    (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) = meanSlope M hs • (1 : Mat d) →
    (∀ i, MemLp (fun ω ↦ laggedFactor M hs i ω - 1) 2 M.P.toMeasure) →
    (∀ i, (∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure) = 1) →
    (∀ i, (∫ ω, ‖laggedFactor M hs i ω - 1‖ ^ 2 ∂M.P.toMeasure) ≤ B) →
    let _ := neZero_of_model M
    let F (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ω :=
      matInner (cutoffSlopeTest p (obsGrand M hs e' y ω) (laggedFactor M hs i ω)) (K i)
    (∀ i y, Integrable (F i y) M.P.toMeasure) ∧
      |(∫ ω, pairCellAvg (fun i y ↦ F i y ω) ∂M.P.toMeasure) -
        meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
        C * D * B * (structureFunction M n e e' p L').toReal := by
  obtain ⟨C, hC, hpair⟩ := step_cutoff_mean_pairing d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hγ hcstar hM hR n L' L m e e' he he' p hp hp₂ hs hS B D hD K hKsize hK hP hMean hBnd
  classical
  let : NeZero d := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  let : Nonempty I := recurrence_nonempty_pairIndex d n L' L m
  let μ := M.P.toMeasure
  let X (i : I) (y : pairCells d n L' i.1) ω := obsGrand M hs e' y ω
  let F (i : I) (y : pairCells d n L' i.1) ω :=
    matInner (cutoffSlopeTest p (X i y ω) (laggedFactor M hs i ω)) (K i)
  let F₀ (i : I) (y : pairCells d n L' i.1) ω := matInner (cutoffSlopeTest p (X i y ω) 1) (K i)
  let G (i : I) (y : pairCells d n L' i.1) := ∫ ω, vecNorm (X i y ω) ^ p ∂μ
  have hp₀ : 0 < p := by linarith
  have hObs (i : I) := recurrence_grand_moments_of_pos M hγ hcstar hM hR he he' hp₀ hs hS i
  have hPair (i : I) (y : pairCells d n L' i.1) :
      Integrable (F i y) μ ∧ |(∫ ω, F i y ω ∂μ) - ∫ ω, F₀ i y ω ∂μ| ≤ C * D * B * G i y := by
    have HB := AnomalousScaling.Block.block_factors_indep_past M hs i
    have hx : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] (X i y) :=
      (measurable_pi_apply y).comp (AnomalousScaling.Block.block_observations_measurable M hs i e').2
    have hxA : AEMeasurable (X i y) μ := NullMeasurable.aemeasurable
      (hx.mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _) le_rfl)
    have h := hpair hp hp₂ hxA (recurrence_aemeasurable_sigmaIoc HB.2.1)
      (recurrence_indepFun_sigmaLE HB.2.2.2 hx).symm ((hObs i).1 y) (hP i) (hMean i) (K i)
    have hM₀ : 0 ≤ ∫ ω, ‖laggedFactor M hs i ω - 1‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
    have hG₀ : 0 ≤ G i y := integral_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
    refine ⟨h.1, h.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hKsize i) hC) (hBnd i) hM₀ (mul_nonneg hC hD)) hG₀
  have hGavg : pairCellAvg G = (structureFunction M n e e' p L').toReal := by
    rw [pairCellAvg_eq_pairAvg]
    have hPoint (i : I) : cellAvg _ (G i) = (structureFunction M n e e' p L').toReal := (hObs i).2
    simp only [hPoint, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Nat.card_eq_fintype_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨fun i y ↦ (hPair i y).1, ?_⟩
  change |(∫ ω, pairCellAvg (fun i y ↦ F i y ω) ∂μ) - _| ≤ C * D * B * _
  rw [recurrence_integral_pairCellAvg_sections (fun i y ↦ (hPair i y).1),
    ← cutoffSlopeTest_identity_mean M hγ hcstar hM hR he he' hp₀ hs hS K hK, ← hGavg]
  change |pairCellAvg (fun i y ↦ ∫ ω, F i y ω ∂μ) -
    pairCellAvg (fun i y ↦ ∫ ω, F₀ i y ω ∂μ)| ≤ C * D * B * pairCellAvg G
  let ι := (Σ i : I, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  simp only [pairCellAvg_eq_sum, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun (z : ι) _ ↦ (hPair z.1 z.2).2)) (Nat.cast_nonneg _)

end AnomalousScaling.Step
