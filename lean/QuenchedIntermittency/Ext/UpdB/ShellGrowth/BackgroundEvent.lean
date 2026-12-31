module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.BackgroundRange
public import QuenchedIntermittency.Separation.Background.Errors.Good
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import Mathlib.Probability.Independence.Integration
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
import QuenchedIntermittency.Separation.Background.Errors.Meas
import QuenchedIntermittency.Separation.Background.Errors.Moment
import QuenchedIntermittency.Separation.Background.Prob.Event

/-! # The background of the example with bounded Laplacian shells

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise: the event
of Lemma 10.1 for the sample without the noise near the active cubes.

The variable `Y_i` sees at most one of the boxes, the one at the scale `i - D_*`. The removed sample is
independent of the event `V` that this box is empty, and on `V` the two samples have the same `Y_i`. So
`E Y_i(removed) P[V] ≤ E Y_i(full)`, and `P[V] ≥ exp (-2·4^d)`. The local lemma then runs for the law of the
removed sample, with constants which depend only on `d` and `c*`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ} [NeZero d]

/-- The removal of the boxes multiplies the bound on the mean of `Y_i` by at most `exp (2·4^d)`. -/
theorem lintegral_qibY_removedSample_le (M : ABKModel d) {A amp : ℝ} {lam₂ : ℝ≥0} (hlam : lam₂ ≤ 1)
    (hρ : ShellField.zeroShellLaw M.P = bumpLaw d A amp lam₂) (I : Finset ℤ) (i : ℤ) {C : ℝ}
    (hC : ∫⁻ ω, qibY M ω i ∂M.P.toMeasure ≤ ENNReal.ofReal C) :
    ∫⁻ ω, qibY M ω i ∂(noiseSeq d lam₂).map (removedSample M.gamma A amp I) ≤
      ENNReal.ofReal (C * Real.exp (2 * 4 ^ d)) := by
  have hP := modelLaw_eq_map_noise M hρ
  have hY := qibY_measurable M i
  have hR := measurable_removedSample (d := d) M.gamma A amp I
  have hN := measurable_noiseSample (d := d) M.gamma A amp
  rw [hP, lintegral_map hY hN] at hC
  rw [lintegral_map hY hR]
  set μ := noiseSeq d lam₂
  let t : Set (↥(I ×ˢ boxCells d) → ℕ × (ℕ → (Fin d → ℝ) × Mat d)) :=
    {u | ∀ p, p.1.1 = i - qibDs d → (u p).1 = 0}
  have ht : MeasurableSet t := by
    simp only [t, Set.ofPred_forall]
    exact MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
      (measurable_fst.comp (measurable_pi_apply p)) (measurableSet_singleton 0)
  have hV := measurable_boxNoise (d := d) I ht
  have hq : ENNReal.ofReal (Real.exp (-(2 * 4 ^ d))) ≤ μ (boxNoise I ⁻¹' t) :=
    (le_noiseSeq_emptyBox hlam (i - qibDs d)).trans (measure_mono fun η hη p hp ↦ by
      have h := hη p.1.2 (Finset.mem_product.1 p.2).2
      rwa [← hp] at h)
  have hgood : ∀ᵐ η ∂μ, Cutoff.LowerTailGood (noiseSample M.gamma A amp η) :=
    ae_of_ae_map hN.aemeasurable (hP ▸ Cutoff.ae_lowerTailGood M)
  have hind := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (μ := μ) (hY.comp hR)
    ((measurable_const.indicator ht).comp (measurable_boxNoise I))
    ((indepFun_removedSample_boxNoise (d := d) M.gamma A amp lam₂ I).comp hY
      (measurable_const.indicator (f := fun _ ↦ (1 : ℝ≥0∞)) ht))
  have hone : ∫⁻ η, ((t.indicator fun _ ↦ (1 : ℝ≥0∞)) ∘ boxNoise I) η ∂μ = μ (boxNoise I ⁻¹' t) :=
    lintegral_indicator_one hV
  rw [hone] at hind
  have hle : (∫⁻ η, qibY M (removedSample M.gamma A amp I η) i ∂μ) * μ (boxNoise I ⁻¹' t) ≤
      ENNReal.ofReal C := by
    refine hind.symm.trans_le ((lintegral_mono_ae ?_).trans hC)
    filter_upwards [hgood] with η hη
    by_cases h : boxNoise I η ∈ t
    · have heq := qibY_removedSample M I hη (i := i) fun hk c hc ↦
        h ⟨(i - qibDs d, c), Finset.mem_product.2 ⟨hk, hc⟩⟩ rfl
      simp only [Pi.mul_apply, Function.comp_apply, Set.indicator_of_mem h, mul_one, heq, le_rfl]
    · simp only [Pi.mul_apply, Function.comp_apply, Set.indicator_of_notMem h, mul_zero, zero_le]
  have hexp : ENNReal.ofReal (Real.exp (-(2 * 4 ^ d))) * ENNReal.ofReal (Real.exp (2 * 4 ^ d)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
  calc ∫⁻ η, qibY M (removedSample M.gamma A amp I η) i ∂μ
      = (∫⁻ η, qibY M (removedSample M.gamma A amp I η) i ∂μ) *
          ENNReal.ofReal (Real.exp (-(2 * 4 ^ d))) * ENNReal.ofReal (Real.exp (2 * 4 ^ d)) := by
        rw [mul_assoc, hexp, mul_one]
    _ ≤ _ := mul_le_mul_left ((mul_le_mul_right hq _).trans hle) _

/-- The range of dependence of the shells of the removed sample, for the `σ`-algebras of the integral
tests. -/
theorem indep_lihLocalSigma_removedSample (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) (k : ℤ) (U V : Set (Vec d)) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hUV : ∀ x ∈ U, ∀ y ∈ V, √d * (3 : ℝ) ^ k ≤ ‖x - y‖) :
    Indep ((ShellField.lihLocalSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((ShellField.lihLocalSigma V).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((noiseSeq d lam₂).map (removedSample γ A amp I)) :=
  indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (indep_shellValues_removedSample γ A amp lam₂ I k hUV)
    (MeasurableSpace.comap_mono (OrderTiltEvent.lihLocalSigma_le_shellValues hU)))
    (MeasurableSpace.comap_mono (OrderTiltEvent.lihLocalSigma_le_shellValues hV))

/-- **The background with removed noise.** There are `B`, `γ₁` and `T`,
depending only on `d` and `c*`, such that for every model made of the shot noise with `lam₂ ≤ 1` and `γ ≤ γ₁`, and every finite set `I` of scales, the removed sample satisfies
the bounds of Lemma 10.1 with probability at least `exp (-B (m - n + 1))`. The constants do not
depend on `A`, `amp`, `lam₂` and `I`. -/
theorem removed_background (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ B γ₁ T : ℝ, 1 ≤ B ∧ 0 < γ₁ ∧ 1 ≤ T ∧ ∀ (A amp : ℝ) (lam₂ : ℝ≥0), lam₂ ≤ 1 →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ShellField.zeroShellLaw M.P = bumpLaw d A amp lam₂ → γ ≤ γ₁ →
      ∀ n m : ℤ, n ≤ m → ∀ I : Finset ℤ,
        ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤
          noiseSeq d lam₂ {η | Cutoff.LowerTailGood (removedSample γ A amp I η) ∧
            ∀ i ≤ m + qibDs d, QibYBound M (removedSample γ A amp I η) T n i} := by
  obtain ⟨C, γ₁, _, hγ₁, hmean⟩ := qibackA_moment d cstar hcstar
  obtain ⟨B, T, hB, hT, hprob⟩ := qibackB_event_of_law d (C * Real.exp (2 * 4 ^ d))
  refine ⟨B, γ₁, T, hB, hγ₁, hT, ?_⟩
  intro A amp lam₂ hlam γ M hM hR hρ hγ n m hnm I
  obtain rfl := hM.1
  have hm := measurable_removedSample (d := d) M.gamma A amp I
  have : IsProbabilityMeasure ((noiseSeq d lam₂).map (removedSample M.gamma A amp I)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hac : (noiseSeq d lam₂).map (removedSample M.gamma A amp I) ≪ M.P.toMeasure := by
    rw [modelLaw_eq_map_noise M hρ]
    exact map_removedSample_absolutelyContinuous M.gamma A amp hlam I
  have h := hprob M ((noiseSeq d lam₂).map (removedSample M.gamma A amp I)) hac
    (iIndepFun_removedSample M.gamma A amp lam₂ I)
    (indep_lihLocalSigma_removedSample M.gamma A amp lam₂ I)
    (fun i ↦ lintegral_qibY_removedSample_le M hlam hρ I i (hmean _ M hM hR hγ i)) n m hnm
  refine h.trans_eq ?_
  rw [Measure.map_apply hm (qibackB_measurableSet_event M T n _)]
  rfl

end QuenchedIntermittency.ShellGrowth
