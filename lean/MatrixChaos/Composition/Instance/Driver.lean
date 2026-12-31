module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.Independence
import MatrixChaos.Composition.Instance.Kernel
import MatrixChaos.Composition.Instance.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The forward and reversed composition noises are flow drivers. This uses only their
Gaussian increment laws and spatial covariance, together with the definition of the filtration. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem compSigma_le (hW : IsCompNoise P W Q) (s t : ℝ≥0) : compSigma P W s t ≤ mΩ := by
  refine sup_le (iSup_le fun r => iSup_le fun _ => iSup_le fun x => ?_)
    (MeasurableSpace.generateFrom_le fun A hA => hA.1)
  exact ((hW.measurable r x).sub (hW.measurable s x)).comap_le

private theorem compSigma_measurable (s t : ℝ≥0) {r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W s t] fun ω => W r ω x - W s ω x := by
  refine (comap_measurable _).mono ?_ le_rfl
  unfold compSigma
  apply le_sup_of_le_left
  exact le_iSup_of_le r (le_iSup_of_le ⟨hsr, hrt⟩
    (le_iSup (fun y : EuclideanSpace ℝ (Fin d) =>
      MeasurableSpace.comap (fun ω => W r ω y - W s ω y) inferInstance) x))

private theorem compSigma_mono_right (s : ℝ≥0) {t t' : ℝ≥0} (h : t ≤ t') :
    compSigma P W s t ≤ compSigma P W s t' := by
  refine sup_le (iSup_le fun r => iSup_le fun hr => iSup_le fun x => ?_) le_sup_right
  exact (compSigma_measurable (P := P) (W := W) s t' hr.1 (hr.2.trans h) x).comap_le

private theorem compSigma_antitone_left {s s' t : ℝ≥0} (hs : s ≤ s') (ht : s' ≤ t) :
    compSigma P W s' t ≤ compSigma P W s t := by
  refine sup_le (iSup_le fun r => iSup_le fun hr => iSup_le fun x => ?_) le_sup_right
  have H := (compSigma_measurable (P := P) (W := W) s t (hs.trans hr.1) hr.2 x).sub
    (compSigma_measurable (P := P) (W := W) s t hs ht x)
  exact (show Measurable[compSigma P W s t] (fun ω => W r ω x - W s' ω x) by
    simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using H).comap_le

private theorem compNoise_drift_zero (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {u u' : ℝ≥0} (hu : u ≤ u') (x : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    ∫ ω, fderiv ℝ (fun y => (W u' ω y - W u ω y) i) x (EuclideanSpace.single k 1) *
      (W u' ω x - W u ω x) k ∂P = 0 := by
  have h := hW.integral_iteratedFDeriv_increment_mul hQ hu 1 0 i k x x
    (fun _ => EuclideanSpace.single k 1) (fun j => Fin.elim0 j)
  simpa only [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, sub_self, smul_zero,
    hQ.fderiv_apply_zero, _root_.zero_apply, mul_zero, intervalIntegral.integral_zero] using h

omit mΩ in
private theorem compNoise_forward_increment (u u' : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    -W u' ω x - -W u ω x = -(W u' ω x - W u ω x) := by abel

/-- The negative of the composition noise drives the forward flow. -/
theorem IsCompNoise.isFlowDriver_forward (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (s Λ : ℝ≥0) :
    IsFlowDriver P (compSigma P W s) s Λ (fun u ω y => -W u ω y) := by
  have _ := hd
  refine ⟨compSigma_le hW s, fun u u' _ huu' => compSigma_mono_right (P := P) (W := W) s huu',
    ?_, fun u x => (hW.measurable u x).neg, fun u ω => ((hW.smooth u ω).of_le (by simp)).neg,
    ?_, ?_, ?_, ?_⟩
  · intro u x hsu _
    simp_rw [compNoise_forward_increment]
    exact (compSigma_measurable (P := P) (W := W) s u hsu le_rfl x).neg
  · intro u u' hsu huu' _
    refine indep_of_indep_of_le_left (hW.indep_compSigma hsu huu') (iSup_le fun x => ?_)
    refine le_iSup_of_le x ?_
    have h := (comap_measurable (fun ω => W u' ω x - W u ω x)).neg
    simp_rw [compNoise_forward_increment]
    exact h.comap_le
  · intro u u' x _ _ _
    simp only [compNoise_forward_increment, integral_neg, hW.integral_increment, neg_zero]
  · intro q
    obtain ⟨C, hC⟩ := hW.increment_moment hQ Λ q
    refine ⟨C, fun n hn u u' x _ huu' hu' => ?_⟩
    have hN (ω : Ω) : iteratedFDeriv ℝ n (fun y => -(W u' ω y - W u ω y)) x =
        -iteratedFDeriv ℝ n (fun y => W u' ω y - W u ω y) x := iteratedFDeriv_neg_apply
    simpa only [compNoise_forward_increment, hN, norm_neg] using hC n hn huu' hu' x
  · intro u u' x _ huu' _ i
    simp only [compNoise_forward_increment, PiLp.neg_apply, fderiv_fun_neg, _root_.neg_apply,
      neg_mul_neg, compNoise_drift_zero hQ hW huu' x, Finset.sum_const_zero]

omit mΩ in
private theorem compNoise_rev_increment (t u u' : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    revNoise W t u' ω x - revNoise W t u ω x = W (t - u) ω x - W (t - u') ω x := by
  simp only [revNoise]
  abel

/-- The time reversal of the composition noise drives the backward flow. -/
theorem IsCompNoise.isFlowDriver_rev (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (t : ℝ≥0) :
    IsFlowDriver P (fun v => compSigma P W (t - v) t) 0 t (revNoise W t) := by
  have _ := hd
  refine ⟨fun v => compSigma_le hW (t - v) t,
    fun u u' _ huu' => compSigma_antitone_left (P := P) (W := W) (tsub_le_tsub_left huu' t) tsub_le_self,
    ?_, fun u x => (hW.measurable t x).sub (hW.measurable (t - u) x),
    fun u ω => ((hW.smooth t ω).sub (hW.smooth (t - u) ω)).of_le (by simp), ?_, ?_, ?_, ?_⟩
  · intro u x _ _
    simp only [compNoise_rev_increment, tsub_zero]
    exact compSigma_measurable (P := P) (W := W) (t - u) t tsub_le_self le_rfl x
  · intro u u' _ huu' _
    simp only [compNoise_rev_increment]
    exact hW.indep_compSigma_of_disjoint (tsub_le_tsub_left huu' _) (Or.inl le_rfl)
  · intro u u' x _ _ _
    simp only [compNoise_rev_increment, hW.integral_increment]
  · intro q
    obtain ⟨C, hC⟩ := hW.increment_moment hQ t q
    refine ⟨C, fun n hn u u' x _ huu' hu' => ?_⟩
    have hΔ : t - u - (t - u') = u' - u := tsub_tsub_tsub_cancel_left hu'
    simpa only [compNoise_rev_increment, hΔ] using
      hC n hn (tsub_le_tsub_left huu' t) (tsub_le_self (a := t) (b := u)) x
  · intro u u' x _ huu' _ i
    simp only [compNoise_rev_increment, compNoise_drift_zero hQ hW (tsub_le_tsub_left huu' t) x,
      Finset.sum_const_zero]

end MatrixChaos
