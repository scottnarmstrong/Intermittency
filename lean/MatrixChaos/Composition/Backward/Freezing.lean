module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.Instance.Independence
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Common.Law.NullSets
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Freezing the later band of noise while averaging tests of a backward step on the earlier band. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s r t : ℝ≥0}

/-- The interval σ-algebra embeds in the ambient one. -/
theorem backFlow_compSigma_le (hW : IsCompNoise P W Q) (s t : ℝ≥0) : compSigma P W s t ≤ mΩ := by
  refine sup_le (iSup_le fun u => iSup_le fun _ => iSup_le fun x => ?_)
    (MeasurableSpace.generateFrom_le fun _ h => h.1)
  exact ((hW.measurable u x).sub (hW.measurable s x)).comap_le

private theorem backFlow_indep_bands (hW : IsCompNoise P W Q) :
    Indep (compSigma P W s r) (compSigma P W r t) P := by
  let A := Icc s r × EuclideanSpace ℝ (Fin d)
  let B := Icc r t × EuclideanSpace ℝ (Fin d)
  let X (a : A) (ω : Ω) := W a.1 ω a.2 - W s ω a.2
  let Y (b : B) (ω : Ω) := W b.1 ω b.2 - W r ω b.2
  let i : A ⊕ B → ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun a => (s, a.1, a.2)) (fun b => (r, b.1, b.2))
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    refine (hW.gaussian_increment.comp_right i).congr ?_
    intro z
    cases z <;> exact .of_forall fun _ => rfl
  have hmX (a : A) : Measurable (X a) := (hW.measurable _ _).sub (hW.measurable _ _)
  have hmY (b : B) : Measurable (Y b) := (hW.measurable _ _).sub (hW.measurable _ _)
  have hi := hg.indepFun_of_covariance_strongDual (fun a => (hmX a).aemeasurable)
    (fun b => (hmY b).aemeasurable) (fun a b L R => by
      have h := hW.indep_compSigma_of_disjoint a.1.2.1 (Or.inl a.1.2.2) (t := t)
      have hX : Measurable[⨆ x, MeasurableSpace.comap (fun ω => W a.1 ω x - W s ω x) inferInstance]
          (L ∘ X a) :=
        L.continuous.measurable.comp ((comap_measurable _).mono (le_iSup (fun x : EuclideanSpace ℝ (Fin d) =>
          MeasurableSpace.comap (fun ω => W a.1 ω x - W s ω x) inferInstance) a.2) le_rfl)
      have hY : Measurable[compSigma P W r t] (R ∘ Y b) :=
        R.continuous.measurable.comp (backFlow_measurable_anchored b.1.2 b.2)
      have hXY : IndepFun (L ∘ X a) (R ∘ Y b) P := (IndepFun_iff_Indep _ _ P).2
        (indep_of_indep_of_le_right (indep_of_indep_of_le_left h hX.comap_le) hY.comap_le)
      exact hXY.covariance_eq_zero ((hg.hasGaussianLaw_eval (.inl a)).map L).memLp_two
        ((hg.hasGaussianLaw_eval (.inr b)).map R).memLp_two)
  have hi' := (IndepFun_iff_Indep _ _ P).1 hi
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi] at hi'
  have hA : (⨆ a : A, MeasurableSpace.comap (X a) inferInstance) =
      (⨆ u ∈ Icc s r, ⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance) := by
    rw [← iSup_prod' (fun (u : Icc s r) (x : EuclideanSpace ℝ (Fin d)) =>
      MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance)]
    exact iSup_subtype'' (Icc s r) (fun u => ⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance)
  have hB : (⨆ b : B, MeasurableSpace.comap (Y b) inferInstance) =
      (⨆ u ∈ Icc r t, ⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => W u ω x - W r ω x) inferInstance) := by
    rw [← iSup_prod' (fun (u : Icc r t) (x : EuclideanSpace ℝ (Fin d)) =>
      MeasurableSpace.comap (fun ω => W u ω x - W r ω x) inferInstance)]
    exact iSup_subtype'' (Icc r t) (fun u => ⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => W u ω x - W r ω x) inferInstance)
  rw [hA, hB] at hi'
  exact Indep.sup_nullSets (Indep.sup_nullSets hi'.symm).symm

/-- A nonnegative test of adjacent noise bands can be averaged with an independent sample
for the earlier interval, keeping the later interval fixed. -/
theorem backFlow_lintegral_freeze [IsProbabilityMeasure P] (hW : IsCompNoise P W Q)
    {H : Ω × Ω → ℝ≥0∞}
    (hm : @Measurable (Ω × Ω) ℝ≥0∞
      (@MeasurableSpace.prod Ω Ω (compSigma P W r t) (compSigma P W s r)) inferInstance H) :
    ∫⁻ ω, H (ω, ω) ∂P = ∫⁻ ω, ∫⁻ ω', H (ω, ω') ∂P ∂P := by
  refine lintegral_comp_indep_eq (Y := id) (W := id) (backFlow_compSigma_le hW r t)
    measurable_id (measurable_id'' (backFlow_compSigma_le hW s r)) ?_ hm
  simpa only [MeasurableSpace.comap_id] using backFlow_indep_bands (s := s) (r := r) (t := t) hW

end MatrixChaos
