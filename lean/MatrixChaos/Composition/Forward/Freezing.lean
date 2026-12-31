module

public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Instance.Independence
import MatrixChaos.Common.Law.NullSets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Independent time bands of the composition noise

The whole future band is independent of the past band, since the increments
are jointly Gaussian and each future increment is independent of the past.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MatrixChaos

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The two completed noise bands on opposite sides of a splitting time are independent. -/
theorem IsCompNoise.indep_compSigma_bands (hW : IsCompNoise P W Q) (r s t : ℝ≥0) :
    Indep (compSigma P W s t) (compSigma P W r s) P := by
  let I := Icc s t × Space d × Fin d
  let J := Icc r s × Space d × Fin d
  let X (i : I) (ω : Ω) : ℝ := (W i.1 ω i.2.1 - W s ω i.2.1) i.2.2
  let Y (j : J) (ω : Ω) : ℝ := (W j.1 ω j.2.1 - W r ω j.2.1) j.2.2
  let idx : I ⊕ J → ℝ≥0 × ℝ≥0 × Space d :=
    Sum.elim (fun i => (s, i.1, i.2.1)) (fun j => (r, j.1, j.2.1))
  let coord (i : Fin d) : Space d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    refine ((hW.gaussian_increment.comp_right idx).comp_left
      (fun p => coord (Sum.elim (fun i : I => i.2.2) (fun j : J => j.2.2) p))).congr ?_
    intro p
    cases p <;> exact .of_forall fun _ => rfl
  have hx (i : I) := (hg.hasGaussianLaw_eval (.inl i)).memLp_two
  have hy (j : J) := (hg.hasGaussianLaw_eval (.inr j)).memLp_two
  have hc (i : I) (j : J) : cov[X i, Y j; P] = 0 := by
    have hi := hW.indep_compSigma_of_disjoint (a := s) (b := i.1) (s := r) (t := s) i.1.2.1
      (Or.inr le_rfl)
    have hX : Measurable[⨆ x, MeasurableSpace.comap (fun ω => W i.1 ω x - W s ω x)
        inferInstance] (X i) :=
      (coord i.2.2).continuous.measurable.comp
        ((comap_measurable _).mono (le_iSup (fun x =>
          MeasurableSpace.comap (fun ω => W i.1 ω x - W s ω x) inferInstance) i.2.1) le_rfl)
    have hY : Measurable[compSigma P W r s] (Y j) := by
      change Measurable[compSigma P W r s]
        (coord j.2.2 ∘ fun ω => W j.1 ω j.2.1 - W r ω j.2.1)
      refine (coord j.2.2).continuous.measurable.comp ((comap_measurable _).mono ?_ le_rfl)
      exact le_sup_of_le_left (le_iSup_of_le (↑j.1) (le_iSup_of_le j.1.2 (le_iSup (fun x =>
        MeasurableSpace.comap (fun ω => W j.1 ω x - W r ω x) inferInstance) j.2.1)))
    exact ((IndepFun_iff_Indep _ _ P).2 (indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hi hX.comap_le) hY.comap_le)).covariance_eq_zero (hx i) (hy j)
  have hind := hg.indepFun_of_covariance_eq_zero
    (fun i => (hx i).aemeasurable) (fun j => (hy j).aemeasurable) hc
  have hm (a b : ℝ≥0) : Measurable (fun (f : Icc a b × Space d × Fin d → ℝ)
      (u : Icc a b) (x : Space d) => WithLp.toLp 2 (fun i => f (u, x, i))) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he := hind.comp (hm s t) (hm r s)
  have hbands : Indep
      (MeasurableSpace.comap (fun ω (u : Icc s t) (x : Space d) => W u ω x - W s ω x) inferInstance)
      (MeasurableSpace.comap (fun ω (u : Icc r s) (x : Space d) => W u ω x - W r ω x) inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).1 he
  simp only [MeasurableSpace.comap_process_pi] at hbands
  rw [iSup_subtype'' (Icc s t) (fun u => ⨆ x,
    MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance),
    iSup_subtype'' (Icc r s) (fun u => ⨆ x,
    MeasurableSpace.comap (fun ω => W u ω x - W r ω x) inferInstance)] at hbands
  exact Indep.sup_nullSets (mΩ := mΩ) (Indep.sup_nullSets (mΩ := mΩ) hbands.symm).symm

variable {𝓕 : ℝ≥0 → MeasurableSpace Ω} {r Λ t : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {π : List ℝ≥0}

/-- Euler evaluation is jointly measurable for the noise filtration at the end of its band. -/
theorem IsFlowDriver.measurable_flowEuler_band (h : IsFlowDriver P 𝓕 r Λ V)
    (ht : t ≤ Λ) (hπ : ∀ u ∈ π, u ∈ Icc r t) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (.prod (𝓕 t) inferInstance) _
      (fun p => flowEuler V b π p.1 p.2) := by
  refine measurable_flowEuler (m := 𝓕 t) (fun u ω => (h.smooth u ω).continuous) ?_
  rintro ⟨a, a'⟩ hp y
  obtain ⟨ha, ha'⟩ := List.of_mem_zip hp
  have H (u : ℝ≥0) (hu : u ∈ Icc r t) :
      Measurable[𝓕 t] (fun ω => V u ω y - V r ω y) :=
    (h.adapted u y hu.1 (hu.2.trans ht)).mono (h.mono u t hu.1 hu.2) le_rfl
  simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using
    (H a' (hπ _ (List.mem_of_mem_tail ha'))).sub (H a (hπ _ ha))

/-- The spatial derivative has the same joint band measurability. -/
theorem IsFlowDriver.measurable_fderiv_flowEuler_band (h : IsFlowDriver P 𝓕 r Λ V)
    (ht : t ≤ Λ) (hπ : ∀ u ∈ π, u ∈ Icc r t) :
    @Measurable (Ω × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (.prod (𝓕 t) inferInstance) _
      (fun p => fderiv ℝ (flowEuler V b π p.1) p.2) := by
  let : MeasurableSpace Ω := 𝓕 t
  have hm := h.measurable_flowEuler_band (b := b) ht hπ
  exact (measurable_fderiv_comp (Ω := Ω × EuclideanSpace ℝ (Fin d))
    (f := fun p => flowEuler V b π p.1)
    (fun p => contDiff_flowEuler (fun u ω => (h.smooth u ω).of_le (by norm_num)) π p.1)
    (fun z => (hm.comp (measurable_fst.prodMk measurable_const) :
      Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π p.1 z)).stronglyMeasurable)
    measurable_snd).measurable

end MatrixChaos
