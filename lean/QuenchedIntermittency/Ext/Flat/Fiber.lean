module

public import QuenchedIntermittency.Ext.Flat.GaussianSupport
public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import QuenchedIntermittency.Flat.AN.Gaussian.Add
import QuenchedIntermittency.Flat.AN.Gaussian.Law
import QuenchedIntermittency.Flat.Analytic.Real.Continuous
import QuenchedIntermittency.Flat.Analytic.Real.Line
import QuenchedIntermittency.Gauss.Null.Null
import Mathlib.MeasureTheory.Measure.Prod

/-! # The conditional Gaussian zero-set principle

An analytic test constant on divergence classes has an analytic restriction
to each line of the quotient. On each translate of a projected Gaussian law,
the zero set has measure zero when the translated support contains a nonzero
witness (`07-flat.tex:154`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The scalar test on the quotient, defined from its values on representatives. -/
private noncomputable def qiflat_liftTest (f : SkewC2 d → ℝ)
    (hf : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b) :
    DivergenceQuotient d → ℝ :=
  Quotient.lift f fun a b hab ↦ hf a b (Quotient.sound hab)

private theorem qiflat_liftTest_mk (f : SkewC2 d → ℝ)
    (hf : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b)
    (b : SkewC2 d) : qiflat_liftTest f hf ((divergenceKernel d).mkQL b) = f b := by
  unfold qiflat_liftTest
  rfl

private theorem qiflat_liftTest_continuous {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b) :
    Continuous (qiflat_liftTest f hinv) := by
  apply (divergenceKernel d).isQuotientMap_mkQL.continuous_iff.2
  change Continuous (fun x ↦ qiflat_liftTest f hinv ((divergenceKernel d).mkQL x))
  simp only [qiflat_liftTest_mk]
  exact qianalytic_continuous hf

/-- On each translate of a centred Gaussian law on the divergence quotient,
a divergence-invariant analytic test with a nonzero support witness is nonzero
almost surely. The same quantifier over the shifts can be integrated against
any independent remainder law. -/
theorem qiflat_gaussian_fibre_ae_ne_zero (μ : Measure (DivergenceQuotient d))
    [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b)
    (r b : SkewC2 d) (hb : (divergenceKernel d).mkQL b ∈ μ.support)
    (hfb : f (b + r) ≠ 0) :
    ∀ᵐ a ∂μ, ∀ h : SkewC2 d, (divergenceKernel d).mkQL h = a → f (h + r) ≠ 0 := by
  let π := (divergenceKernel d).mkQL
  let F := qiflat_liftTest f hinv
  have hFm (x : SkewC2 d) : F (π x) = f x := qiflat_liftTest_mk f hinv x
  have hFc := qiflat_liftTest_continuous hf hinv
  have hFr : Continuous (fun a ↦ F (a + π r)) := hFc.comp (continuous_id.add continuous_const)
  have hlin (x v : DivergenceQuotient d) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ F (x + t • v + π r)) univ := by
    obtain ⟨x, rfl⟩ := (divergenceKernel d).mkQ_surjective x
    obtain ⟨v, rfl⟩ := (divergenceKernel d).mkQ_surjective v
    have H (t : ℝ) : F (π x + t • π v + π r) = f (x + r + t • v) := by
      rw [← π.map_smul, ← π.map_add, ← π.map_add, hFm, add_right_comm]
    change AnalyticOnNhd ℝ (fun t : ℝ ↦ F (π x + t • π v + π r)) univ
    simp only [H]
    exact qianalytic_line hf (x + r) v
  have hne : F (π b + π r) ≠ 0 := by
    rwa [← π.map_add, hFm]
  have hnull := Gauss.qigaussB_null μ hμ _ hFr hlin (π b) hb hne
  have hae : ∀ᵐ a ∂μ, F (a + π r) ≠ 0 := ae_iff.2 (by
    simpa only [not_not] using hnull)
  filter_upwards [hae] with a ha h hh
  change π h = a at hh
  rwa [← hh, ← π.map_add, hFm] at ha

/-- The probability of a zero for the sum of independent components equals the
remainder probability of a translate on which the test vanishes on the
entire projected Gaussian support. -/
private theorem qiflat_gaussian_prod_zero_measure (μ : Measure (DivergenceQuotient d))
    [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) (ρ : Measure (SkewC2 d)) [SFinite ρ]
    {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b) :
    μ.prod ρ {p | qiflat_liftTest f hinv (p.1 + (divergenceKernel d).mkQL p.2) = 0} =
      ρ {r | ∀ b : SkewC2 d, (divergenceKernel d).mkQL b ∈ μ.support → f (b + r) = 0} := by
  classical
  have : SecondCountableTopology (DivergenceQuotient d) :=
    (divergenceKernel d).isOpenQuotientMap_mkQL.secondCountableTopology
  let π := (divergenceKernel d).mkQL
  let F := qiflat_liftTest f hinv
  let S := {r | ∀ b : SkewC2 d, π b ∈ μ.support → f (b + r) = 0}
  have hFm (x : SkewC2 d) : F (π x) = f x := qiflat_liftTest_mk f hinv x
  have hc : Continuous (fun p : DivergenceQuotient d × SkewC2 d ↦ F (p.1 + π p.2)) :=
    (qiflat_liftTest_continuous hf hinv).comp (continuous_fst.add (π.continuous.comp continuous_snd))
  have hm : MeasurableSet {p : DivergenceQuotient d × SkewC2 d | F (p.1 + π p.2) = 0} :=
    (isClosed_eq hc continuous_const).measurableSet
  have hSm : MeasurableSet S := by
    change MeasurableSet {r | ∀ b : SkewC2 d, π b ∈ μ.support → f (b + r) = 0}
    apply IsClosed.measurableSet
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((qianalytic_continuous hf).comp (continuous_const.add continuous_id)) continuous_const
  have hsec (r : SkewC2 d) : μ {a | F (a + π r) = 0} = S.indicator (fun _ ↦ 1) r := by
    by_cases hr : r ∈ S
    · rw [indicator_of_mem hr]
      apply (mem_ae_iff_prob_eq_one ((isClosed_eq
        ((qiflat_liftTest_continuous hf hinv).comp (continuous_id.add continuous_const))
        continuous_const).measurableSet)).1
      have hfull : ∀ᵐ a ∂μ, a ∈ μ.support := Measure.support_mem_ae
      filter_upwards [hfull] with a ha
      obtain ⟨b, rfl⟩ := (divergenceKernel d).mkQ_surjective a
      change F (π b + π r) = 0
      rw [← π.map_add, hFm]
      exact hr b ha
    · rw [indicator_of_notMem hr]
      obtain ⟨b, hb, hfb⟩ : ∃ b : SkewC2 d, π b ∈ μ.support ∧ f (b + r) ≠ 0 := by
        by_contra! h
        exact hr h
      have hae : ∀ᵐ a ∂μ, F (a + π r) ≠ 0 := by
        filter_upwards [qiflat_gaussian_fibre_ae_ne_zero μ hμ hf hinv r b hb hfb] with a ha
        obtain ⟨h, rfl⟩ := (divergenceKernel d).mkQ_surjective a
        change F (π h + π r) ≠ 0
        rw [← π.map_add, hFm]
        exact ha h rfl
      simpa only [not_not] using ae_iff.1 hae
  change μ.prod ρ {p | F (p.1 + π p.2) = 0} = ρ S
  rw [Measure.prod_apply_symm hm, ← lintegral_indicator_one hSm]
  exact lintegral_congr hsec

/-- For a realization of a Gaussian component and its independent remainder,
the probability that an analytic test of the finite top-shell sum is zero
is the remainder probability of the fibres where the test vanishes on the
entire translated projected support. -/
theorem qiflat_gaussian_component_topShell_zero_measure
    (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG) (M Mg : ABKModel d)
    (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {j g r : Ω → ℤ → ShellField d}
    (hj : Measurable j) (hg : Measurable g) (hr : Measurable r)
    (hjl : P.map j = M.P.toMeasure) (hgl : P.map g = Mg.P.toMeasure)
    (hsum : ∀ ω k x, (j ω k).val.1 x = (g ω k).val.1 x + (r ω k).val.1 x)
    (hindep : IndepFun g r P)
    (hG : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    {L : ℕ} (hL : 0 < L) {f : SkewC2 d → ℝ} (hf : IsRealAnalytic f)
    (hinv : ∀ a b, (divergenceKernel d).mkQL a = (divergenceKernel d).mkQL b → f a = f b) :
    let π := (divergenceKernel d).mkQL
    let μ := Mg.P.toMeasure.map (fun ω ↦ π (topShellSum L ω))
    M.P.toMeasure {ω | f (topShellSum L ω) = 0} =
      (P.map (topShellSum L ∘ r)) {s | ∀ b : SkewC2 d, π b ∈ μ.support → f (b + s) = 0} := by
  intro π μ
  let G := fun ω ↦ π (topShellSum L (g ω))
  let R := topShellSum L ∘ r
  let ρ := P.map R
  let F := qiflat_liftTest f hinv
  let A := {p : DivergenceQuotient d × SkewC2 d | F (p.1 + π p.2) = 0}
  have hK := qibanach_measurable_topShellSum (d := d) L
  have hc : Continuous (fun p : DivergenceQuotient d × SkewC2 d ↦ F (p.1 + π p.2)) :=
    (qiflat_liftTest_continuous hf hinv).comp (continuous_fst.add (π.continuous.comp continuous_snd))
  have hAm : MeasurableSet A := (isClosed_eq hc continuous_const).measurableSet
  have hB : MeasurableSet {w : ℤ → ShellField d | f (topShellSum L w) = 0} :=
    measurableSet_eq_fun ((qianalytic_continuous hf).measurable.comp hK) measurable_const
  have hGm : Measurable G := π.continuous.measurable.comp (hK.comp hg)
  have hRm : Measurable R := hK.comp hr
  have hμ : P.map G = μ := by
    change P.map ((π ∘ topShellSum L) ∘ g) = _
    rw [← Measure.map_map (π.continuous.measurable.comp hK) hg, hgl]
    rfl
  have hprobG : IsProbabilityMeasure (P.map G) := inferInstance
  have hprobR : IsProbabilityMeasure ρ := inferInstance
  have hprod : P.map (fun ω ↦ (G ω, R ω)) = μ.prod ρ := by
    rw [← hμ]
    exact (indepFun_iff_map_prod_eq_prod_map_map' hGm.aemeasurable hRm.aemeasurable
      (IsFiniteMeasure.toSigmaFinite (P.map G)) (IsFiniteMeasure.toSigmaFinite ρ)).1
      (hindep.comp (π.continuous.measurable.comp hK) hK)
  have hKadd (ω : Ω) : topShellSum L (j ω) = topShellSum L (g ω) + R ω := by
    simp only [R, Function.comp_apply, qianG_topShellSum_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ qianG_restrictShell_add _ _ _ (hsum ω (-(i : ℤ)))
  have he : j ⁻¹' {w | f (topShellSum L w) = 0} = (fun ω ↦ (G ω, R ω)) ⁻¹' A := by
    ext ω
    change f (topShellSum L (j ω)) = 0 ↔ F (G ω + π (R ω)) = 0
    rw [hKadd]
    change f (topShellSum L (g ω) + R ω) = 0 ↔ F (π (topShellSum L (g ω)) + π (R ω)) = 0
    rw [← π.map_add]
    have hFm (x : SkewC2 d) : F (π x) = f x := qiflat_liftTest_mk f hinv x
    rw [hFm]
  obtain ⟨hgauss, hmean, _⟩ := qiflat_projected_topShell_gaussian hd γ cG hcG Mg hMg hRg hG hL
  let : IsGaussian μ := hgauss
  rw [← hjl, Measure.map_apply hj hB, he, ← Measure.map_apply (hGm.prodMk hRm) hAm, hprod]
  exact qiflat_gaussian_prod_zero_measure μ hmean ρ hf hinv

end QuenchedIntermittency.Flat
