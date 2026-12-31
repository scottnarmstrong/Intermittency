module

public import AnomalousScaling.Root.Threshold.Copies
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional moments of the fields with copies

AZ `sections/07-root.tex:185`, last clause: Lemma l.root.calculus(c) for the expansions of the
fields with copies. The copies are first integrated out by conditioning on all the original
shells; then `exists_conditionalRoot` applies.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ} {W : Type*} [MeasurableSpace W]

private theorem copies_ae_fst (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    {p : (ℤ → ShellField d) → Prop} (h : ∀ᵐ ω ∂completedLaw M, p ω) :
    ∀ᵐ x ∂copyLaw M ρ, p x.1 :=
  (measurePreserving_fst (μ := M.P.toMeasure) (ν := ρ)).quasiMeasurePreserving.ae
    (show ∀ᵐ ω ∂M.P.toMeasure, p ω from h)

private theorem copies_condLExp_tower {Ω : Type*} {G G₁ mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (hGG₁ : G ≤ G₁) (hG₁ : G₁ ≤ mΩ) (X : Ω → ℝ≥0∞) :
    μ⁻[μ⁻[X|G₁]|G] =ᵐ[μ] μ⁻[X|G] :=
  ae_eq_condLExp (hGG₁.trans hG₁) _ X (measurable_condLExp _ _ _) fun s hs ↦ by
    rw [setLIntegral_condLExp (hGG₁.trans hG₁) _ _ hs, setLIntegral_condLExp hG₁ _ _ (hGG₁ s hs)]

private theorem copies_condLExp_comp {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {G mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) (hG : G ≤ mΩ')
    {g : Ω' → ℝ≥0∞} (hg : Measurable g) :
    (fun x ↦ ν⁻[g|G] (f x)) =ᵐ[μ] μ⁻[fun x ↦ g (f x)|G.comap f] := by
  refine ae_eq_condLExp ((MeasurableSpace.comap_mono hG).trans hf.measurable.comap_le) _ _
    ((measurable_condLExp _ _ _).comp (comap_measurable f)) fun s hs ↦ ?_
  obtain ⟨t, ht, rfl⟩ := hs
  rw [hf.setLIntegral_comp_preimage (hG t ht) ((measurable_condLExp _ _ _).mono hG le_rfl),
    hf.setLIntegral_comp_preimage (hG t ht) hg, setLIntegral_condLExp hG _ _ ht]

/-- All the original shells are independent of the copies, also after completion. -/
private theorem copies_indep (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ] :
    @Indep _ (MeasurableSpace.comap Prod.fst (completedSigma M))
      (completion (M.P.toMeasure.prod ρ) (MeasurableSpace.comap Prod.snd inferInstance))
      (copySigma M ρ) (copyLaw M ρ) := by
  have h₁ : MeasurableSpace.comap Prod.fst (completedSigma M) ≤ eventuallyMeasurableSpace
      (MeasurableSpace.comap (Prod.fst : (ℤ → ShellField d) × W → ℤ → ShellField d)
        MeasurableSpace.pi) (ae (M.P.toMeasure.prod ρ)) := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : NullMeasurableSet a M.P.toMeasure := ha
    exact ⟨_, ⟨_, measurableSet_toMeasurable M.P.toMeasure a, rfl⟩,
      measurePreserving_fst.quasiMeasurePreserving.preimage_ae_eq ha'.toMeasurable_ae_eq.symm⟩
  have h₂ : completion (M.P.toMeasure.prod ρ) (MeasurableSpace.comap Prod.snd inferInstance) ≤
      eventuallyMeasurableSpace (MeasurableSpace.comap
        (Prod.snd : (ℤ → ShellField d) × W → W) inferInstance) (ae (M.P.toMeasure.prod ρ)) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hs ↦
      ⟨∅, MeasurableSpace.measurableSet_empty _, ae_eq_empty.2 hs⟩)
  refine (@Indep_iff _ _ _ (copySigma M ρ) (copyLaw M ρ)).2 fun s t hs ht ↦ ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, hsa⟩ := h₁ s hs
  obtain ⟨_, ⟨b, hb, rfl⟩, htb⟩ := h₂ t ht
  change (M.P.toMeasure.prod ρ) (s ∩ t) =
    (M.P.toMeasure.prod ρ) s * (M.P.toMeasure.prod ρ) t
  rw [measure_congr (hsa.inter htb), measure_congr hsa, measure_congr htb,
    measurePreserving_fst.measure_preimage ha.nullMeasurableSet,
    measurePreserving_snd.measure_preimage hb.nullMeasurableSet]
  exact Measure.prod_prod a b

/-- **Lemma l.root.calculus(c) for the fields with copies** (`07:185`): the copies are
independent of `𝓕_{≤c_V}`, so the coefficients of the conditional moment are `𝒰_V`-measurable. -/
theorem exists_conditionalCopies [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ) (ρ : Measure W) [IsProbabilityMeasure ρ]
    {ι : Type*} [Countable ι] {Y : (ℤ → ShellField d) × W → ℝ≥0∞}
    (E : CopyExpansion M ρ ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι Y) {r : ℝ} (hr : 1 ≤ r)
    (profile : ℕ → ℝ≥0∞) :
    ∃ E' : Algebra.Expansion (m := copySigma M ρ) ι (copyLaw M ρ)
        (MeasurableSpace.comap Prod.fst (outsideSigma M V))
        (fun x ↦ rootCountExp ν σbar CX δcnt ε₀ h T V cV x.1)
        (fun j x ↦ rootError ν γ σbar V cV s₀ rs j x.1)
        (fun x ↦ @condLExp _ (copySigma M ρ)
          (MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ)) (copyLaw M ρ)
          (fun y ↦ Y y ^ r) x ^ (1 / r)),
      E'.index = E.index ∧
        (∀ i, E'.coeff i =ᵐ[copyLaw M ρ] fun x ↦ @condLExp _ (copySigma M ρ)
          (MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ)) (copyLaw M ρ)
          (fun y ↦ E.coeff i y ^ r) x ^ (1 / r)) ∧
        ∀ q : ℝ, 1 ≤ q → E'.norm CX profile (ENNReal.ofReal q) ≤
          E.norm CX profile (ENNReal.ofReal (max q r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hfst := measurePreserving_copyLaw M ρ
    (measurePreserving_fst (μ := M.P.toMeasure) (ν := ρ))
  have hG₁ : MeasurableSpace.comap Prod.fst (completedSigma M) ≤ copySigma M ρ := by
    rintro _ ⟨t, ht, rfl⟩
    exact NullMeasurableSet.preimage ht measurePreserving_fst.quasiMeasurePreserving
  have hU : completion (M.P.toMeasure.prod ρ) (MeasurableSpace.comap Prod.snd inferInstance) ≤
      copySigma M ρ :=
    sup_le (measurable_snd.comap_le.trans fun _ hs ↦ MeasurableSet.nullMeasurableSet hs)
      (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)
  have hpure : ∀ i, @Measurable _ _ (completedSigma M) _
      ((E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
        (rootError ν γ σbar V cV s₀ rs)) := fun i ↦
    (measurable_pureFactor M hν γ hσ CX δcnt ε₀ h T V hcV s₀ rs (E.index i)).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl
  -- first integrate out the copies: condition on all the original shells
  obtain ⟨E₁, h₁index, h₁coeff, h₁norm⟩ := Algebra.Expansion.exists_conditional
    (m := copySigma M ρ) (μ := copyLaw M ρ)
    (G := MeasurableSpace.comap Prod.fst (completedSigma M))
    (upper := completion (M.P.toMeasure.prod ρ)
      (MeasurableSpace.comap Prod.snd inferInstance))
    (retained := MeasurableSpace.comap Prod.fst (outsideSigma M V))
    (output := MeasurableSpace.comap Prod.fst (outsideSigma M V)) hG₁ hU
    (MeasurableSpace.comap_mono (outsideSigma_le_completedSigma M V)) le_rfl
    ((show copyOutside M ρ V ≤ MeasurableSpace.comap Prod.fst (outsideSigma M V) ⊔
        completion (M.P.toMeasure.prod ρ) (MeasurableSpace.comap Prod.snd inferInstance) from
      (sup_assoc _ _ _).le).trans le_eventuallyMeasurableSpace) (copies_indep M ρ) E
    (fun i ↦ (hpure i).comp (comap_measurable Prod.fst)) hr CX profile
  -- then condition on the original space
  have hfac : ∀ i, ∃ F : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[outsideSigma M V] F ∧ E₁.coeff i = F ∘ Prod.fst := fun i ↦ by
    let := outsideSigma M V
    exact (E₁.measurable_coeff i).exists_eq_measurable_comp
  choose F hF hFE using hfac
  let E₂ : RootExpansion M ν γ σbar CX δcnt ε₀ h T V cV s₀ rs ι (fun ω ↦ ∑' i, F i ω *
      (E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
        (rootError ν γ σbar V cV s₀ rs) ω) :=
    ⟨F, hF, E.index, ae_of_all _ fun _ ↦ le_rfl⟩
  obtain ⟨E₃, h₃index, h₃coeff, h₃norm⟩ :=
    exists_conditionalRoot M hν γ hσ CX δcnt ε₀ h T V hcV s₀ rs E₂ hr profile
  have hS := sigmaLE_le_completedSigma M cV Set.univ
  have htower := fun X ↦ @copies_condLExp_tower _
    (MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ))
    (MeasurableSpace.comap Prod.fst (completedSigma M)) (copySigma M ρ) (copyLaw M ρ) _
    (MeasurableSpace.comap_mono hS) hG₁ X
  have hpull := fun g hg ↦ @copies_condLExp_comp _ _ (copySigma M ρ) (sigmaLE M cV Set.univ)
    (completedSigma M) (copyLaw M ρ) (completedLaw M) _ _ Prod.fst hfst hS g hg
  have hFm : ∀ i, @Measurable _ _ (completedSigma M) _ (F i) := fun i ↦
    (hF i).mono (outsideSigma_le_completedSigma M V) le_rfl
  refine ⟨⟨fun i x ↦ E₃.coeff i x.1,
    fun i ↦ (E₃.measurable_coeff i).comp (comap_measurable Prod.fst), E.index, ?_⟩,
    rfl, fun i ↦ ?_, fun q hq ↦ ?_⟩
  · have hΦ : @Measurable _ _ (completedSigma M) _ fun ω ↦ (∑' i, F i ω *
        (E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
          (rootError ν γ σbar V cV s₀ rs) ω) ^ r := by
      let := completedSigma M
      exact (Measurable.tsum fun i ↦ (hFm i).mul (hpure i)).pow_const r
    have hle : @condLExp _ (copySigma M ρ)
          (MeasurableSpace.comap Prod.fst (completedSigma M)) (copyLaw M ρ) (fun y ↦ Y y ^ r)
        ≤ᵐ[copyLaw M ρ] fun x ↦ (∑' i, F i x.1 *
          (E.index i).eval (rootCountExp ν σbar CX δcnt ε₀ h T V cV)
            (rootError ν γ σbar V cV s₀ rs) x.1) ^ r := by
      filter_upwards [E₁.dominates] with x hx
      refine (ENNReal.rpow_inv_rpow hr0.ne' _).symm.trans_le
        (ENNReal.rpow_le_rpow ?_ hr0.le)
      rw [← one_div]
      refine hx.trans_eq (tsum_congr fun i ↦ ?_)
      rw [h₁index, hFE i]
      rfl
    filter_upwards [htower fun y ↦ Y y ^ r, condLExp_mono
        (mΩ := MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ)) hle, hpull _ hΦ,
      copies_ae_fst M ρ E₃.dominates] with x h1 h2 h3 h4
    refine (ENNReal.rpow_le_rpow ((h1.symm.trans_le h2).trans_eq h3.symm)
      (by positivity)).trans (h4.trans_eq ?_)
    rw [h₃index]
    rfl
  · have hFr : (fun x ↦ F i x.1 ^ r) =ᵐ[copyLaw M ρ]
        @condLExp _ (copySigma M ρ) (MeasurableSpace.comap Prod.fst (completedSigma M))
          (copyLaw M ρ) (fun y ↦ E.coeff i y ^ r) := by
      filter_upwards [h₁coeff i] with x hx
      rw [hFE i, Function.comp_apply] at hx
      rw [hx, one_div, ENNReal.rpow_inv_rpow hr0.ne']
    filter_upwards [copies_ae_fst M ρ (h₃coeff i),
      hpull _ ((hFm i).pow_const r), condLExp_congr_ae
        (mΩ := MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ)) hFr,
      htower fun y ↦ E.coeff i y ^ r] with x h1 h2 h3 h4
    exact h1.trans (congrArg (· ^ (1 / r)) (h2.trans (h3.trans h4)))
  · have hnorm : ∀ (g : (ℤ → ShellField d) → ℝ≥0∞), @Measurable _ _ (completedSigma M) _ g →
        ∀ s, eLpNorm (fun x ↦ g x.1) s (copyLaw M ρ) = eLpNorm g s (completedLaw M) :=
      fun g hg s ↦ eLpNorm_comp_measurePreserving (μ := copyLaw M ρ) (ν := completedLaw M)
        (g := g) (f := Prod.fst) hg.aestronglyMeasurable hfst
    calc _ = E₃.norm CX profile (ENNReal.ofReal q) := tsum_congr fun i ↦
          congrArg₂ (fun (j : PureIndex RootAtom) b ↦ j.profile CX profile * b)
            (congrFun h₃index i).symm (hnorm _ ((E₃.measurable_coeff i).mono
              (outsideSigma_le_completedSigma M V) le_rfl) _)
      _ ≤ E₂.norm CX profile (ENNReal.ofReal (max q r)) := h₃norm q hq
      _ = E₁.norm CX profile (ENNReal.ofReal (max q r)) := tsum_congr fun i ↦
          congrArg₂ (fun (j : PureIndex RootAtom) b ↦ j.profile CX profile * b)
            (congrFun h₁index i).symm
            ((hnorm _ (hFm i) _).symm.trans
              (congrArg (fun g ↦ eLpNorm g (ENNReal.ofReal (max q r)) (copyLaw M ρ)) (hFE i).symm))
      _ ≤ E.norm CX profile (ENNReal.ofReal (max (max q r) r)) :=
          h₁norm _ (hq.trans (le_max_left _ _))
      _ = E.norm CX profile (ENNReal.ofReal (max q r)) := by rw [max_assoc, max_self]

end AnomalousScaling.Root
