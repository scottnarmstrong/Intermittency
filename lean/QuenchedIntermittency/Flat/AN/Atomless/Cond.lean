module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Condexp
public import QuenchedIntermittency.Flat.Atomless.Null
public import IntermittentField.Exponents.Joining.Copy.Kernel

/-! # Conditionally independent atomless weights

Let `W_i` be real random variables on a standard Borel probability space, conditionally independent
given `F` (`iCondIndepFun`), with atomless conditional laws (`condDistrib`).  For a family of Borel
functions `G x : ℝ^I → ℝ` which, for almost every value `x = F ω`, are analytic along coordinate
lines, nonzero at one point and depend on finitely many coordinates, the event `{G (F ω) (W ω) = 0}`
is null (Proposition 3.6(c), `sections/07-flat.tex:98–100`): conditionally on `F` it is the zero set
of a function of finitely many independent atomless weights (`qiatomless_null_infinitePi`). -/

public section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace QuenchedIntermittency.Flat.Atomless

/-- A kernel-level independent family of real variables is almost surely independent under each
kernel measure. -/
theorem ae_iIndepFun {ι Ω₀ Ω : Type*} [Countable ι] {mΩ₀ : MeasurableSpace Ω₀} [MeasurableSpace Ω]
    (κ : Kernel Ω₀ Ω) [IsMarkovKernel κ] (μ : Measure Ω₀) (W : ι → Ω → ℝ)
    (hW : ∀ i, Measurable (W i)) (h : Kernel.iIndepFun W κ μ) : ∀ᵐ a ∂μ, iIndepFun W (κ a) := by
  classical
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul] at h
  let qf : (Σ s : Finset ι, (s → ℚ)) → ι → ℝ := fun p i =>
    if hi : i ∈ p.1 then (p.2 ⟨i, hi⟩ : ℝ) else 0
  have key : ∀ p : (Σ s : Finset ι, (s → ℚ)), ∀ᵐ a ∂μ,
      κ a (⋂ i ∈ p.1, W i ⁻¹' Iic (qf p i)) = ∏ i ∈ p.1, κ a (W i ⁻¹' Iic (qf p i)) :=
    fun p => h p.1 (sets := fun i => Iic (qf p i)) fun i _ => measurableSet_Iic
  filter_upwards [ae_all_iff.2 key] with a ha
  have : IsProbabilityMeasure (κ a) := IsMarkovKernel.isProbabilityMeasure a
  let C : Set (Set ℝ) := ⋃ q : ℚ, {Iic (q : ℝ)}
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (fun i => (hW i).comap_le)
    (fun i => (fun t => W i ⁻¹' t) '' C) (fun i => ?_) (fun i => ?_) ?_
  · exact Real.isPiSystem_Iic_rat.comap (W i)
  · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat,
      MeasurableSpace.comap_generateFrom]
  · simp only [iIndepSets, Kernel.iIndepSets, ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    intro S f hf
    have : ∀ i ∈ S, ∃ q : ℚ, f i = W i ⁻¹' Iic (q : ℝ) := by
      intro i hi
      obtain ⟨t, ht, hft⟩ := hf i hi
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 ht
      exact ⟨q, by rw [← hft, Set.mem_singleton_iff.1 hq]⟩
    choose! q hq using this
    have e : ∀ i ∈ S, f i = W i ⁻¹' Iic (qf ⟨S, fun j => q j⟩ i) := fun i hi => by
      simp [qf, hi, hq i hi]
    have h1 := ha ⟨S, fun j => q j⟩
    rw [Finset.prod_congr rfl fun i hi => by rw [e i hi]]
    rw [show (⋂ i ∈ S, f i) = ⋂ i ∈ S, W i ⁻¹' Iic (qf ⟨S, fun j => q j⟩ i) from
      Set.iInter₂_congr e]
    exact h1

/-- Conditional laws of `X` given `Y` are almost surely the laws of `X` under `condExpKernel`. -/
theorem ae_condDistrib_eq_map {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {γ : Type*} [MeasurableSpace γ] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {Y : Ω → γ} (hX : Measurable X) (hY : Measurable Y) :
    ∀ᵐ ω ∂μ, condDistrib X Y μ (Y ω) =
      (condExpKernel μ (MeasurableSpace.comap Y inferInstance)).map X ω := by
  have h : ∀ q : ℚ, ∀ᵐ ω ∂μ, condDistrib X Y μ (Y ω) (Iic (q : ℝ)) =
      (condExpKernel μ (MeasurableSpace.comap Y inferInstance)).map X ω (Iic (q : ℝ)) :=
    fun q => condDistrib_apply_ae_eq_condExpKernel_map hX hY measurableSet_Iic
  filter_upwards [ae_all_iff.2 h] with ω hω
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq (α := ℝ) ▸
    Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ ?_
  · intro s hs
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hs
    rw [Set.mem_singleton_iff.1 hq]; exact hω q
  · rw [Kernel.map_apply _ hX, Measure.map_apply hX MeasurableSet.univ]; simp

/-- The core of Proposition 3.6(c): conditionally on `F`, the zero set of `G (F ω)` evaluated at the
weights is null when the weights are conditionally independent with atomless conditional laws. -/
theorem null_of_condIndep_atomless {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {I : Type*} [Countable I] [DecidableEq I] {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Ω → Y) (hF : Measurable F) (W : I → Ω → ℝ) (hW : ∀ i, Measurable (W i))
    (hcond : iCondIndepFun (MeasurableSpace.comap F inferInstance) hF.comap_le W P)
    (hatom : ∀ i, ∀ᵐ ω ∂P, NullSingletonClass (condDistrib (W i) F P (F ω)))
    (G : Y → (I → ℝ) → ℝ)
    (hG : ∀ᵐ ω ∂P, Measurable (G (F ω)) ∧
      (∀ (t : I → ℝ) (i : I), AnalyticOnNhd ℝ (fun s : ℝ ↦ G (F ω) (update t i s)) univ) ∧
      (∃ t, G (F ω) t ≠ 0) ∧
      ∃ s : Finset I, ∀ t t' : I → ℝ, (∀ i ∈ s, t i = t' i) → G (F ω) t = G (F ω) t')
    (E : Set Ω) (hE : MeasurableSet E) (hEG : ∀ᵐ ω ∂P, ω ∈ E ↔ G (F ω) (fun i ↦ W i ω) = 0) :
    P E = 0 := by
  have hm := hF.comap_le
  have hmeasF : Measurable[MeasurableSpace.comap F inferInstance] F := comap_measurable F
  have hP : P E = ∫⁻ ω, condExpKernel P (MeasurableSpace.comap F inferInstance) ω E ∂P := by
    have := IntermittentField.excopy_lintegral_kernel P hm (H := E.indicator 1)
      (measurable_one.indicator hE)
    simpa [lintegral_indicator_one hE] using this.symm
  rw [hP]
  refine (lintegral_congr_ae (g := 0) ?_).trans (by simp)
  set κ := condExpKernel P (MeasurableSpace.comap F inferInstance) with hκ
  have hQ : ∀ᵐ q ∂(P ⊗ₘ IntermittentField.excopyKernel P hm), F q.1 = F q.2 ∧
      (q.2 ∈ E ↔ G (F q.2) (fun i ↦ W i q.2) = 0) := by
    refine (IntermittentField.excopy_ae_eq P hm hmeasF).and ?_
    have hsnd : Measure.QuasiMeasurePreserving Prod.snd
        (IntermittentField.excopyLaw P hm) P :=
      ⟨measurable_snd, (IntermittentField.excopy_map_snd P hm).absolutelyContinuous⟩
    exact hsnd.ae hEG
  have hQ' := Measure.ae_ae_of_ae_compProd hQ
  have hind := ae_of_ae_trim hm (ae_iIndepFun κ (P.trim hm) W hW hcond)
  have hmap : ∀ᵐ ω ∂P, ∀ i, condDistrib (W i) F P (F ω) = (κ.map (W i)) ω :=
    ae_all_iff.2 fun i ↦ ae_condDistrib_eq_map P (hW i) hF
  have hat := ae_all_iff.2 hatom
  filter_upwards [hQ', hind, hmap, hat, hG] with ω hω hωind hωmap hωat ⟨hGm, hGl, hGne, s, hs⟩
  rw [IntermittentField.excopyKernel_apply] at hω
  have hprob : IsProbabilityMeasure (κ ω) := IsMarkovKernel.isProbabilityMeasure ω
  have hρ : ∀ i x, (κ ω).map (W i) {x} = 0 := fun i x ↦ by
    have := (hωat i).measure_singleton x (μ := condDistrib (W i) F P (F ω))
    rwa [hωmap i, Kernel.map_apply _ (hW i)] at this
  have hρp : ∀ i, IsProbabilityMeasure ((κ ω).map (W i)) := fun i ↦
    ⟨by rw [Measure.map_apply (hW i) MeasurableSet.univ]; simp⟩
  have hWm : Measurable fun (ω'' : Ω) (i : I) ↦ W i ω'' := Measurable.of_eval hW
  have hmapeq : (κ ω).map (fun ω'' i ↦ W i ω'') = Measure.infinitePi fun i ↦ (κ ω).map (W i) := by
    refine Measure.eq_infinitePi _ fun S t ht ↦ ?_
    rw [Measure.map_apply hWm (MeasurableSet.pi S.countable_toSet fun i _ ↦ ht i)]
    have e : (fun (ω'' : Ω) (i : I) ↦ W i ω'') ⁻¹' (Set.pi (↑S) t) = ⋂ i ∈ S, W i ⁻¹' t i := by
      ext x; simp
    rw [e, hωind.meas_biInter fun i _ ↦ ⟨t i, ht i, rfl⟩]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply (hW i) (ht i)).symm
  have hset : E =ᵐ[κ ω] (fun ω'' i ↦ W i ω'') ⁻¹' {t | G (F ω) t = 0} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hω] with b hb
    rw [hb.2, ← hb.1]
    rfl
  rw [Pi.zero_apply, measure_congr hset, ← Measure.map_apply hWm (s := {t | G (F ω) t = 0}) (hGm (measurableSet_singleton 0)),
    hmapeq]
  exact qiatomless_null_infinitePi _ hρ (G (F ω)) hGm hGl hGne s hs

end QuenchedIntermittency.Flat.Atomless
