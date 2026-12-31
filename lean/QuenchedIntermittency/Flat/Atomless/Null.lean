module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Bases

/-!
# Products of laws without atoms (Lemma 9.3)

Lemma 9.3 (`sections/07-flat.tex:82-87`): if `ρ₁, …, ρ_N` are atomless Borel probability
measures on `ℝ` and `g : ℝ^N → ℝ` is real-analytic and not identically zero, then
`(ρ₁ ⊗ ⋯ ⊗ ρ_N)({g = 0}) = 0`.  The proof only uses that `g` is Borel, analytic along every
coordinate line, and nonzero at one point.
-/

public section

open MeasureTheory Set Function Filter Topology

namespace QuenchedIntermittency.Flat.Atomless

/-- The zero set of a real-analytic function on `ℝ` that is nonzero at some point is countable
(`N = 1` of Lemma 9.3: the zeros of `g` are isolated). -/
theorem countable_zeros_of_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {q : ℝ}
    (hq : f q ≠ 0) : {s | f s = 0}.Countable := by
  have : DiscreteTopology {s | f s = 0} := by
    rw [discreteTopology_subtype_iff]
    intro z _
    rw [Filter.inf_principal_eq_bot]
    have hnf : ¬ ∃ᶠ x in 𝓝[≠] z, f x = 0 := fun h =>
      hq (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (mem_univ z) h (mem_univ q))
    rw [Filter.not_frequently] at hnf
    filter_upwards [hnf] with x hx using hx
  have := (TopologicalSpace.separableSpace_iff_countable (α := {s | f s = 0})).1 inferInstance
  exact Set.countable_coe_iff.1 this

/-- Lemma 9.3: the zero set of a Borel function on `ℝ^N` which is real-analytic along every
coordinate line and nonzero at some point is null for a product of atomless laws. -/
theorem qiatomless_null {N : ℕ} (ρ : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    (hρ : ∀ i x, ρ i {x} = 0) (g : (Fin N → ℝ) → ℝ) (hg : Measurable g)
    (hline : ∀ (t : Fin N → ℝ) (i : Fin N),
      AnalyticOnNhd ℝ (fun s : ℝ ↦ g (update t i s)) univ)
    (hne : ∃ t, g t ≠ 0) : (Measure.pi ρ) {t | g t = 0} = 0 := by
  rename_i hprob
  revert ρ hprob hρ g hg hline hne
  induction N with
  | zero =>
    intro ρ _ _ g _ _ ⟨t, ht⟩
    have : {t | g t = 0} = ∅ := by
      ext s
      have : s = t := Subsingleton.elim _ _
      simp [this, ht]
    simp [this]
  | succ N ih =>
    intro ρ _ hρ g hg hline ⟨t₀, ht₀⟩
    have key : ∀ x t', (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ)
        (Fin.last N)).symm (x, t') = Fin.snoc t' x := fun x t' => by
      simp [MeasurableEquiv.piFinSuccAbove]
      rfl
    have hih := ih (fun i => ρ i.castSucc) (fun i x => hρ _ x)
      (fun t' => g (Fin.snoc t' (t₀ (Fin.last N)))) (hg.comp ?_)
      (fun t' i => by
        have := hline (Fin.snoc t' (t₀ (Fin.last N))) i.castSucc
        simpa [Fin.snoc_update] using this)
      ⟨Fin.init t₀, by simpa [Fin.snoc_init_self] using ht₀⟩
    swap
    · exact measurable_pi_iff.2 fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using measurable_pi_apply j
    have hS : MeasurableSet ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ)
        (Fin.last N)).symm ⁻¹' {t | g t = 0}) :=
      (MeasurableEquiv.measurable _) (hg (measurableSet_singleton 0))
    have hmp := measurePreserving_piFinSuccAbove ρ (Fin.last N)
    have e1 : {t | g t = 0} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ)
        (Fin.last N)) ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ)
        (Fin.last N)).symm ⁻¹' {t | g t = 0}) := by
      ext t; simp only [mem_ofPred_eq, mem_preimage, MeasurableEquiv.symm_apply_apply]
    simp only [Fin.succAbove_last] at hmp
    rw [e1, hmp.measure_preimage_equiv, Measure.prod_apply_symm hS]
    have hae : ∀ᵐ t' ∂(Measure.pi fun j : Fin N => ρ j.castSucc),
        ρ (Fin.last N) ((fun x => (x, t')) ⁻¹' ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).symm ⁻¹' {t | g t = 0})) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hih] with t' ht'
      have : NullSingletonClass (ρ (Fin.last N)) := ⟨hρ _⟩
      refine measure_mono_null ?_ ((countable_zeros_of_analytic
        (f := fun s => g (Fin.snoc t' s)) ?_ (q := t₀ (Fin.last N)) ht').measure_zero _)
      · intro x hx
        have hx' : g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ)
          (Fin.last N)).symm (x, t')) = 0 := hx
        rwa [key] at hx'
      · simpa [Fin.update_snoc_last] using hline (Fin.snoc t' 0) (Fin.last N)
    rw [lintegral_congr_ae hae]
    simp

/-- Lemma 9.3 for a finite index type `ι` (the same statement as `qiatomless_null`, transported
along `ι ≃ Fin (card ι)`). -/
theorem qiatomless_null_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (hρ : ∀ i x, ρ i {x} = 0) (g : (ι → ℝ) → ℝ)
    (hg : Measurable g)
    (hline : ∀ (t : ι → ℝ) (i : ι), AnalyticOnNhd ℝ (fun s : ℝ ↦ g (update t i s)) univ)
    (hne : ∃ t, g t ≠ 0) : (Measure.pi ρ) {t | g t = 0} = 0 := by
  let eα := Fintype.equivFin ι
  let Ψ := MeasurableEquiv.arrowCongr' eα (MeasurableEquiv.refl ℝ)
  have hΨ : ∀ u, Ψ.symm u = u ∘ eα := fun u => rfl
  have hmp : MeasurePreserving Ψ (Measure.pi ρ) (Measure.pi fun a => ρ (eα.symm a)) :=
    measurePreserving_arrowCongr' (fun i => ρ i) (fun a => ρ (eα.symm a)) eα
      (MeasurableEquiv.refl ℝ) (fun i => by rw [Equiv.symm_apply_apply]; exact MeasurePreserving.id _)
  have e1 : {t | g t = 0} = Ψ ⁻¹' (Ψ.symm ⁻¹' {t | g t = 0}) := by
    ext t; simp only [mem_ofPred_eq, mem_preimage, MeasurableEquiv.symm_apply_apply]
  rw [e1, hmp.measure_preimage_equiv]
  refine qiatomless_null (fun a => ρ (eα.symm a)) (fun a x => hρ _ x) (fun u => g (Ψ.symm u))
    (hg.comp Ψ.symm.measurable) (fun u a => ?_) ?_
  · have := hline (u ∘ eα) (eα.symm a)
    simpa [hΨ, Function.update_comp_equiv] using this
  · obtain ⟨t, ht⟩ := hne
    exact ⟨Ψ t, by simpa using ht⟩

/-- Lemma 9.3 for an infinite product `⨂_{i ∈ ι} ρ_i` (`Measure.infinitePi`): the zero set of a Borel
function that is analytic along every coordinate line, nonzero at some point and depends only on the
coordinates in a finite set `s` is null.  (The finiteness of `s` cannot be dropped: the indicator of
the finitely supported sequences is Borel, constant along every coordinate line, equal to `1` at
`0`, and vanishes almost surely.) -/
theorem qiatomless_null_infinitePi {ι : Type*} [DecidableEq ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (hρ : ∀ i x, ρ i {x} = 0) (g : (ι → ℝ) → ℝ)
    (hg : Measurable g)
    (hline : ∀ (t : ι → ℝ) (i : ι), AnalyticOnNhd ℝ (fun s : ℝ ↦ g (update t i s)) univ)
    (hne : ∃ t, g t ≠ 0) (s : Finset ι)
    (hs : ∀ t t' : ι → ℝ, (∀ i ∈ s, t i = t' i) → g t = g t') :
    (Measure.infinitePi ρ) {t | g t = 0} = 0 := by
  obtain ⟨t₀, ht₀⟩ := hne
  let ext : (s → ℝ) → (ι → ℝ) := fun x i => if h : i ∈ s then x ⟨i, h⟩ else t₀ i
  have hext : Measurable ext := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ s
    · simpa [ext, h] using measurable_pi_apply (⟨i, h⟩ : s)
    · simp [ext, h]
  have e1 : {t | g t = 0} = s.restrict ⁻¹' {x | g (ext x) = 0} := by
    ext t
    simp only [mem_ofPred_eq, mem_preimage]
    rw [hs t (ext (s.restrict t))]
    intro i hi
    simp [ext, hi]
  rw [e1, ← Measure.map_apply (Finset.measurable_restrict s) ((hg.comp hext) (measurableSet_singleton 0)),
    Measure.infinitePi_map_restrict]
  refine qiatomless_null_fintype (fun i : s => ρ i) (fun i x => hρ _ x) (fun x => g (ext x))
    (hg.comp hext) (fun x a => ?_) ⟨fun i => t₀ i, by simpa [ext] using ht₀⟩
  have : ∀ v, ext (update x a v) = update (ext x) a.1 v := fun v => by
    funext i
    by_cases hi : i ∈ s
    · by_cases hia : i = a.1
      · subst hia; simp [ext]
      · have : (⟨i, hi⟩ : s) ≠ a := fun h => hia (congrArg Subtype.val h)
        simp [ext, hi, hia, this]
    · have : i ≠ a.1 := fun h => hi (h ▸ a.2)
      simp [ext, hi, this]
  simpa [this] using hline (ext x) a.1

end QuenchedIntermittency.Flat.Atomless
