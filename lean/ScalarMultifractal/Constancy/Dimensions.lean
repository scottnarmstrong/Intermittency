module

public import AnomalousScaling.Frozen.Defs.cube
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import ScalarMultifractal.Constancy.Classes
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import ScalarMultifractal.One.Blocks.DimMeasurable
import ScalarMultifractal.Typical.Global

/-! # The dimensions of a measure and classes of null sets (Section 10.3)

Source: `sections/10-typical.tex:93`. A lower dimension of `ρ` is at least `t` when `ρ` does not
charge the Borel sets of dimension below `t`, and an upper dimension is at most `t` when `ρ` is
carried by a Borel set of dimension at most `t`. By Lemma 10.3 both conditions say that a set defined
by the local dimensions is null, so that they are measurable in `ρ` and invariant under isometries. -/

public section

open MeasureTheory Set Homogenization MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

/-- A null class of measures on `ℝ^d` which, on the finite measures carried by a bounded set, is
measurable and invariant under the isometries. -/
structure IsAdmissible (I : Measure (Vec d) → Prop) : Prop extends IsNullClass I where
  meas : ∀ {Ω : Type} [MeasurableSpace Ω] {κ : Ω → Measure (Vec d)}, (∀ ω, IsFiniteMeasure (κ ω)) →
    Measurable κ → ∀ {K : Set (Vec d)}, Bornology.IsBounded K → (∀ ω, κ ω Kᶜ = 0) →
      MeasurableSet {ω | I (κ ω)}
  symm : ∀ {ρ : Measure (Vec d)}, IsFiniteMeasure ρ → ∀ {K : Set (Vec d)}, Bornology.IsBounded K →
    ρ Kᶜ = 0 → ∀ φ : Vec d ≃ᵢ Vec d, I ρ → I (ρ.map φ)

/-- The upper dimension of `ρ` for a dimension `D` of sets. -/
private noncomputable abbrev upDim (D : Set (Vec d) → EReal) (ρ : Measure (Vec d)) : EReal :=
  ⨅ (G : Set (Vec d)) (_ : MeasurableSet G) (_ : ρ Gᶜ = 0), D G

/-- The lower dimension of `ρ` for a dimension `D` of sets. -/
private noncomputable abbrev loDim (D : Set (Vec d) → EReal) (ρ : Measure (Vec d)) : EReal :=
  ⨅ (G : Set (Vec d)) (_ : MeasurableSet G) (_ : 0 < ρ G), D G

/-- A null class given by the local dimensions is admissible. -/
private theorem admissible_of {I : Measure (Vec d) → Prop} (hI : IsNullClass I)
    {B : Set (EReal × EReal)} (hB : MeasurableSet B)
    (h : ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → ∀ K, Bornology.IsBounded K → ρ Kᶜ = 0 →
      (I ρ ↔ ρ {x | (lowerLocalDim ρ x, upperLocalDim ρ x) ∈ B} = 0)) : IsAdmissible I where
  toIsNullClass := hI
  meas {Ω _ κ} hf hκ {K} hK h0 := by
    rw [show {ω | I (κ ω)} = {ω | κ ω {x | (lowerLocalDim (κ ω) x, upperLocalDim (κ ω) x) ∈ B} = 0} from
      ext fun ω ↦ h _ (hf ω) K hK (h0 ω)]
    exact (One.Blocks.measurable_measure_section hf hκ
      (One.Blocks.measurable_localDim hf hκ hB)) (measurableSet_singleton 0)
  symm {ρ} _ {K} hK h0 φ hρ := by
    have hφ : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
    have h0' : ρ.map φ (φ '' K)ᶜ = 0 := by
      rwa [hφ.map_apply, preimage_compl, preimage_image_eq _ φ.injective]
    refine (h _ inferInstance _ (φ.isometry.lipschitzWith.isBounded_image hK) h0').2 ?_
    rw [hφ.map_apply]
    refine ((congrArg ρ ?_).trans ((h ρ inferInstance K hK h0).1 hρ))
    ext x
    have hb (r : ℝ) : ρ.map φ (Metric.ball (φ x) r) = ρ (Metric.ball x r) := by
      rw [hφ.map_apply, φ.preimage_ball, φ.symm_apply_apply]
    simp only [mem_preimage, mem_ofPred_eq, lowerLocalDim, upperLocalDim, hb]

/-- The class of the zero measure. -/
theorem isAdmissible_zero : IsAdmissible fun ρ : Measure (Vec d) ↦ ρ = 0 := by
  refine admissible_of (B := univ) ?_ .univ fun ρ _ _ _ _ ↦ by simp
  convert isNullClass_null ({univ} : Set (Set (Vec d))) using 2 with ρ
  simp

private theorem iUnion_mem {D : Set (Vec d) → EReal} (h0 : D ∅ = ⊥)
    (hU : ∀ E : ℕ → Set (Vec d), D (⋃ n, E n) = ⨆ n, D (E n)) (t : EReal) :
    ∅ ∈ {E | D E ≤ t} ∧ ∀ E : ℕ → Set (Vec d), (∀ n, E n ∈ {E | D E ≤ t}) → ⋃ n, E n ∈ {E | D E ≤ t} :=
  ⟨by simp [h0], fun E hE ↦ by simpa [hU] using hE⟩

private theorem hausdorffDim_empty' : hausdorffDim (∅ : Set (Vec d)) = ⊥ := by simp [hausdorffDim]

private theorem packingDim_empty' : packingDim (∅ : Set (Vec d)) = ⊥ := by
  simpa using packingDim_iUnion (fun _ : Empty ↦ (∅ : Set (Vec d)))

/-- Upper dimensions: the class of the measures carried by a Borel set of dimension at most `t`. -/
private theorem upper_class {D : Set (Vec d) → EReal} (h0 : D ∅ = ⊥)
    (hU : ∀ E : ℕ → Set (Vec d), D (⋃ n, E n) = ⨆ n, D (E n))
    {f : Measure (Vec d) → Vec d → EReal} {g : EReal × EReal → EReal} (hg : Measurable g)
    (hfg : ∀ ρ x, f ρ x = g (lowerLocalDim ρ x, upperLocalDim ρ x))
    (hf : ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → Measurable (f ρ)) {t : ℝ}
    (hle : ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → ρ ≠ 0 → ∀ K, Bornology.IsBounded K → ρ Kᶜ = 0 →
      D {x | f ρ x ≤ t} ≤ t ∧
      upDim D ρ = essSup (f ρ) ρ) :
    ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧ ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → ρ ≠ 0 →
      ∀ K, Bornology.IsBounded K → ρ Kᶜ = 0 →
        (I ρ ↔ upDim D ρ ≤ t) := by
  have hS := iUnion_mem h0 hU t
  have key (ρ : Measure (Vec d)) (hρ : IsFiniteMeasure ρ) (hne : ρ ≠ 0) (K : Set (Vec d))
      (hK : Bornology.IsBounded K) (hK0 : ρ Kᶜ = 0) :
      ((∃ E ∈ {E | D E ≤ t}, MeasurableSet E ∧ ρ Eᶜ = 0) ↔
        upDim D ρ ≤ t) ∧
      ((∃ E ∈ {E | D E ≤ t}, MeasurableSet E ∧ ρ Eᶜ = 0) ↔ ρ {x | f ρ x ≤ t}ᶜ = 0) := by
    obtain ⟨h₁, h₂⟩ := hle ρ hρ hne K hK hK0
    have ha : (∃ E ∈ {E | D E ≤ t}, MeasurableSet E ∧ ρ Eᶜ = 0) →
        upDim D ρ ≤ t := fun ⟨E, hE, hm, hE0⟩ ↦
      (iInf₂_le_of_le E hm (iInf_le_of_le hE0 le_rfl)).trans hE
    have hb : upDim D ρ ≤ t →
        ρ {x | f ρ x ≤ t}ᶜ = 0 := fun h ↦ by
      rw [h₂] at h
      exact (ae_le_essSup (f := f ρ)).mono fun x hx ↦ hx.trans h
    have hc : ρ {x | f ρ x ≤ t}ᶜ = 0 → ∃ E ∈ {E | D E ≤ t}, MeasurableSet E ∧ ρ Eᶜ = 0 :=
      fun h ↦ ⟨_, h₁, hf ρ hρ measurableSet_Iic, h⟩
    exact ⟨⟨ha, hc ∘ hb⟩, ⟨hb ∘ ha, hc⟩⟩
  refine ⟨_, admissible_of (isNullClass_full hS.1 hS.2) (B := {z | g z ≤ t}ᶜ)
    (hg measurableSet_Iic).compl fun ρ hρ K hK hK0 ↦ ?_, fun ρ hρ hne K hK hK0 ↦ (key ρ hρ hne K hK hK0).1⟩
  by_cases hne : ρ = 0
  · subst hne
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨∅, hS.1, .empty, rfl⟩⟩
  · rw [(key ρ hρ hne K hK hK0).2]
    simp only [compl_ofPred, hfg, mem_ofPred_eq]

/-- Lower dimensions: the class of the measures not charging the Borel sets of dimension below `t`. -/
private theorem lower_class {D : Set (Vec d) → EReal}
    {f : Measure (Vec d) → Vec d → EReal} {g : EReal × EReal → EReal} (hg : Measurable g)
    (hfg : ∀ ρ x, f ρ x = g (lowerLocalDim ρ x, upperLocalDim ρ x)) (t : ℝ)
    (hle : ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → ρ ≠ 0 → ∀ K, Bornology.IsBounded K → ρ Kᶜ = 0 →
      loDim D ρ = essInf (f ρ) ρ) :
    ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧ ∀ ρ : Measure (Vec d), IsFiniteMeasure ρ → ρ ≠ 0 →
      ∀ K, Bornology.IsBounded K → ρ Kᶜ = 0 →
        (I ρ ↔ t ≤ loDim D ρ) := by
  have ha (ρ : Measure (Vec d)) : (∀ E ∈ {E | D E < t}, MeasurableSet E → ρ E = 0) ↔
      t ≤ loDim D ρ := by
    simp only [le_iInf_iff, mem_ofPred_eq]
    exact forall_congr' fun E ↦ ⟨fun h hm hp ↦ not_lt.1 fun hlt ↦ hp.ne' (h hlt hm),
      fun h hlt hm ↦ by_contra fun hne ↦ hlt.not_ge (h hm (pos_iff_ne_zero.2 hne))⟩
  refine ⟨_, admissible_of (isNullClass_null {E | D E < t}) (B := {z | g z < t})
    (hg measurableSet_Iio) fun ρ hρ K hK hK0 ↦ ?_, fun ρ _ _ _ _ _ ↦ ha ρ⟩
  by_cases hne : ρ = 0
  · simp [hne]
  rw [ha, hle ρ hρ hne K hK hK0]
  simp only [mem_ofPred_eq, ← hfg]
  constructor
  · intro h
    have := (ae_essInf_le (μ := ρ) (f := f ρ)).mono fun x hx ↦ h.trans hx
    simpa only [ae_iff, not_le] using this
  · intro h
    refine le_essInf_of_ae_le _ ?_
    simpa only [Filter.EventuallyLE, ae_iff, not_le] using h

private theorem measurable_dims (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] :
    Measurable (lowerLocalDim ρ) ∧ Measurable (upperLocalDim ρ) := by
  have h := (One.Blocks.measurable_localDim (κ := fun _ : Unit ↦ ρ) (fun _ ↦ inferInstance)
    measurable_const).comp (measurable_prodMk_left (x := ()))
  exact ⟨h.fst, h.snd⟩

/-- `t ≤ dim_H ρ` is an admissible condition. -/
theorem exists_class_lowerDimH (t : ℝ) : ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧
    ∀ (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (K : Set (Vec d)), Bornology.IsBounded K →
      ρ Kᶜ = 0 → (I ρ ↔ t ≤ lowerDimH ρ hρ) := by
  obtain ⟨I, hI, h⟩ := lower_class (D := hausdorffDim) (f := lowerLocalDim) measurable_fst
    (fun _ _ ↦ rfl) t fun ρ _ hne K hK h0 ↦ (localDim_globalDims d ρ hne K hK h0).2.2.1
  exact ⟨I, hI, fun ρ _ hρ ↦ h ρ inferInstance hρ⟩

/-- `t ≤ dim_P ρ` is an admissible condition. -/
theorem exists_class_lowerDimP (t : ℝ) : ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧
    ∀ (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (K : Set (Vec d)), Bornology.IsBounded K →
      ρ Kᶜ = 0 → (I ρ ↔ t ≤ lowerDimP ρ hρ) := by
  obtain ⟨I, hI, h⟩ := lower_class (D := packingDim) (f := upperLocalDim) measurable_snd
    (fun _ _ ↦ rfl) t fun ρ _ hne K hK h0 ↦ (localDim_globalDims d ρ hne K hK h0).2.2.2.2.1
  exact ⟨I, hI, fun ρ _ hρ ↦ h ρ inferInstance hρ⟩

/-- `dim_H^* ρ ≤ t` is an admissible condition. -/
theorem exists_class_upperDimH (t : ℝ) : ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧
    ∀ (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (K : Set (Vec d)), Bornology.IsBounded K →
      ρ Kᶜ = 0 → (I ρ ↔ upperDimH ρ hρ ≤ t) := by
  obtain ⟨I, hI, h⟩ := upper_class (D := hausdorffDim) (f := lowerLocalDim) (t := t)
    hausdorffDim_empty' hausdorffDim_iUnion measurable_fst (fun _ _ ↦ rfl)
    (fun ρ _ ↦ (measurable_dims ρ).1) fun ρ _ hne K hK h0 ↦
      have h := localDim_globalDims d ρ hne K hK h0
      ⟨(h.1 t).1, h.2.2.2.1⟩
  exact ⟨I, hI, fun ρ _ hρ ↦ h ρ inferInstance hρ⟩

/-- `dim_P^* ρ ≤ t` is an admissible condition. -/
theorem exists_class_upperDimP (t : ℝ) : ∃ I : Measure (Vec d) → Prop, IsAdmissible I ∧
    ∀ (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (K : Set (Vec d)), Bornology.IsBounded K →
      ρ Kᶜ = 0 → (I ρ ↔ upperDimP ρ hρ ≤ t) := by
  obtain ⟨I, hI, h⟩ := upper_class (D := packingDim) (f := upperLocalDim) (t := t)
    packingDim_empty' packingDim_iUnion measurable_snd (fun _ _ ↦ rfl)
    (fun ρ _ ↦ (measurable_dims ρ).2) fun ρ _ hne K hK h0 ↦
      have h := localDim_globalDims d ρ hne K hK h0
      ⟨(h.1 t).2, h.2.2.2.2.2⟩
  exact ⟨I, hI, fun ρ _ hρ ↦ h ρ inferInstance hρ⟩

end ScalarMultifractal.Constancy
