module

public import IntermittentField.Exponents.Joining.Copy.Kernel
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.Probability.Independence.Integration

/-! # The conditional copy under a change of measure

Section 11, Step 6g (`12-order.tex:370`) and Step 6h (5) (`12-order.tex:400`), abstractly. Let `m` be a
sub-σ-algebra and `excopyLaw P hm` the law of `(ω', ω)`, where `ω` is the conditional copy of `ω'` given `m`.
If `Q = D P` with an `m`-measurable density `D`, then the law of the copy under `Q` is `D(ω')` times the law
under `P` (`excopyLaw_withDensity`), and the conditional expectations under `P` and `Q` given a σ-algebra
which contains `m` agree (`condLExp_withDensity_ae_eq`).

If `m ≤ U`, then `E[f(ω) | σ(ω') ∨ U(ω)] = E[f | U](ω)` (`excopy_lintegral_mul_condLExp`), and a
σ-algebra `V` independent of `U` remains independent, with its own law, of `σ(ω') ∨ U(ω)`
(`excopy_setLIntegral_freeze`). The σ-algebras `U` and `V` may contain null sets of `P`.
-/

public section

open MeasureTheory ProbabilityTheory IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

/-- Under a density which is measurable for `g`, the conditional expectation given `g` does not
change. -/
theorem condLExp_withDensity_ae_eq {Ω : Type*} {g : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hg : g ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {D : Ω → ℝ≥0∞} (hD : Measurable[g] D)
    [IsFiniteMeasure (P.withDensity D)] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    condLExp g (P.withDensity D) f =ᵐ[P.withDensity D] condLExp g P f := by
  have hD' : Measurable D := hD.mono hg le_rfl
  refine (ae_eq_condLExp hg (P.withDensity D) f (measurable_condLExp g P f) fun s hs ↦ ?_).symm
  have hDs : Measurable[g] (s.indicator D) := hD.indicator hs
  have key {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) :
      ∫⁻ ω in s, F ω ∂P.withDensity D = ∫⁻ ω, s.indicator D ω * F ω ∂P := by
    rw [← lintegral_indicator (hg _ hs), lintegral_withDensity_eq_lintegral_mul₀ hD'.aemeasurable
      (hF.indicator (hg _ hs))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : ω ∈ s <;> simp [h]
  rw [key hf, key (measurable_condLExp' g P f).aemeasurable,
    ← lintegral_condLExp hg P (fun ω ↦ s.indicator D ω * f ω)]
  exact lintegral_congr_ae
    (AnomalousScaling.Weighted.wtCondLExp_mul_of_measurable hg hDs hf).symm

variable {Ω : Type*} {m U V N : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- A factor measurable for `m` passes from one coordinate of the copy to the other. -/
theorem excopy_lintegral_kernel_mul (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {S k : Ω → ℝ≥0∞} (hS : Measurable S) (hk : Measurable[m] k) :
    ∫⁻ ω, k ω * ∫⁻ y, S y ∂condExpKernel P m ω ∂P = ∫⁻ ω, k ω * S ω ∂P := by
  have hk' : Measurable k := hk.mono hm le_rfl
  rw [← excopy_lintegral_prod P hm hk' hS]
  calc ∫⁻ q, k q.1 * S q.2 ∂excopyLaw P hm = ∫⁻ q, k q.2 * S q.2 ∂excopyLaw P hm :=
        lintegral_congr_ae ((excopy_ae_eq P hm hk).mono fun q h ↦ by simp only [h])
    _ = ∫⁻ ω, k ω * S ω ∂(excopyLaw P hm).map Prod.snd :=
        (lintegral_map (f := fun ω ↦ k ω * S ω) (hk'.mul hS) measurable_snd).symm
    _ = _ := by rw [excopy_map_snd]

/-- The copy is exchangeable. -/
theorem excopyLaw_map_swap (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) :
    (excopyLaw P hm).map Prod.swap = excopyLaw P hm := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have h {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) : excopyLaw P hm (A ×ˢ B) =
      ∫⁻ ω, (∫⁻ y, A.indicator 1 y ∂condExpKernel P m ω) *
        ∫⁻ y, B.indicator 1 y ∂condExpKernel P m ω ∂P := by
    have hA1 : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hA
    have hB1 : Measurable (B.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hB
    have h1 := excopy_lintegral_kernel_mul P hm hA1 (hB1.lintegral_kernel (κ := condExpKernel P m))
    simp only [mul_comm (∫⁻ y, A.indicator 1 y ∂condExpKernel P m _)]
    rw [h1]
    simp only [mul_comm (∫⁻ y, B.indicator 1 y ∂condExpKernel P m _)]
    rw [← excopy_lintegral_prod P hm hA1 hB1, ← lintegral_indicator_one (hA.prod hB)]
    refine lintegral_congr fun q ↦ ?_
    by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;> simp [Set.indicator, h1, h2]
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod, h hB hA, h hA hB]
  exact lintegral_congr fun ω ↦ mul_comm _ _

/-- **The copy under the tilt.** If the density `D` is measurable for `m`, the law of the copy under
`D P` is the density `D(ω')` times the law of the copy under `P`. -/
theorem excopyLaw_withDensity (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) {D : Ω → ℝ≥0∞}
    (hD : Measurable[m] D) [IsProbabilityMeasure (P.withDensity D)] :
    excopyLaw (P.withDensity D) hm = (excopyLaw P hm).withDensity fun q ↦ D q.1 := by
  have hD' : Measurable D := hD.mono hm le_rfl
  set Q := P.withDensity D with hQ
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hA1 : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hA
  have hB1 : Measurable (B.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hB
  have hK (R : Measure Ω) [IsFiniteMeasure R] :
      Measurable[m] fun ω ↦ ∫⁻ y, B.indicator 1 y ∂condExpKernel R m ω := hB1.lintegral_kernel
  have hae : (fun ω ↦ ∫⁻ y, B.indicator 1 y ∂condExpKernel Q m ω) =ᵐ[Q]
      fun ω ↦ ∫⁻ y, B.indicator 1 y ∂condExpKernel P m ω := by
    have h1 (s : Set Ω) (hs : MeasurableSet[m] s) :
        ∫⁻ ω in s, ∫⁻ y, B.indicator 1 y ∂condExpKernel P m ω ∂Q =
          ∫⁻ ω in s, B.indicator 1 ω ∂Q := by
      have hDs : Measurable[m] (s.indicator D) := hD.indicator hs
      have key {F : Ω → ℝ≥0∞} (hF : Measurable F) :
          ∫⁻ ω in s, F ω ∂Q = ∫⁻ ω, s.indicator D ω * F ω ∂P := by
        rw [← lintegral_indicator (hm _ hs), lintegral_withDensity_eq_lintegral_mul _ hD'
          (hF.indicator (hm _ hs))]
        refine lintegral_congr fun ω ↦ ?_
        by_cases h : ω ∈ s <;> simp [h]
      rw [key ((hK P).mono hm le_rfl), key hB1]
      exact excopy_lintegral_kernel_mul P hm hB1 hDs
    have h2 (s : Set Ω) (hs : MeasurableSet[m] s) :
        ∫⁻ ω in s, ∫⁻ y, B.indicator 1 y ∂condExpKernel Q m ω ∂Q =
          ∫⁻ ω in s, B.indicator 1 ω ∂Q := by
      have h1s : Measurable[m] (s.indicator (1 : Ω → ℝ≥0∞)) := by
        let : MeasurableSpace Ω := m
        exact measurable_one.indicator hs
      have h3 := excopy_lintegral_kernel_mul Q hm hB1 h1s
      rw [← lintegral_indicator (hm _ hs), ← lintegral_indicator (hm _ hs)]
      refine (lintegral_congr fun ω ↦ ?_).trans (h3.trans (lintegral_congr fun ω ↦ ?_)) <;>
        by_cases h : ω ∈ s <;> simp [h]
    exact (ae_eq_condLExp hm Q _ (hK Q) fun s hs ↦ h2 s hs).trans
      (ae_eq_condLExp hm Q _ (hK P) fun s hs ↦ h1 s hs).symm
  have hprod (R : Measure (Ω × Ω)) : R (A ×ˢ B) =
      ∫⁻ q, A.indicator 1 q.1 * B.indicator 1 q.2 ∂R := by
    rw [← lintegral_indicator_one (hA.prod hB)]
    refine lintegral_congr fun q ↦ ?_
    by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;> simp [Set.indicator, h1, h2]
  have hAB : Measurable fun q : Ω × Ω ↦ A.indicator (1 : Ω → ℝ≥0∞) q.1 * B.indicator 1 q.2 :=
    (hA1.comp measurable_fst).mul (hB1.comp measurable_snd)
  have hD1 : Measurable fun q : Ω × Ω ↦ D q.1 := hD'.comp measurable_fst
  rw [hprod, hprod, excopy_lintegral_prod Q hm hA1 hB1,
    lintegral_withDensity_eq_lintegral_mul _ hD1 hAB,
    lintegral_congr_ae (hae.mono fun ω h ↦ congrArg (A.indicator 1 ω * ·) h)]
  refine (lintegral_withDensity_eq_lintegral_mul P hD' (hA1.mul ((hK P).mono hm le_rfl))).trans ?_
  simp only [Pi.mul_apply, ← mul_assoc]
  exact (excopy_lintegral_prod P hm (hD'.mul hA1) hB1).symm

/-- The sets of `mΩ ⊗ U` are almost measurable for the law of the copy, if the sets of `U` are almost
measurable for `P`. -/
theorem excopy_nullMeasurableSet (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (hU : ∀ s, MeasurableSet[U] s → NullMeasurableSet s P) {E : Set (Ω × Ω)}
    (hE : MeasurableSet[mΩ.prod U] E) : NullMeasurableSet E (excopyLaw P hm) := by
  have hle : mΩ.prod U ≤ (NullMeasurableSpace.instMeasurableSpace : MeasurableSpace
      (NullMeasurableSpace (Ω × Ω) (excopyLaw P hm))) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact (measurable_fst hs).nullMeasurableSet
    · rintro _ ⟨s, hs, rfl⟩
      have h := (measurable_snd (α := Ω) (β := Ω)).quasiMeasurePreserving (excopyLaw P hm)
      rw [excopy_map_snd P hm] at h
      exact NullMeasurableSet.preimage (hU _ hs) h
  exact hle _ hE

/-- Functions measurable for `mΩ ⊗ U` are almost everywhere measurable for the law of the copy. -/
theorem excopy_aemeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (hU : ∀ s, MeasurableSet[U] s → NullMeasurableSet s P) {G : Ω × Ω → ℝ≥0∞}
    (hG : Measurable[mΩ.prod U] G) : AEMeasurable G (excopyLaw P hm) :=
  (show NullMeasurable G (excopyLaw P hm) from fun _ hs ↦
    excopy_nullMeasurableSet P hm hU (hG hs)).aemeasurable

/-- The law of the copy, disintegrated over the second coordinate. -/
theorem excopy_lintegral_symm (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (hU : ∀ s, MeasurableSet[U] s → NullMeasurableSet s P) {G : Ω × Ω → ℝ≥0∞}
    (hG : Measurable[mΩ.prod U] G) :
    ∫⁻ q, G q ∂excopyLaw P hm = ∫⁻ ω, ∫⁻ y, G (y, ω) ∂condExpKernel P m ω ∂P := by
  have h1 := excopy_aemeasurable P hm hU hG
  have h2 : AEMeasurable G ((excopyLaw P hm).map Prod.swap) := by rwa [excopyLaw_map_swap]
  have h3 : AEMeasurable (fun q ↦ G q.swap) (excopyLaw P hm) :=
    h2.comp_measurable measurable_swap
  calc ∫⁻ q, G q ∂excopyLaw P hm = ∫⁻ q, G q ∂(excopyLaw P hm).map Prod.swap := by
        rw [excopyLaw_map_swap]
    _ = ∫⁻ q, G q.swap ∂excopyLaw P hm := lintegral_map' h2 measurable_swap.aemeasurable
    _ = ∫⁻ ω, ∫⁻ y, G (y, ω) ∂excopyKernel P hm ω ∂P := by
        rw [excopyLaw] at h3 ⊢
        exact Kernel.lintegral_compProd₀ _ _ _ h3
    _ = _ := by simp only [excopyKernel_apply]

omit [StandardBorelSpace Ω] in
/-- Integrals for a measure and for an extension of it, for instance its completion, agree. -/
private theorem lintegral_extension {P : Measure Ω} (hle : mΩ ≤ N) {P' : Measure[N] Ω}
    (hP' : P'.trim hle = P) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω, f ω ∂P' = ∫⁻ ω, f ω ∂P := by
  obtain ⟨f₀, hf₀, h⟩ := hf
  have h1 := h
  rw [← hP'] at h1
  rw [lintegral_congr_ae (ae_eq_of_ae_eq_trim h1), ← lintegral_trim hle hf₀, hP']
  exact lintegral_congr_ae h.symm

/-- **The conditional expectation given `σ(ω') ∨ U(ω)`** (`12-order.tex:400`). If `m ≤ U`, then
`E[f(ω) | σ(ω') ∨ U(ω)] = E[f | U](ω)`, stated by testing with the functions `G(ω', ω)` measurable for
`mΩ ⊗ U`. The σ-algebra `U` may contain null sets: `E[· | U]` is taken for an extension `P'` of `P`,
such as its completion. -/
theorem excopy_lintegral_mul_condLExp (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hmU : m ≤ U) (hU : U ≤ N) (hle : mΩ ≤ N) (hN : ∀ s, MeasurableSet[N] s → NullMeasurableSet s P)
    {P' : Measure[N] Ω} [IsFiniteMeasure P'] (hP' : P'.trim hle = P)
    {G : Ω × Ω → ℝ≥0∞} (hG : Measurable[mΩ.prod U] G) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ q, G q * f q.2 ∂excopyLaw P hm = ∫⁻ q, G q * condLExp U P' f q.2 ∂excopyLaw P hm := by
  have hhU : Measurable[U] (condLExp U P' f) := measurable_condLExp U P' f
  -- the conditional integral over `ω'` given `ω`
  set g : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, G (y, ω) ∂condExpKernel P m ω with hg
  have hgU : Measurable[U] g := by
    have h1 : Measurable[U.prod mΩ] fun q : Ω × Ω ↦ G q.swap :=
      hG.comp (@measurable_swap Ω Ω U mΩ)
    let κ : Kernel[U, mΩ] Ω Ω := @Kernel.mk Ω Ω U mΩ (condExpKernel P m)
      ((condExpKernel P m).measurable.mono hmU le_rfl)
    have hκ : @IsSFiniteKernel Ω Ω U mΩ κ := by
      have : @IsMarkovKernel Ω Ω U mΩ κ :=
        @IsMarkovKernel.mk Ω Ω U mΩ κ fun ω ↦ inferInstanceAs
          (IsProbabilityMeasure (condExpKernel P m ω))
      infer_instance
    exact @Measurable.lintegral_kernel_prod_right' Ω Ω U mΩ κ hκ _ h1
  -- integration of a function of `ω` against `G`
  have key {k : Ω → ℝ≥0∞} (hk : Measurable[U ⊔ mΩ] k) :
      ∫⁻ q, G q * k q.2 ∂excopyLaw P hm = ∫⁻ ω, g ω * k ω ∂P := by
    have h1 : Measurable[mΩ.prod (U ⊔ mΩ)] fun q : Ω × Ω ↦ G q * k q.2 :=
      (hG.mono (sup_le_sup_left (MeasurableSpace.comap_mono le_sup_left) _) le_rfl).mul
        (hk.comp (@measurable_snd Ω Ω mΩ (U ⊔ mΩ)))
    rw [excopy_lintegral_symm P hm (U := U ⊔ mΩ) (fun s hs ↦ hN s (sup_le hU hle s hs)) h1]
    refine lintegral_congr fun ω ↦ ?_
    have h2 : Measurable fun y ↦ G (y, ω) := hG.comp (@measurable_prodMk_right Ω Ω mΩ U ω)
    exact lintegral_mul_const (k ω) h2
  obtain ⟨f₀, hf₀, hff⟩ := id hf
  have hf0 : ∫⁻ q, G q * f q.2 ∂excopyLaw P hm = ∫⁻ q, G q * f₀ q.2 ∂excopyLaw P hm := by
    have h1 := hff
    rw [← excopy_map_snd P hm] at h1
    refine lintegral_congr_ae ((ae_of_ae_map measurable_snd.aemeasurable h1).mono fun q h ↦ ?_)
    exact congrArg (G q * ·) h
  have hUP {k : Ω → ℝ≥0∞} (hk : Measurable[U] k) : AEMeasurable k P :=
    (show NullMeasurable k P from fun _ hs ↦ hN _ (hU _ (hk hs))).aemeasurable
  have hfN : AEMeasurable f P' := by
    have h1 := hff
    rw [← hP'] at h1
    exact ⟨f₀, hf₀.mono hle le_rfl, ae_eq_of_ae_eq_trim h1⟩
  have e1 := lintegral_extension hle hP' (f := fun ω ↦ g ω * f ω) ((hUP hgU).mul hf)
  have e2 := lintegral_extension hle hP' (f := fun ω ↦ g ω * condLExp U P' f ω)
    ((hUP hgU).mul (hUP hhU))
  rw [hf0, key (hf₀.mono le_sup_right le_rfl), key (hhU.mono le_sup_left le_rfl),
    lintegral_congr_ae (hff.symm.mono fun ω h ↦ congrArg (g ω * ·) h), ← e1, ← e2,
    ← lintegral_condLExp hU P' (fun ω ↦ g ω * f ω)]
  exact lintegral_congr_ae (AnomalousScaling.Weighted.wtCondLExp_mul_of_measurable hU hgU hfN)

/-- Integration against a measure which is a product on rectangles. -/
private theorem lintegral_eq_of_prod_rect {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] (ν : Measure (α × β)) [IsFiniteMeasure ν] (Q : Measure β)
    [IsProbabilityMeasure Q]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ν (A ×ˢ B) = ν (A ×ˢ Set.univ) * Q B)
    {Φ : α × β → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂ν = ∫⁻ q, ∫⁻ η, Φ (q.1, η) ∂Q ∂ν := by
  have h1 : ν = (ν.map Prod.fst).prod Q := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.prod_prod, Measure.map_apply measurable_fst hA, h A B hA hB, Set.prod_univ]
  have h2 : Measurable fun x ↦ ∫⁻ η, Φ (x, η) ∂Q := hΦ.lintegral_prod_right'
  calc ∫⁻ q, Φ q ∂ν = ∫⁻ q, Φ q ∂(ν.map Prod.fst).prod Q := by rw [← h1]
    _ = ∫⁻ x, ∫⁻ η, Φ (x, η) ∂Q ∂ν.map Prod.fst := lintegral_prod _ hΦ.aemeasurable
    _ = _ := lintegral_map h2 measurable_fst

/-- **Freezing.** If `V` is independent of `U ≥ m`, then `V(ω)` is independent of `σ(ω') ∨ U(ω)`, with
its law under `P`: for `E` measurable for `mΩ ⊗ U` and a function `Φ(ω', η)` measurable for `mΩ ⊗ V`,
the integral of `Φ(ω', ω)` over `E` is that of its mean over `η`. Both σ-algebras may contain null
sets. -/
theorem excopy_setLIntegral_freeze (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hmU : m ≤ U) (hU : U ≤ N) (hV : V ≤ N) (hle : mΩ ≤ N)
    (hN : ∀ s, MeasurableSet[N] s → NullMeasurableSet s P)
    {P' : Measure[N] Ω} [IsProbabilityMeasure P'] (hP' : P'.trim hle = P)
    (hUV : @Indep Ω V U N P')
    {E : Set (Ω × Ω)} (hE : MeasurableSet[mΩ.prod U] E)
    {Φ : Ω × Ω → ℝ≥0∞} (hΦ : Measurable[mΩ.prod V] Φ) :
    ∫⁻ q in E, Φ q ∂excopyLaw P hm = ∫⁻ q in E, ∫⁻ η, Φ (q.1, η) ∂P ∂excopyLaw P hm := by
  set μ := excopyLaw P hm with hμ
  -- the conditional probability of an event of `V`
  have hB {B : Set Ω} (hB : MeasurableSet[V] B) {F : Set (Ω × Ω)} (hF : MeasurableSet[mΩ.prod U] F) :
      μ (F ∩ Prod.snd ⁻¹' B) = μ F * P' B := by
    have hBf : AEMeasurable (B.indicator (1 : Ω → ℝ≥0∞)) P :=
      (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hN _ (hV _ hB))
    have hc : (fun _ ↦ P' B) =ᵐ[P'] condLExp U P' (B.indicator (1 : Ω → ℝ≥0∞)) := by
      refine ae_eq_condLExp hU P' _ (@measurable_const _ _ _ U _) fun s hs ↦ ?_
      rw [setLIntegral_const, lintegral_indicator_one (hV _ hB), Measure.restrict_apply (hV _ hB),
        (Indep_iff _ _ _).1 hUV B s hB hs]
    have hc' : ∀ᵐ q ∂μ, condLExp U P' (B.indicator (1 : Ω → ℝ≥0∞)) q.2 = P' B := by
      have hs : MeasurableSet[N] {ω | condLExp U P' (B.indicator (1 : Ω → ℝ≥0∞)) ω = P' B} :=
        hU _ (measurable_condLExp U P' _ (measurableSet_singleton _))
      have h1 : ∀ᵐ ω ∂P, condLExp U P' (B.indicator (1 : Ω → ℝ≥0∞)) ω = P' B := by
        have h0 := (hN _ (@MeasurableSet.compl _ _ N hs))
        obtain ⟨t, ht, htm, hte⟩ := h0.exists_measurable_subset_ae_eq
        refine ae_iff.2 ?_
        change P {ω | condLExp U P' (B.indicator (1 : Ω → ℝ≥0∞)) ω = P' B}ᶜ = 0
        rw [← measure_congr hte, ← hP', trim_measurableSet_eq hle htm]
        exact measure_mono_null ht (ae_iff.1 (hc.mono fun ω h ↦ h.symm))
      rw [← excopy_map_snd P hm] at h1
      exact ae_of_ae_map measurable_snd.aemeasurable h1
    have hG : Measurable[mΩ.prod U] (F.indicator (1 : Ω × Ω → ℝ≥0∞)) :=
      (@measurable_const _ _ _ (mΩ.prod U) 1).indicator hF
    have h1 := excopy_lintegral_mul_condLExp P hm hmU hU hle hN hP' hG hBf
    have hFμ : NullMeasurableSet F μ := excopy_nullMeasurableSet P hm (fun s hs ↦ hN s (hU s hs)) hF
    have hBμ : NullMeasurableSet (Prod.snd ⁻¹' B) μ :=
      excopy_nullMeasurableSet P hm (fun s hs ↦ hN s (hV s hs))
        ((@measurable_snd Ω Ω mΩ V) hB)
    calc μ (F ∩ Prod.snd ⁻¹' B)
        = ∫⁻ q, F.indicator 1 q * B.indicator (1 : Ω → ℝ≥0∞) q.2 ∂μ := by
          rw [← lintegral_indicator_one₀ (hFμ.inter hBμ)]
          refine lintegral_congr fun q ↦ ?_
          by_cases h1 : q ∈ F <;> by_cases h2 : q.2 ∈ B <;> simp [Set.indicator, h1, h2]
      _ = ∫⁻ q, F.indicator 1 q * P' B ∂μ :=
          h1.trans (lintegral_congr_ae (hc'.mono fun q h ↦ congrArg (F.indicator 1 q * ·) h))
      _ = _ := by
          rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_indicator_one₀ hFμ]
  -- the law of `(ω', V(ω))` on `E` is a product
  have hVμ {S : Set (Ω × Ω)} (hS : MeasurableSet[mΩ.prod V] S) : NullMeasurableSet S (μ.restrict E) :=
    (excopy_nullMeasurableSet P hm (fun s hs ↦ hN s (hV s hs)) hS).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have hΦμ : AEMeasurable Φ (μ.restrict E) :=
    (show NullMeasurable Φ (μ.restrict E) from fun _ hs ↦ hVμ (hΦ hs)).aemeasurable
  have hfst {k : Ω → ℝ≥0∞} (hk : Measurable k) : AEMeasurable (fun q : Ω × Ω ↦ k q.1) (μ.restrict E) :=
    (hk.comp measurable_fst).aemeasurable
  obtain ⟨N₂, ν, hle2, hle3, hν, htr⟩ : ∃ (N₂ : MeasurableSpace (Ω × Ω)) (ν : Measure[N₂] (Ω × Ω))
      (_ : mΩ.prod V ≤ N₂) (hle3 : @Prod.instMeasurableSpace Ω Ω mΩ mΩ ≤ N₂),
      (∀ S, ν S = μ.restrict E S) ∧ ν.trim hle3 = μ.restrict E :=
    ⟨NullMeasurableSpace.instMeasurableSpace (α := Ω × Ω) (μ := μ.restrict E),
      (μ.restrict E).completion, fun s hs ↦ hVμ hs, fun _ hs ↦ MeasurableSet.nullMeasurableSet hs,
      fun _ ↦ rfl, Measure.ext fun s hs ↦ trim_measurableSet_eq _ hs⟩
  have hQ1 : IsProbabilityMeasure (P'.trim hV) :=
    ⟨by rw [trim_measurableSet_eq hV (@MeasurableSet.univ _ V)]; exact measure_univ⟩
  have hfin : IsFiniteMeasure (ν.trim hle2) :=
    ⟨by rw [trim_measurableSet_eq hle2 (@MeasurableSet.univ _ (mΩ.prod V)), hν]
        exact measure_lt_top (μ.restrict E) _⟩
  have hmain := @lintegral_eq_of_prod_rect Ω Ω mΩ V (ν.trim hle2) hfin (P'.trim hV) hQ1 ?_ Φ hΦ
  · have hQ (x : Ω) : ∫⁻ η, Φ (x, η) ∂P'.trim hV = ∫⁻ η, Φ (x, η) ∂P := by
      have h1 : Measurable[V] fun η ↦ Φ (x, η) := hΦ.comp (@measurable_prodMk_left Ω Ω mΩ V x)
      have h2 : AEMeasurable (fun η ↦ Φ (x, η)) P :=
        (show NullMeasurable (fun η ↦ Φ (x, η)) P from fun _ hs ↦ hN _ (hV _ (h1 hs))).aemeasurable
      rw [lintegral_trim hV h1, lintegral_extension hle hP' h2]
    have hΨ : Measurable fun x ↦ ∫⁻ η, Φ (x, η) ∂P := by
      have h1 : Measurable fun x ↦ ∫⁻ η, Φ (x, η) ∂P'.trim hV :=
        @Measurable.lintegral_prod_right' Ω Ω mΩ V _ inferInstance _ hΦ
      simpa only [hQ] using h1
    simp only [hQ] at hmain
    exact (lintegral_extension (mΩ := Prod.instMeasurableSpace) hle3 htr hΦμ).symm.trans
      ((lintegral_trim hle2 hΦ).symm.trans (hmain.trans
        ((lintegral_trim hle2 (hΨ.comp (@measurable_fst Ω Ω mΩ V))).trans
          (lintegral_extension (mΩ := Prod.instMeasurableSpace) hle3 htr (hfst hΨ)))))
  · intro A B hA hB'
    rw [trim_measurableSet_eq hle2 (@MeasurableSet.prod Ω Ω mΩ V _ _ hA hB'),
      trim_measurableSet_eq hle2 (@MeasurableSet.prod Ω Ω mΩ V _ _ hA (@MeasurableSet.univ _ V)),
      hν, hν, Measure.restrict_apply₀ (hVμ (@MeasurableSet.prod Ω Ω mΩ V _ _ hA hB')),
      Measure.restrict_apply (hA.prod .univ), trim_measurableSet_eq hV hB',
      ← hB hB' (@MeasurableSet.inter _ (mΩ.prod U) _ _
        (@MeasurableSet.prod Ω Ω mΩ U _ _ hA (@MeasurableSet.univ _ U)) hE)]
    congr 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage]
    tauto

/-- If `E₁` belongs to a σ-algebra independent of `m` and `E₂ ∈ m`, then for `ω' ∈ E₁ ∩ E₂` and
`ω ∈ T` the event `E₁` of `ω'` factors out. -/
theorem excopy_apply_inter_of_indep (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hV : V ≤ mΩ) (hind : Indep V m P) {E₁ E₂ T : Set Ω} (hE₁ : MeasurableSet[V] E₁)
    (hE₂ : MeasurableSet[m] E₂) (hT : MeasurableSet T) :
    excopyLaw P hm (Prod.fst ⁻¹' (E₁ ∩ E₂) ∩ Prod.snd ⁻¹' T) = P E₁ * P (E₂ ∩ T) := by
  have h1 : Measurable[V] (E₁.indicator (1 : Ω → ℝ≥0∞)) :=
    (@measurable_const _ _ _ V 1).indicator hE₁
  have h2 : Measurable[m] (E₂.indicator (1 : Ω → ℝ≥0∞)) :=
    (@measurable_const _ _ _ m 1).indicator hE₂
  have hT1 : Measurable (T.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hT
  have hk : Measurable[m] fun ω ↦
      E₂.indicator (1 : Ω → ℝ≥0∞) ω * ∫⁻ y, T.indicator 1 y ∂condExpKernel P m ω :=
    h2.mul hT1.lintegral_kernel
  have e1 : excopyLaw P hm (Prod.fst ⁻¹' (E₁ ∩ E₂) ∩ Prod.snd ⁻¹' T) =
      ∫⁻ q, (E₁.indicator 1 q.1 * E₂.indicator 1 q.1) * T.indicator (1 : Ω → ℝ≥0∞) q.2
        ∂excopyLaw P hm := by
    rw [← lintegral_indicator_one ((measurable_fst ((hV _ hE₁).inter (hm _ hE₂))).inter
      (measurable_snd hT))]
    refine lintegral_congr fun q ↦ ?_
    by_cases h1 : q.1 ∈ E₁ <;> by_cases h2 : q.1 ∈ E₂ <;> by_cases h3 : q.2 ∈ T <;>
      simp [Set.indicator, h1, h2, h3]
  rw [e1, excopy_lintegral_prod P hm (S := fun ω ↦ E₁.indicator 1 ω * E₂.indicator 1 ω)
    ((h1.mono hV le_rfl).mul (h2.mono hm le_rfl)) hT1]
  simp only [mul_assoc]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hV hm hind h1 hk,
    excopy_lintegral_kernel_mul P hm hT1 h2, lintegral_indicator_one (hV _ hE₁),
    ← lintegral_indicator_one ((hm _ hE₂).inter hT)]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  by_cases h1 : ω ∈ E₂ <;> by_cases h2 : ω ∈ T <;> simp [Set.indicator, h1, h2]

/-! ### The same statements with a density -/

/-- The law of the copy under a law `Q` with the `m`-measurable density `D`. -/
theorem excopyLaw_eq_withDensity (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hm : m ≤ mΩ) {D : Ω → ℝ≥0∞} (hD : Measurable[m] D) (hQ : Q = P.withDensity D) :
    excopyLaw Q hm = (excopyLaw P hm).withDensity fun q ↦ D q.1 := by
  subst hQ
  exact excopyLaw_withDensity P hm hD

private theorem lintegral_density (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {D : Ω → ℝ≥0∞} (hD : Measurable D) (hD' : ∀ ω, D ω ≠ ∞) (E : Set (Ω × Ω)) (F : Ω × Ω → ℝ≥0∞) :
    ∫⁻ q in E, F q ∂(excopyLaw P hm).withDensity (fun q ↦ D q.1) =
      ∫⁻ q in E, D q.1 * F q ∂excopyLaw P hm := by
  rw [restrict_withDensity']
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ (hD.comp measurable_fst)
    (.of_forall fun q ↦ (hD' q.1).lt_top) F

/-- `excopy_lintegral_mul_condLExp` for the copy under a law with the density `D`. The conditional
expectation is the one for the law without the density. -/
theorem excopy_density_lintegral_mul_condLExp (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hmU : m ≤ U) (hU : U ≤ N) (hle : mΩ ≤ N) (hN : ∀ s, MeasurableSet[N] s → NullMeasurableSet s P)
    {P' : Measure[N] Ω} [IsFiniteMeasure P'] (hP' : P'.trim hle = P)
    {D : Ω → ℝ≥0∞} (hD : Measurable D) (hD' : ∀ ω, D ω ≠ ∞)
    {G : Ω × Ω → ℝ≥0∞} (hG : Measurable[mΩ.prod U] G) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ q, G q * f q.2 ∂(excopyLaw P hm).withDensity (fun q ↦ D q.1) =
      ∫⁻ q, G q * condLExp U P' f q.2 ∂(excopyLaw P hm).withDensity (fun q ↦ D q.1) := by
  have h := excopy_lintegral_mul_condLExp P hm hmU hU hle hN hP'
    ((hD.comp (@measurable_fst Ω Ω mΩ U)).mul hG) hf
  have e (F : Ω × Ω → ℝ≥0∞) := lintegral_density P hm hD hD' Set.univ F
  simp only [Measure.restrict_univ] at e
  rw [e, e]
  simp only [← mul_assoc]
  exact h

/-- `excopy_setLIntegral_freeze` for the copy under a law with the density `D`. The frozen variable
has the law without the density. -/
theorem excopy_density_setLIntegral_freeze (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (hmU : m ≤ U) (hU : U ≤ N) (hV : V ≤ N) (hle : mΩ ≤ N)
    (hN : ∀ s, MeasurableSet[N] s → NullMeasurableSet s P)
    {P' : Measure[N] Ω} [IsProbabilityMeasure P'] (hP' : P'.trim hle = P)
    (hUV : @Indep Ω V U N P') {D : Ω → ℝ≥0∞} (hD : Measurable D) (hD' : ∀ ω, D ω ≠ ∞)
    {E : Set (Ω × Ω)} (hE : MeasurableSet[mΩ.prod U] E)
    {Φ : Ω × Ω → ℝ≥0∞} (hΦ : Measurable[mΩ.prod V] Φ) :
    ∫⁻ q in E, Φ q ∂(excopyLaw P hm).withDensity (fun q ↦ D q.1) =
      ∫⁻ q in E, ∫⁻ η, Φ (q.1, η) ∂P ∂(excopyLaw P hm).withDensity (fun q ↦ D q.1) := by
  have h := excopy_setLIntegral_freeze P hm hmU hU hV hle hN hP' hUV hE
    ((hD.comp (@measurable_fst Ω Ω mΩ V)).mul hΦ)
  rw [lintegral_density P hm hD hD', lintegral_density P hm hD hD']
  refine h.trans (lintegral_congr fun q ↦ ?_)
  exact lintegral_const_mul' (D q.1) _ (hD' q.1)

end QuenchedIntermittency.OrderLowerCopy
