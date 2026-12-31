module

public import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# The conditional independent copy (08:200), abstractly

On a standard Borel space `Ω` with a probability measure `P` and a sub-σ-algebra `m`, the regular conditional
probability `condExpKernel P m` gives a coupling `μ = P ⊗ κ` of `(ω, ω')` with both marginals `P`, with `ω'` independent of
`ω` given `m` (`excopy_exists_lintegral`), and with `f ω = f ω'` almost surely for every `m`-measurable `f` with values
in a second countable Hausdorff Borel space (`excopy_exists_agree`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The kernel of the conditional copy, from `(Ω, mΩ)`. -/
@[expose] noncomputable def excopyKernel (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) : Kernel Ω Ω :=
  Kernel.comap (condExpKernel P m) id (measurable_id'' hm)

instance (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) :
    IsMarkovKernel (excopyKernel P hm) := by
  unfold excopyKernel
  infer_instance

theorem excopyKernel_apply (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) (ω : Ω) : excopyKernel P hm ω = condExpKernel P m ω := by
  simp [excopyKernel, Kernel.comap_apply]

/-- The coupling of `(ω, ω')`. -/
@[expose] noncomputable def excopyLaw (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) : Measure (Ω × Ω) :=
  P ⊗ₘ excopyKernel P hm

instance (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) :
    IsProbabilityMeasure (excopyLaw P hm) := by
  unfold excopyLaw
  infer_instance

variable (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)

include hm

/-- The mean of the conditional integral of `H` is the integral of `H`. -/
theorem excopy_lintegral_kernel {H : Ω → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ∫⁻ y, H y ∂condExpKernel P m ω ∂P = ∫⁻ ω, H ω ∂P := by
  have hK : Measurable[m] fun ω ↦ ∫⁻ y, H y ∂condExpKernel P m ω := hH.lintegral_kernel
  rw [← lintegral_trim hm hK, ← Measure.lintegral_bind (Kernel.aemeasurable _) hH.aemeasurable,
    condExpKernel_comp_trim hm]

theorem excopy_map_fst : (excopyLaw P hm).map Prod.fst = P :=
  Measure.fst_compProd _ _

theorem excopy_map_snd : (excopyLaw P hm).map Prod.snd = P := by
  refine Measure.ext fun A hA ↦ ?_
  change (excopyLaw P hm).snd A = P A
  rw [excopyLaw, Measure.snd_compProd, Measure.bind_apply hA (Kernel.aemeasurable _)]
  have := excopy_lintegral_kernel P hm (H := A.indicator 1) (measurable_one.indicator hA)
  simp only [excopyKernel_apply]
  simpa [lintegral_indicator_one hA] using this

/-- The coupling disintegrates: `E[S(ω) H(ω')] = E[S(ω) K(ω)]` with `K` the conditional integral of `H`. -/
theorem excopy_lintegral_prod {S H : Ω → ℝ≥0∞} (hS : Measurable S) (hH : Measurable H) :
    ∫⁻ q, S q.1 * H q.2 ∂excopyLaw P hm = ∫⁻ ω, S ω * ∫⁻ y, H y ∂condExpKernel P m ω ∂P := by
  rw [excopyLaw, Measure.lintegral_compProd (f := fun q : Ω × Ω ↦ S q.1 * H q.2)
    ((hS.comp measurable_fst).mul (hH.comp measurable_snd))]
  refine lintegral_congr fun ω ↦ ?_
  rw [excopyKernel_apply]
  exact lintegral_const_mul (μ := condExpKernel P m ω) (S ω) hH

/-- Almost surely `f ω = f ω'`, for `m`-measurable `f`. -/
theorem excopy_ae_eq {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : Ω → Y} (hf : Measurable[m] f) :
    ∀ᵐ q ∂excopyLaw P hm, f q.1 = f q.2 := by
  have h1 : Measurable[m.prod mΩ] fun q : Ω × Ω ↦ f q.1 := hf.comp (@measurable_fst Ω Ω m mΩ)
  have h2 : Measurable[m.prod mΩ] fun q : Ω × Ω ↦ f q.2 :=
    (hf.mono hm le_rfl).comp (@measurable_snd Ω Ω m mΩ)
  have hA : MeasurableSet[m.prod mΩ] {q : Ω × Ω | f q.1 ≠ f q.2} :=
    (Measurable.prodMk (m := m.prod mΩ) h1 h2) isClosed_diagonal.isOpen_compl.measurableSet
  have hle : m.prod mΩ ≤ mΩ.prod mΩ := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hA' : MeasurableSet {q : Ω × Ω | f q.1 ≠ f q.2} := hle _ hA
  rw [ae_iff]
  have hk := Kernel.measurable_kernel_prodMk_left (mα := m) (mβ := mΩ) (κ := condExpKernel P m) hA
  have e1 : excopyLaw P hm {q : Ω × Ω | ¬f q.1 = f q.2} =
      ∫⁻ ω, condExpKernel P m ω (Prod.mk ω ⁻¹' {q : Ω × Ω | f q.1 ≠ f q.2}) ∂P := by
    rw [excopyLaw, Measure.compProd_apply hA']
    simp only [excopyKernel_apply]
  rw [e1, ← lintegral_trim hm hk]
  have hc := compProd_trim_condExpKernel (μ := P) hm
  have e2 := @Measure.compProd_apply Ω Ω m mΩ (P.trim hm) (condExpKernel P m) _ _ _ hA
  have hd : Measurable[mΩ, m.prod mΩ] (Function.diag : Ω → Ω × Ω) :=
    Measurable.prodMk (measurable_id'' hm) measurable_id
  rw [← e2, hc, @Measure.map_apply Ω (Ω × Ω) mΩ (m.prod mΩ) _ _ hd _ hA]
  simp

end IntermittentField
