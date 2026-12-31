module

public import IntermittentField.Exponents.Joining.Copy.Kernel
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Joint resampling for the lower bound

For independent observation σ-algebras, the product of the regular conditional
laws yields independent copies while retaining the specified joint law of
each copy and the original sample (05-lower.tex:30).
-/

public section

open MeasureTheory ProbabilityTheory IntermittentField Set MeasurableSpace
open scoped ENNReal

namespace QuenchedIntermittency

private noncomputable def qilowRes_piKernel {A I : Type*} {B : I → Type*}
    [MeasurableSpace A] [Fintype I] [∀ i, MeasurableSpace (B i)]
    (K : ∀ i, Kernel A (B i)) [∀ i, IsMarkovKernel (K i)] : Kernel A (∀ i, B i) where
  toFun x := Measure.pi (fun i ↦ K i x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    refine MeasurableSpace.induction_on_inter
      (C := fun u _ ↦ Measurable fun x ↦ Measure.pi (fun i ↦ K i x) u)
      generateFrom_pi.symm (IsPiSystem.pi fun _ ↦ isPiSystem_measurableSet)
      ?_ ?_ ?_ ?_ s hs
    · simp only [measure_empty]
      exact measurable_const
    · rintro _ ⟨u, hu, rfl⟩
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_prod _ fun i _ ↦ (K i).measurable_coe (hu i (mem_univ i))
    · intro u hu ih
      simp_rw [measure_compl hu (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
    · intro f hd hf ih
      simp_rw [measure_iUnion hd hf]
      exact Measurable.tsum ih

/-- Independent conditioning σ-algebras admit a joint resampling with the conditional
copy law on every original-copy pair. The product coordinates carry the ambient
measurable space of `Ω`. -/
theorem qilowRes_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ} (G : Fin T → MeasurableSpace Ω)
    (hG : ∀ t, G t ≤ mΩ) (hind : iIndep G P) :
    letI : ∀ _ : Fin T, MeasurableSpace Ω := fun _ ↦ mΩ
    ∃ μ : Measure (Ω × (Fin T → Ω)), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      iIndepFun (fun t (q : Ω × (Fin T → Ω)) ↦ q.2 t) μ ∧
        ∀ t, μ.map (fun q ↦ (q.1, q.2 t)) = excopyLaw P (hG t) := by
  let : ∀ _ : Fin T, MeasurableSpace Ω := fun _ ↦ mΩ
  let K (t : Fin T) := excopyKernel P (hG t)
  let (t : Fin T) : IsMarkovKernel (K t) := by dsimp [K]; infer_instance
  let L := qilowRes_piKernel K
  have hL (x : Ω) : L x = Measure.pi (fun t ↦ K t x) := rfl
  let : IsMarkovKernel L := ⟨fun x ↦ by rw [hL]; infer_instance⟩
  let μ := P ⊗ₘ L
  have hm (t : Fin T) : Measurable (fun q : Ω × (Fin T → Ω) ↦ q.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hpair (t : Fin T) : μ.map (fun q ↦ (q.1, q.2 t)) = excopyLaw P (hG t) := by
    have hmap : L.map (fun y ↦ y t) = K t := by
      apply Kernel.ext
      intro x
      rw [Kernel.map_apply _ (measurable_pi_apply t), hL, Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
    change (P ⊗ₘ L).map (Prod.map id (fun y ↦ y t)) = P ⊗ₘ K t
    rw [← Measure.compProd_map (measurable_pi_apply t), hmap]
  have hcoord (t : Fin T) : μ.map (fun q ↦ q.2 t) = P := by
    change μ.map (Prod.snd ∘ fun q ↦ (q.1, q.2 t)) = P
    rw [← Measure.map_map measurable_snd (measurable_fst.prodMk (hm t)), hpair,
      excopy_map_snd]
  refine ⟨μ, inferInstance, Measure.fst_compProd P L, ?_, hpair⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun t ↦ (hm t).aemeasurable)]
  simp_rw [hcoord]
  symm
  apply Measure.pi_eq
  intro s hs
  change μ.map Prod.snd (univ.pi s) = _
  rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi hs),
    Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage measurable_snd)]
  have hbox (x : Ω) : L x (Prod.mk x ⁻¹' (Prod.snd ⁻¹' univ.pi s)) =
      ∏ t, condExpKernel P (G t) x (s t) := by
    change L x (univ.pi s) = _
    rw [hL, Measure.pi_pi]
    simp only [K, excopyKernel_apply]
  simp_rw [hbox]
  let X (t : Fin T) (x : Ω) : ℝ≥0∞ := condExpKernel P (G t) x (s t)
  have hX (t : Fin T) : Measurable[G t] (X t) := (condExpKernel P (G t)).measurable_coe (hs t)
  have hXin : iIndepFun X P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le hind fun t ↦ (hX t).comap_le
  change (∫⁻ x, ∏ t, X t x ∂P) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ X hXin
    (fun t ↦ (hX t).mono (hG t) le_rfl)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simpa only [X, lintegral_indicator_one (hs t)] using
    (excopy_lintegral_kernel P (hG t) (measurable_one.indicator (hs t)))

end QuenchedIntermittency
