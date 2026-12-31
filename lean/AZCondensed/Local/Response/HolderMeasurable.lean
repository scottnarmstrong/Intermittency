module

public import AZCondensed.Frozen.Defs.holderHalfSeminorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Measurability of the spatial Hölder size through continuous representatives. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Topology
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ} {U : Set (Vec d)}

private noncomputable def holderQuot (f : U → Vec d) (x y : U) : ℝ≥0∞ :=
  ENNReal.ofReal (vecNorm (f x - f y) / vecNorm (x.val - y.val) ^ (1 / 2 : ℝ))

private theorem holderQuot_le_of_dense {f : U → Vec d} (hf : Continuous f)
    {S : Set U} (hS : Dense S) {B : ℝ≥0∞}
    (hB : ∀ x ∈ S, ∀ y ∈ S, holderQuot f x y ≤ B) (x y : U) : holderQuot f x y ≤ B := by
  by_cases hxy : x = y
  · subst y
    simp [holderQuot, vecNorm]
  have hv : Continuous (vecNorm : Vec d → ℝ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm
  have hnon : 0 < vecNorm (x.val - y.val) := by
    change 0 < ‖(WithLp.toLp 2 (x.val - y.val) : HilbertVec d)‖
    exact norm_pos_iff.mpr (fun h ↦ hxy (Subtype.ext (sub_eq_zero.mp ((WithLp.toLp_eq_zero (p := 2)).1 h))))
  let r (p : U × U) := holderQuot f p.1 p.2
  have hnum : Continuous (fun p : U × U ↦ vecNorm (f p.1 - f p.2)) :=
    hv.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
  have hd : Continuous (fun p : U × U ↦ vecNorm (p.1.val - p.2.val) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp (hv.comp
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)))
  have hc : ContinuousAt r (x, y) :=
    ENNReal.continuous_ofReal.continuousAt.comp (hnum.continuousAt.div hd.continuousAt
      (Real.rpow_pos_of_pos hnon _).ne')
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 ((hS.prod hS) (x, y))
  exact le_of_tendsto (hc.tendsto.comp hst) (Eventually.of_forall fun n ↦
    hB (s n).1 (hs n).1 (s n).2 (hs n).2)

private theorem holderHalfSeminorm_eq_iSup_of_continuous (hU : IsOpen U) {f : Vec d → Vec d}
    (hf : ContinuousOn f U) : holderHalfSeminorm U f = ⨆ x : U, ⨆ y : U, holderQuot (f ∘ Subtype.val) x y := by
  let B (g : Vec d → Vec d) := ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y,
    ENNReal.ofReal (vecNorm (g x - g y) / vecNorm (x - y) ^ (1 / 2 : ℝ))
  have hB (g : Vec d → Vec d) (x y : U) : holderQuot (g ∘ Subtype.val) x y ≤ B g := by
    by_cases hxy : x.val = y.val
    · simp [holderQuot, hxy, vecNorm]
    · exact le_iSup_of_le x.val (le_iSup_of_le x.property
        (le_iSup_of_le y.val (le_iSup_of_le y.property (le_iSup (fun _ : x.val ≠ y.val ↦ _) hxy))))
  change (⨅ g, ⨅ _ : g =ᵐ[volume.restrict U] f, B g) = _
  refine le_antisymm ?_ ?_
  · have hh : f =ᵐ[volume.restrict U] f := EventuallyEq.rfl
    refine (iInf_le _ f).trans ((iInf_le _ hh).trans ?_)
    refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun _ ↦ ?_
    exact le_iSup_of_le (⟨x, hx⟩ : U) (le_iSup (fun y ↦ holderQuot (f ∘ Subtype.val) ⟨x, hx⟩ y) ⟨y, hy⟩)
  · refine le_iInf₂ fun g hg ↦ iSup_le fun x ↦ iSup_le fun y ↦ ?_
    let μ : Measure U := Measure.comap Subtype.val volume
    have : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume hU.isOpenEmbedding_subtypeVal
    have hS : Dense {x : U | g x.val = f x.val} :=
      Measure.dense_of_ae (μ := μ) ((ae_restrict_iff_subtype hU.measurableSet).1 hg)
    have hfc : Continuous (f ∘ (Subtype.val : U → Vec d)) := hf.domRestrict
    refine holderQuot_le_of_dense hfc hS (fun a ha b hb ↦ ?_) x y
    change g a.val = f a.val at ha
    change g b.val = f b.val at hb
    simpa only [holderQuot, Function.comp_apply, ha, hb] using hB g a b

/-- The Hölder seminorm of the spatial a.e. class is measurable when the sample
has a continuous representative with measurable evaluations. -/
theorem measurable_holderHalfSeminorm_continuous {Ω : Type*} [MeasurableSpace Ω]
    (hU : IsOpen U) (hne : U.Nonempty) (f : Ω → Vec d → Vec d)
    (hc : ∀ ω, ContinuousOn (f ω) U) (hm : ∀ x ∈ U, Measurable (fun ω ↦ f ω x)) :
    Measurable (fun ω ↦ holderHalfSeminorm U (f ω)) := by
  let : Nonempty U := hne.to_subtype
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq U
  have he (ω : Ω) : holderHalfSeminorm U (f ω) =
      ⨆ i : ℕ, ⨆ j : ℕ, holderQuot (f ω ∘ Subtype.val) (s i) (s j) := by
    rw [holderHalfSeminorm_eq_iSup_of_continuous hU (hc ω)]
    refine le_antisymm (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
      (iSup_le fun i ↦ iSup_le fun j ↦ le_iSup_of_le (s i) (le_iSup _ (s j)))
    refine holderQuot_le_of_dense (hc ω).domRestrict hs (fun a ha b hb ↦ ?_) x y
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    change holderQuot (f ω ∘ Subtype.val) (s i) (s j) ≤ _
    exact le_iSup_of_le i (le_iSup (fun j ↦ holderQuot (f ω ∘ Subtype.val) (s i) (s j)) j)
  simp_rw [he]
  refine Measurable.iSup fun i ↦ Measurable.iSup fun j ↦ ?_
  have hv : Continuous (vecNorm : Vec d → ℝ) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm
  exact (((hv.measurable.comp ((hm _ (s i).2).sub (hm _ (s j).2))).div_const _).ennreal_ofReal)

end AZCondensed.Local.Response
