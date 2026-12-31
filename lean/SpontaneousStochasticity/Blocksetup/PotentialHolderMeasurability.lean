module

public import SpontaneousStochasticity.Pairing.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Prod
import Homogenization.Ambient.Euclidean

/-! # The measurable Hölder seminorm of a continuous representative -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Homogenization MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

private noncomputable def blocksetup_holder_quotient {d : ℕ} (α : ℝ)
    (f : Vec d → ℝ) (xy : Vec d × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f xy.1 - f xy.2‖ / euclideanDist xy.1 xy.2 ^ α)

private theorem blocksetup_holder_quotient_congr {d : ℕ} {V : Set (Vec d)}
    {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict V] g) (α : ℝ) :
    blocksetup_holder_quotient α f =ᵐ[(volume.restrict V).prod (volume.restrict V)]
      blocksetup_holder_quotient α g := by
  filter_upwards [quasiMeasurePreserving_fst.ae_eq_comp h,
    quasiMeasurePreserving_snd.ae_eq_comp h] with xy hx hy
  change f xy.1 = g xy.1 at hx
  change f xy.2 = g xy.2 at hy
  rw [blocksetup_holder_quotient, blocksetup_holder_quotient, hx, hy]

private theorem blocksetup_essential_holder_measurable {d : ℕ} {U V : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (hUV : V ⊆ U) (α : ℝ) :
    @Measurable (ScalarL2 U) ℝ≥0∞ (borel _) _
      (fun v => essSup (blocksetup_holder_quotient α v)
        ((volume.restrict V).prod (volume.restrict V))) := by
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  let ρ := volume.restrict V
  have hρ : ρ ≤ volumeMeasureOn U := Measure.restrict_mono_set volume hUV
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le (volumeMeasureOn U) hρ
  apply measurable_of_Iic
  intro t
  apply IsClosed.measurableSet
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu hv
  obtain ⟨N, _, hN⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hNv := ae_mono hρ hN
  have hL (n : ℕ) : ∀ᵐ xy ∂ρ.prod ρ, blocksetup_holder_quotient α (u (N n)) xy ≤ t :=
    (ENNReal.ae_le_essSup _).mono fun xy hxy => hxy.trans (hu (N n))
  change essSup (blocksetup_holder_quotient α v) (ρ.prod ρ) ≤ t
  refine essSup_le_of_ae_le t ?_
  filter_upwards [quasiMeasurePreserving_fst.ae hNv, quasiMeasurePreserving_snd.ae hNv,
    ae_all_iff.mpr hL] with xy hx hy hxy
  change Tendsto (fun n => u (N n) xy.1) atTop (𝓝 (v xy.1)) at hx
  change Tendsto (fun n => u (N n) xy.2) atTop (𝓝 (v xy.2)) at hy
  have hh : Tendsto (fun n => blocksetup_holder_quotient α (u (N n)) xy) atTop
      (𝓝 (blocksetup_holder_quotient α v xy)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hx.sub hy).norm.div_const (euclideanDist xy.1 xy.2 ^ α))
  exact le_of_tendsto hh (Eventually.of_forall hxy)

private theorem blocksetup_holder_eq_essential {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) {f : Vec d → ℝ} (hf : ContinuousOn f V) {α : ℝ} (hα : 0 ≤ α) :
    Pairing.pairingHolderSeminormOn V α f =
      essSup (blocksetup_holder_quotient α f) ((volume.restrict V).prod (volume.restrict V)) := by
  let ρ := volume.restrict V
  let S := Pairing.pairingHolderSeminormOn V α f
  let T := essSup (blocksetup_holder_quotient α f) (ρ.prod ρ)
  have hmem : ∀ᵐ xy ∂ρ.prod ρ, xy ∈ V ×ˢ V := by
    filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem hV.measurableSet),
      quasiMeasurePreserving_snd.ae (ae_restrict_mem hV.measurableSet)] with xy hx hy
    exact ⟨hx, hy⟩
  refine le_antisymm ?_ (essSup_le_of_ae_le _ ?_)
  · change S ≤ T
    unfold S Pairing.pairingHolderSeminormOn
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hne => ?_
    change blocksetup_holder_quotient α f (x, y) ≤ T
    by_contra! hlt
    let W := (V ×ˢ V) ∩ {xy : Vec d × Vec d | xy.1 ≠ xy.2}
    let O := {xy ∈ W | T < blocksetup_holder_quotient α f xy}
    have hW : IsOpen W := (hV.prod hV).inter (isOpen_ne_fun continuous_fst continuous_snd)
    have hcont : ContinuousOn (blocksetup_holder_quotient α f) W := by
      have hc₁ : ContinuousOn (fun xy : Vec d × Vec d => f xy.1) W :=
        hf.comp continuous_fst.continuousOn (fun _ hz => hz.1.1)
      have hc₂ : ContinuousOn (fun xy : Vec d × Vec d => f xy.2) W :=
        hf.comp continuous_snd.continuousOn (fun _ hz => hz.1.2)
      have hcD : Continuous (fun xy : Vec d × Vec d => euclideanDist xy.1 xy.2 ^ α) := by
        apply (Real.continuous_rpow_const hα).comp
        simp_rw [euclideanDist_eq_norm_sub_ofVec]
        exact ((HilbertVec.ofVecL d).continuous.comp continuous_fst |>.sub
          ((HilbertVec.ofVecL d).continuous.comp continuous_snd)).norm
      refine ENNReal.continuous_ofReal.comp_continuousOn ((hc₁.sub hc₂).norm.div hcD.continuousOn ?_)
      exact fun _ hz => (Real.rpow_pos_of_pos
        ((euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp hz.2))) _).ne'
    have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun p hp => by
      have hc : ContinuousAt (blocksetup_holder_quotient α f) p :=
        (hcont p hp.1).continuousAt (hW.mem_nhds hp.1)
      have hpW : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hp.1
      exact hpW.and (hc.tendsto.eventually (Ioi_mem_nhds hp.2))
    have hOsub : O ⊆ V ×ˢ V := fun _ h => h.1.1
    have hn : (ρ.prod ρ) O = 0 := by
      have h := (ENNReal.ae_le_essSup (blocksetup_holder_quotient α f) (μ := ρ.prod ρ)).mono
        (fun xy hxy => show xy ∉ O from fun ho => hxy.not_gt ho.2)
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h
    have hpos := hO.measure_pos (volume.prod volume) ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, hlt⟩
    change ((volume.restrict V).prod (volume.restrict V)) O = 0 at hn
    rw [Measure.prod_restrict, Measure.restrict_apply hO.measurableSet,
      Set.inter_eq_left.mpr hOsub] at hn
    exact hpos.ne' hn
  · filter_upwards [hmem] with xy hxy
    by_cases h : xy.1 = xy.2
    · simp [blocksetup_holder_quotient, h]
    · exact le_iSup_of_le xy.1 (le_iSup_of_le hxy.1 (le_iSup_of_le xy.2
        (le_iSup_of_le hxy.2 (le_iSup_of_le h le_rfl))))

/-- The Hölder seminorm of a random representative continuous on the
observation cube is a.e. measurable from its scalar L² class on the parent. -/
theorem blocksetup_holder_aemeasurable {d : ℕ} {U V : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (hUV : V ⊆ U) (hV : IsOpen V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 ≤ α) {u : Ω → H1Function U}
    (hm : @AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun V) :
    AEMeasurable (fun ω => Pairing.pairingHolderSeminormOn V α (u ω).toFun) μ := by
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  have h := (blocksetup_essential_holder_measurable hUV α).comp_aemeasurable hm
  refine h.congr ?_
  filter_upwards [hc] with ω hw
  change essSup (blocksetup_holder_quotient α (u ω).toScalarL2)
    ((volume.restrict V).prod (volume.restrict V)) = _
  rw [blocksetup_holder_eq_essential hV hw hα]
  exact essSup_congr_ae (blocksetup_holder_quotient_congr
    (ae_mono (Measure.restrict_mono_set volume hUV) (u ω).coeFn_toScalarL2) α)

end SpontaneousStochasticity.Blocksetup
