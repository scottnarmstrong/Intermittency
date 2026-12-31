module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Local dimensions under a bounded change of density. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace MatrixChaos.Direction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- At each radius, the closed-ball masses converge from below to the open-ball mass. -/
private theorem tendsto_closedBall_measure_left (μ : Measure X) (x : X) (r : ℝ) :
    Tendsto (fun t => μ (closedBall x t)) (𝓝[<] r) (𝓝 (μ (ball x r))) := by
  have hm : Monotone (fun t : ℝ => μ (closedBall x t)) :=
    fun _ _ h => measure_mono (closedBall_subset_closedBall h)
  convert hm.tendsto_nhdsLT r using 2
  apply le_antisymm
  · let S := fun q : {q : ℚ // (q : ℝ) < r} => closedBall x (q : ℚ)
    have hS : (⋃ q, S q) = ball x r := by
      ext y
      simp only [mem_iUnion, S, mem_closedBall, mem_ball, Subtype.exists]
      exact ⟨fun ⟨q, hq, hy⟩ => hy.trans_lt hq, fun hy =>
        let ⟨q, hyq, hqr⟩ := exists_rat_btwn hy
        ⟨q, hqr, hyq.le⟩⟩
    have hd : Directed (· ⊆ ·) S := by
      intro q p
      rcases le_total (q : ℚ) (p : ℚ) with h | h
      · exact ⟨p, closedBall_subset_closedBall (by exact_mod_cast h), Subset.rfl⟩
      · exact ⟨q, Subset.rfl, closedBall_subset_closedBall (by exact_mod_cast h)⟩
    rw [← hS, hd.measure_iUnion]
    exact iSup_le fun q => le_sSup (mem_image_of_mem _ q.property)
  · exact sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact measure_mono (closedBall_subset_ball ht))

variable [BorelSpace X]

/-- A limit of closed-ball mass ratios is also the limit for open balls where the
denominator has positive, finite mass. -/
private theorem tendsto_ball_ratio {ρ μ : Measure X} [ProperSpace X] [IsLocallyFiniteMeasure μ]
    {x : X} (hx : x ∈ μ.support) {w : ℝ≥0∞}
    (h : Tendsto (fun r => ρ (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun r => ρ (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 w) := by
  have left (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t => ρ (closedBall x t) / μ (closedBall x t)) (𝓝[<] r)
        (𝓝 (ρ (ball x r) / μ (ball x r))) :=
    ENNReal.Tendsto.div (tendsto_closedBall_measure_left ρ x r)
      (.inr (μ.mem_support_iff_forall x |>.mp hx _ (ball_mem_nhds x hr)).ne')
      (tendsto_closedBall_measure_left μ x r) (.inl measure_ball_lt_top.ne)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hab, hbw⟩ := exists_between ha
    obtain ⟨δ, hδ, hbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h.eventually_const_lt hbw)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    refine hab.trans_le (ge_of_tendsto (left r hr.1) ?_)
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    exact (hbound ⟨ht.1, ht.2.trans hr.2⟩).le
  · obtain ⟨b, hwb, hba⟩ := exists_between ha
    obtain ⟨δ, hδ, hbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (h.eventually_lt_const hwb)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    refine (le_of_tendsto (left r hr.1) ?_).trans_lt hba
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    exact (hbound ⟨ht.1, ht.2.trans hr.2⟩).le

/-- Adding a perturbation that vanishes in the limit preserves both extended-real limits. -/
private theorem liminf_limsup_eq_of_tendsto_add_zero {ι : Type*} {l : Filter ι} [NeBot l]
    {f g h : ι → EReal} (heq : f =ᶠ[l] g + h) (hh : Tendsto h l (𝓝 0)) :
    liminf f l = liminf g l ∧ limsup f l = limsup g l := by
  rw [liminf_congr heq, limsup_congr heq]
  have hi := hh.liminf_eq
  have hs := hh.limsup_eq
  constructor
  · apply le_antisymm
    · have hle := EReal.liminf_add_le (u := h) (v := g) (f := l)
        (Or.inl (hs.trans_ne EReal.zero_ne_bot)) (Or.inl (hs.trans_ne EReal.zero_ne_top))
      rwa [add_comm h g, hs, zero_add] at hle
    · simpa only [hi, add_zero] using (EReal.le_liminf_add (u := g) (v := h) (f := l))
  · apply le_antisymm
    · have hle := EReal.limsup_add_le (u := g) (v := h) (f := l)
        (Or.inr (hs.trans_ne EReal.zero_ne_top)) (Or.inr (hs.trans_ne EReal.zero_ne_bot))
      rwa [hs, add_zero] at hle
    · simpa only [hi, add_zero] using (EReal.le_limsup_add (u := g) (v := h) (f := l))

/-- Positive finite limiting mass ratios give the same lower and upper local dimensions. -/
private theorem localDim_eq_of_tendsto_ratio [ProperSpace X] {ρ μ : Measure X}
    [IsLocallyFiniteMeasure ρ] [IsLocallyFiniteMeasure μ]
    {x : X} (hρ : x ∈ ρ.support) (hμ : x ∈ μ.support) {w : ℝ≥0∞}
    (hw₀ : w ≠ 0) (hw_top : w ≠ ∞)
    (h : Tendsto (fun r => ρ (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 w)) :
    lowerLocalDim ρ x = lowerLocalDim μ x ∧ upperLocalDim ρ x = upperLocalDim μ x := by
  have hw : w.toReal ≠ 0 := (ENNReal.toReal_pos hw₀ hw_top).ne'
  let ε := fun r : ℝ => Real.log (ρ (ball x r) / μ (ball x r)).toReal / Real.log r
  have hε : Tendsto ε (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hlog := (Real.continuousAt_log hw).tendsto.comp ((ENNReal.tendsto_toReal hw_top).comp h)
    simpa only [ε, Function.comp_apply, div_eq_mul_inv, mul_zero] using
      hlog.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  refine liminf_limsup_eq_of_tendsto_add_zero ?_ (by simpa using (continuous_coe_real_ereal.tendsto 0).comp hε)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  have hρ₀ := (ρ.mem_support_iff_forall x |>.mp hρ _ (ball_mem_nhds x hr)).ne'
  have hμ₀ := (μ.mem_support_iff_forall x |>.mp hμ _ (ball_mem_nhds x hr)).ne'
  have hρt : ρ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have hμt : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  have log_mass {m : ℝ≥0∞} (h₀ : m ≠ 0) (ht : m ≠ ∞) :
      ENNReal.log m = Real.log m.toReal := by
    rw [← ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h₀ ht), ENNReal.ofReal_toReal ht]
  simp only [Pi.add_apply, Function.comp_apply, ε, log_mass hρ₀ hρt, log_mass hμ₀ hμt, ← EReal.coe_div,
    ← EReal.coe_add, ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos hρ₀ hρt).ne'
      (ENNReal.toReal_pos hμ₀ hμt).ne', sub_div, add_sub_cancel]

/-- A bounded density preserves both local dimensions almost everywhere for the weighted
measure. The zero-density set is discarded by the change of measure. -/
theorem ae_localDim_withDensity [ProperSpace X] [SecondCountableTopology X]
    [HasBesicovitchCovering X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hbound : ∀ x, f x ≤ C) :
    ∀ᵐ x ∂(μ.withDensity f),
      lowerLocalDim (μ.withDensity f) x = lowerLocalDim μ x ∧
      upperLocalDim (μ.withDensity f) x = upperLocalDim μ x := by
  let ρ := μ.withDensity f
  have hρ : ρ ≤ C • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ hbound)
  have : IsLocallyFiniteMeasure (C • μ) := ⟨fun x => by
    obtain ⟨U, hU, hfin⟩ := μ.finiteAt_nhds x
    exact ⟨U, hU, by simpa only [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hC.lt_top hfin⟩⟩
  have : IsLocallyFiniteMeasure ρ := Measure.isLocallyFiniteMeasure_of_le hρ
  have hac : ρ ≪ μ := withDensity_absolutelyContinuous μ f
  have h_differentiation := Besicovitch.ae_tendsto_rnDeriv ρ μ
  have h_deriv : ρ.rnDeriv μ =ᵐ[μ] f := Measure.rnDeriv_withDensity μ hf
  have h_pos : ∀ᵐ x ∂ρ, f x ≠ 0 :=
    (ae_withDensity_iff hf).2 (ae_of_all μ fun _ hx => hx)
  filter_upwards [hac.ae_le h_differentiation, hac.ae_le h_deriv, h_pos,
    hac.ae_le μ.support_mem_ae, ρ.support_mem_ae] with x hd he hp hx hxρ
  rw [he] at hd
  exact localDim_eq_of_tendsto_ratio hxρ hx hp (ne_top_of_le_ne_top hC (hbound x))
    (tendsto_ball_ratio hx hd)

end MatrixChaos.Direction
