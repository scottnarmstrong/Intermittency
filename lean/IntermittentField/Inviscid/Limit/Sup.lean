module

public import IntermittentField.Inviscid.Limit.Uniform
public import IntermittentField.Inviscid.Selection.Osc
import IntermittentField.Inviscid.Derivative.Measurable
import IntermittentField.Inviscid.Derivative.Quotient

/-!
# The oscillation is measurable and tends to `0` almost surely (07:111, Step 6)

The supremum over `t, t' ≤ ν` of the `L^∞(□_0)` increments of `u^t` is a supremum over rationals (continuity of
`t ↦ u^t - ℓ_e` into `H¹₀` and lower semicontinuity of the `L^∞` norm), hence measurable in `ω`; it is nondecreasing in `ν`
and its expectation tends to `0`, so it tends to `0` almost surely.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `ω ↦ ‖u^t - u^{t'}‖_{L^∞(□_0)}` is measurable. -/
theorem ivlim_measurable_diff (e : Vec d) (t t' : {v : ℝ // 0 < v}) :
    Measurable fun ω : ℤ → ShellField d ↦ ivselA_linf (ivderiv_w e ω t.1 - ivderiv_w e ω t'.1) := by
  let _ : MeasurableSpace (ZeroTraceSobolev (cube (0 : Vec d) 0)) := borel _
  have : BorelSpace (ZeroTraceSobolev (cube (0 : Vec d) 0)) := ⟨rfl⟩
  have hw (s : {v : ℝ // 0 < v}) : Measurable fun ω : ℤ → ShellField d ↦ ivderiv_w e ω s.1 :=
    (ivderiv_measurable_w e).measurable.comp (measurable_const.prodMk measurable_id)
  have hlsc : LowerSemicontinuous (ivselA_linf (d := d)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro m
    exact (ivselA_isClosed_linf (volume.restrict (cube (0 : Vec d) 0)) m).preimage
      (ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) 0)).continuous
  exact hlsc.measurable.comp ((hw t).sub (hw t'))

/-- Approximation from below of a positive real by positive rationals. -/
private theorem ivlim_rat_seq {t : ℝ} (ht : 0 < t) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < t) ∧ Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
  have h : ∀ n : ℕ, ∃ r : ℚ, max (t - 1 / ((n : ℝ) + 1)) (t / 2) < r ∧ (r : ℝ) < t := fun n ↦ by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (max_lt (by linarith) (by linarith))
  choose q hq1 hq2 using h
  refine ⟨q, fun n ↦ ⟨?_, hq2 n⟩, ?_⟩
  · linarith [(le_max_right (t - 1 / ((n : ℝ) + 1)) (t / 2)).trans_lt (hq1 n)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ t)
      ?_ tendsto_const_nhds (fun n ↦ ((le_max_left _ _).trans_lt (hq1 n)).le) (fun n ↦ (hq2 n).le)
    simpa [one_div] using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- The oscillation is the supremum over rational viscosities. -/
private theorem ivlim_osc_eq (e : Vec d) (ω : ℤ → ShellField d) (ν : ℝ) :
    ivlim_osc 0 e ω ν = ⨆ (q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ ν}) (q' : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ ν}),
      ivselA_linf (ivderiv_w e ω q.1 - ivderiv_w e ω q'.1) := by
  refine le_antisymm (iSup₂_le fun t t' ↦ iSup_le fun ht ↦ ?_) (iSup₂_le fun q q' ↦ ?_)
  · rw [show eLpNorm (fun x ↦ ivlim_sol 0 e ω t x - ivlim_sol 0 e ω t' x) ⊤ (volume.restrict (cube 0 0)) =
      ivselA_linf (ivderiv_w e ω t.1 - ivderiv_w e ω t'.1) from ivselA_eLpNorm_diff e ω t t']
    obtain ⟨a, ha, hat⟩ := ivlim_rat_seq t.2
    obtain ⟨b, hb, hbt⟩ := ivlim_rat_seq t'.2
    set S : ℝ≥0∞ := ⨆ (q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ ν}) (q' : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ ν}),
      ivselA_linf (ivderiv_w e ω q.1 - ivderiv_w e ω q'.1)
    have hcl : IsClosed {z : ZeroTraceSobolev (cube (0 : Vec d) 0) | ivselA_linf z ≤ S} :=
      (ivselA_isClosed_linf (volume.restrict (cube (0 : Vec d) 0)) S).preimage
        (ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) 0)).continuous
    have hmem : ivderiv_w e ω t.1 - ivderiv_w e ω t'.1 ∈ {z | ivselA_linf z ≤ S} := by
      refine hcl.mem_of_tendsto (b := atTop) (f := fun n ↦ ivderiv_w e ω (a n) - ivderiv_w e ω (b n)) ?_
        (Eventually.of_forall fun n ↦ ?_)
      · exact ((ivderiv_continuousAt_w e ω t.2).tendsto.comp hat).sub
          ((ivderiv_continuousAt_w e ω t'.2).tendsto.comp hbt)
      · exact le_iSup₂ (f := fun q q' : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ ν} ↦
          ivselA_linf (ivderiv_w e ω q.1 - ivderiv_w e ω q'.1))
          ⟨a n, (ha n).1, ((ha n).2.le).trans ht.1⟩ ⟨b n, (hb n).1, ((hb n).2.le).trans ht.2⟩
    exact hmem
  · exact (le_of_eq (ivselA_eLpNorm_diff e ω ⟨q.1, q.2.1⟩ ⟨q'.1, q'.2.1⟩).symm).trans
      (ivlim_le_osc (ξ := e) (m := 0) (t := ⟨q.1, q.2.1⟩) (t' := ⟨q'.1, q'.2.1⟩) ⟨q.2.2, q'.2.2⟩)

/-- `ω ↦ sup_{t,t' ≤ ν} ‖u^t - u^{t'}‖_{L^∞(□_0)}` is measurable. -/
theorem ivlim_measurable_osc (e : Vec d) (ν : ℝ) : Measurable fun ω : ℤ → ShellField d ↦ ivlim_osc 0 e ω ν := by
  simp only [ivlim_osc_eq]
  exact Measurable.iSup fun q ↦ Measurable.iSup fun q' ↦ ivlim_measurable_diff e ⟨q.1, q.2.1⟩ ⟨q'.1, q'.2.1⟩

theorem ivlim_osc_mono (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d) {ν ν' : ℝ} (h : ν ≤ ν') :
    ivlim_osc m e ω ν ≤ ivlim_osc m e ω ν' :=
  iSup₂_le fun _ _ ↦ iSup_le fun ht ↦ ivlim_le_osc ⟨ht.1.trans h, ht.2.trans h⟩

/-- Measurable, nondecreasing functions of `ν` whose integrals tend to `0` tend to `0` almost surely. -/
theorem ivlim_ae_tendsto_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : ℝ → Ω → ℝ≥0∞)
    (hm : ∀ ν, 0 < ν → Measurable (S ν)) (hmono : ∀ ν ν' ω, ν ≤ ν' → S ν ω ≤ S ν' ω)
    (hint : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, S ν.1 ω ∂P) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ S ν.1 ω) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have := ivlim_neBot
  have hε : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ > 0 := fun n ↦
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  choose ν₀ hν₀ using fun n : ℕ ↦ (hint.eventually (gt_mem_nhds (hε n))).exists
  have hεt : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp
  have hlim : Tendsto (fun n ↦ ∫⁻ ω, S (ν₀ n).1 ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt (fun _ ↦ zero_le) fun n ↦ (hν₀ n).le
  have h0 : ∫⁻ ω, liminf (fun n ↦ S (ν₀ n).1 ω) atTop ∂P = 0 :=
    le_antisymm ((lintegral_liminf_le fun n ↦ hm _ (ν₀ n).2).trans_eq hlim.liminf_eq) zero_le
  have hae := (lintegral_eq_zero_iff (Measurable.liminf fun n ↦ hm _ (ν₀ n).2)).1 h0
  filter_upwards [hae] with ω hω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε0 ↦ ?_
  obtain ⟨n, hn⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) (b := ε)
    (by rw [show liminf (fun n ↦ S (ν₀ n).1 ω) atTop = 0 from hω]; exact hε0)).exists
  filter_upwards [tendsto_comap.eventually (Ioc_mem_nhdsGT (ν₀ n).2)] with ν hν
  exact (hmono _ _ ω hν.2).trans hn.le

/-- (e.A.osc) at `m = 0` gives `sup_{t,t' ≤ ν} ‖u^t - u^{t'}‖_{L^∞(□_0)} → 0` almost surely (07:111). -/
theorem ivlim_ae_tendsto_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, 0 < s₀ → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) → ∀ ξ : Vec d,
      ∀ᵐ ω ∂M.P.toMeasure,
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ivlim_osc 0 ξ ω ν.1) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  obtain ⟨γA, hγA, h⟩ := ivselA_osc d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot s₀ hs₀ hlim ξ ↦ ?_⟩
  obtain ⟨κ', C, hκ, hC, hb⟩ := h γ hγ hle
  have hP := hb M hM hrot s₀ hlim ξ
  refine ivlim_ae_tendsto_of_lintegral (fun ν ω ↦ ivlim_osc 0 ξ ω ν)
    (fun ν _ ↦ ivlim_measurable_osc ξ ν) (fun ν ν' ω h ↦ ivlim_osc_mono 0 ξ ω h) ?_
  have hB : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ENNReal.ofReal (C * vecNorm ξ * (ν.1 / s₀) ^ κ'))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have hc0 : ContinuousAt (fun x : ℝ ↦ C * vecNorm ξ * (x / s₀) ^ κ') 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const s₀).rpow_const (Or.inr hκ.1.le))
    have h1 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ C * vecNorm ξ * (ν.1 / s₀) ^ κ')
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (C * vecNorm ξ * (0 / s₀) ^ κ')) :=
      hc0.tendsto.comp (tendsto_comap.mono_right nhdsWithin_le_nhds)
    have := ENNReal.tendsto_ofReal h1
    simpa [Real.zero_rpow hκ.1.ne'] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [tendsto_comap.eventually (Ioc_mem_nhdsGT hs₀)] with ν hν
  have := hP ν hν.2 1 le_rfl
  simpa [ENNReal.rpow_one, ivlim_osc, ivlim_sol] using this

end IntermittentField
