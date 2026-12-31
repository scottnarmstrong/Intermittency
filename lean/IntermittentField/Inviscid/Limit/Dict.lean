module

public import IntermittentField.Inviscid.Limit.Linear
public import IntermittentField.Inviscid.Bridge.Cutoff

/-!
# Essential supremum on `□_m` versus supremum on `□̄_m`

For functions continuous on the closed cube the essential supremum over the open cube is the supremum over the
closed cube (an open set of measure zero is empty). This turns statements about `eLpNorm … ⊤` (as in
`IsInviscidLimit`, (e.A.pair), (e.A.osc)) into uniform statements on `□̄_m`, and conversely.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The filter `ν ↓ 0` on positive viscosities is nontrivial. -/
theorem ivlim_neBot : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := by
  refine comap_neBot fun t ht ↦ ?_
  obtain ⟨x, hx⟩ := (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
  exact ⟨⟨x, hx.2⟩, hx.1⟩

/-- A function with `eLpNorm ⊤ ≤ c` on `□_m`, continuous on `□̄_m`, is bounded by `c` on `□̄_m`. -/
theorem ivlim_abs_le_of_linf {m : ℤ} {h : Vec d → ℝ} (hc : ContinuousOn h (closure (cube 0 m))) {c : ℝ}
    (hc0 : 0 ≤ c) (hl : eLpNorm h ⊤ (volume.restrict (cube 0 m)) ≤ ENNReal.ofReal c) :
    ∀ x ∈ closure (cube (0 : Vec d) m), |h x| ≤ c := by
  have hD := cube_isDomain (0 : Vec d) m
  have hae : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |h x| ≤ c := by
    filter_upwards [enorm_ae_le_eLpNormEssSup h (volume.restrict (cube (0 : Vec d) m))] with x hx
    have := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hl)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hc0] at this
  rw [ae_restrict_iff' hD.1.measurableSet] at hae
  have hin : ∀ x ∈ cube (0 : Vec d) m, |h x| ≤ c := by
    have hopen : IsOpen (cube (0 : Vec d) m ∩ (fun x ↦ |h x|) ⁻¹' Ioi c) :=
      (hc.abs.mono subset_closure).isOpen_inter_preimage hD.1 isOpen_Ioi
    have hnull : volume (cube (0 : Vec d) m ∩ (fun x ↦ |h x|) ⁻¹' Ioi c) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
      exact fun hh ↦ absurd (hh hx.1) (not_le.2 hx.2)
    have := (hopen.measure_eq_zero_iff (μ := volume)).1 hnull
    intro x hx
    by_contra hcon
    exact (this.subset ⟨hx, not_le.1 hcon⟩).elim
  have himg : (fun x ↦ |h x|) '' closure (cube (0 : Vec d) m) ⊆ Iic c := by
    refine (hc.abs.image_closure).trans ?_
    exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hin x hx) isClosed_Iic
  exact fun x hx ↦ himg ⟨x, hx, rfl⟩

/-- Conversely, a bound by `c` on `□̄_m` bounds the essential supremum on `□_m`. -/
theorem ivlim_linf_le_of_abs_le {m : ℤ} {h : Vec d → ℝ} (hc : ContinuousOn h (closure (cube 0 m))) {c : ℝ}
    (hb : ∀ x ∈ closure (cube (0 : Vec d) m), |h x| ≤ c) :
    eLpNorm h ⊤ (volume.restrict (cube 0 m)) ≤ ENNReal.ofReal c := by
  have hD := cube_isDomain (0 : Vec d) m
  rw [eLpNorm_exponent_top ((hc.mono subset_closure).aestronglyMeasurable hD.1.measurableSet)]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem hD.1.measurableSet] with x hx
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hb x (subset_closure hx))

end IntermittentField
