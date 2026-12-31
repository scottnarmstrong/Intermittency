module

public import SpontaneousStochasticity.Interfaces.Chain
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Chain.Annealed
import SpontaneousStochasticity.Chain.Limit
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # The annealed directional lower tail at zero viscosity -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- The directional lower bound in Proposition `p.tails(iv)`. Uses `t.selection` as a hypothesis. -/
theorem tailsIvStmt_cond (h_selection : Interfaces.Selectroot.selectionStmt) :
    Interfaces.Chain.tailsIvStmt := by
  intro d hd cstar hcstar
  obtain ⟨gA, C, b₀, v, _, _, _, hC, hb, hv, _, _, _, _, _, hAnnealed⟩ := chainAnnealed d hd cstar hcstar
  obtain ⟨gS, hSelect⟩ := h_selection d hd cstar hcstar
  let g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32} :=
    ⟨min gA.1 gS.1, lt_min gA.2.1 gS.2.1, (min_le_left _ _).trans gA.2.2⟩
  refine ⟨g, C, b₀, v, hC, hb, hv, ?_⟩
  intro gamma hg P hP gr viscous hvis A hAr L hL hMeas D avg e he T hT
  have hgA : 0 < gamma ∧ gamma ≤ gA.1 := ⟨hg.1, hg.2.trans (min_le_left _ _)⟩
  have hgS : 0 < gamma ∧ gamma ≤ gS.1 := ⟨hg.1, hg.2.trans (min_le_right _ _)⟩
  obtain ⟨selectedν, hSelν, A₀, hA₀r, selected, hSel, _, _⟩ := hSelect gamma hgS P hP
  let Lν (n : ℕ) (j : A) := viscous ⟨j.1, hAr j.2⟩ (chainViscosity n)
  have hν (n : ℕ) : @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (Lν n)) := chain_measurable_viscous hd gr hvis hAr (chainViscosity n)
  have hMeas' := chain_measurable_limit hd gr hvis hL
  let avgν (n : ℕ) := annealedPathLaw P hL.2.1 hL.2.2.1 (Lν n) (hν n)
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg.1)
  have hIdent (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) :
      viscous j nu = selectedν j nu :=
    Viscous.isViscousPathFamily_unique hd (hvis j nu) (hSelν j nu)
  have hA₀ae : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      (j : ShellSequence d) ∈ A₀ := by
    refine (ae_restrict_iff_subtype hL.2.1).mp ?_
    have h := (mem_ae_iff_prob_eq_one hSel.2.1).mpr hSel.2.2.1
    exact (ae_mono Measure.restrict_le_self) h
  have ht : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      Tendsto (fun n => Lν n j 0) atTop (𝓝 (L j 0)) := by
    filter_upwards [hA₀ae] with j hj
    have hselected : Tendsto (fun n => Lν n j 0) atTop (𝓝 (selected ⟨j.1, hj⟩ 0)) := by
      have h := chain_quenched_tendsto hSel ⟨j.1, hj⟩ 0
      simpa only [Lν, hIdent] using h
    have heq : selected ⟨j.1, hj⟩ 0 = L j 0 :=
      tendsto_nhds_unique hselected (chain_quenched_tendsto hL j 0)
    rwa [heq] at hselected
  have hlim : Tendsto avgν atTop (𝓝 avg) :=
    chain_annealed_tendsto P hL.2.1 hL.2.2.1 Lν L hν hMeas' ht
  let S := chainDirectionalEvent e T (v * D * T)
  have hpos : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-C * D * T)) ≤
      (avgν n).toMeasure S := by
    filter_upwards [tendsto_chainViscosity.eventually_lt_const hD] with n hn
    have h := hAnnealed hgA hP (chainViscosity n) hn.le A hAr hL.2.1 hL.2.2.1 (Lν n)
      (fun j => hvis ⟨j.1, hAr j.2⟩ (chainViscosity n)) (hν n) e he T hT
    exact h.1.trans h.2
  exact (le_limsup_of_frequently_le hpos.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isClosed_chainDirectionalEvent e T (v * D * T)))

end SpontaneousStochasticity.Chain
