module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! A strict loss of mean after removal of rare events implies a zero limit. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Energy

/-- Bounded past weights allow a strict bound on truncated transition means to pass to
the diagonal limit without a uniform integrability hypothesis. -/
theorem ae_zero_of_truncated_contraction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hU : ∀ n, Measurable (U n)) (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (L ω)))
    {c : ℝ≥0∞} (hc : c < 1)
    (hcontract : ∀ s : ℕ, ∃ G : ℕ → Set Ω,
      (∀ n, MeasurableSet (G n)) ∧ Tendsto (fun n => P (G n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n →
        (∫⁻ ω, (G n)ᶜ.indicator (fun ω =>
          ENNReal.ofReal ((1 + max (U s ω) 0)⁻¹ * U (s + n) ω)) ω ∂P) ≤
          (∫⁻ ω, ENNReal.ofReal ((1 + max (U s ω) 0)⁻¹ * U s ω) ∂P) * c) :
    ∀ᵐ ω ∂P, L ω = 0 := by
  let w (z : ℝ) : ℝ := (1 + max z 0)⁻¹
  have hw : Continuous w := by
    exact (continuous_const.add (continuous_id.max continuous_const)).inv₀
      (fun z => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (le_max_right z 0)))
  let q (z : ℝ) := ENNReal.ofReal (w z * z)
  have hq : Continuous q := ENNReal.continuous_ofReal.comp (hw.mul continuous_id)
  have hq1 (z : ℝ) : q z ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change (1 + max z 0)⁻¹ * z ≤ 1
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity), one_mul]
    linarith [le_max_left z 0]
  have haL : AEMeasurable L P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hU n).aemeasurable) hL
  have hlim (s : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (w (U s ω) * L ω) ∂P) ≤ (∫⁻ ω, q (U s ω) ∂P) * c := by
    obtain ⟨G, hG, hsmall, hineq⟩ := hcontract s
    have him : TendstoInMeasure P (fun n => (G n).indicator (fun _ => (1 : ℝ))) atTop 0 := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
        (fun _ => bot_le) fun n => measure_mono ?_
      intro ω hω
      by_contra hn
      have hh : ε ≤ 0 := by simpa [indicator_of_notMem hn] using hω
      exact hε.not_ge hh
    obtain ⟨k, hk, hsub⟩ := him.exists_seq_tendsto_ae
    let V (n : ℕ) (ω : Ω) :=
      (G (k n))ᶜ.indicator (fun z => ENNReal.ofReal (w (U s z) * U (s + k n) z)) ω
    have hV (n : ℕ) : Measurable (V n) :=
      (((hw.measurable.comp (hU s)).mul (hU (s + k n))).ennreal_ofReal).indicator (hG _).compl
    have hVlim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop
        (𝓝 (ENNReal.ofReal (w (U s ω) * L ω))) := by
      filter_upwards [hL, hsub] with ω hl he
      have havoid : ∀ᶠ n in atTop, ω ∈ (G (k n))ᶜ := by
        have hsmall' := he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        filter_upwards [hsmall'] with n hn
        intro hmem
        simp [indicator_of_mem hmem] at hn
      have hs : Tendsto (fun n => s + k n) atTop atTop :=
        tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hk.tendsto_atTop
      apply ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp
        (tendsto_const_nhds.mul (hl.comp hs))).congr'
      filter_upwards [havoid] with n hn
      change ENNReal.ofReal (w (U s ω) * U (s + k n) ω) = V n ω
      dsimp only [V]
      rw [indicator_of_mem hn]
    calc
      _ = ∫⁻ ω, liminf (fun n => V n ω) atTop ∂P :=
        lintegral_congr_ae (hVlim.mono fun ω hω => hω.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, V n ω ∂P) atTop := lintegral_liminf_le hV
      _ ≤ _ := liminf_le_of_frequently_le' <| Eventually.frequently <| by
        filter_upwards [hk.tendsto_atTop.eventually_ge_atTop 1] with n hn
        exact hineq _ hn
  have hl' : ∀ᵐ ω ∂P, Tendsto (fun n => q (U n ω)) atTop (𝓝 (q (L ω))) :=
    hL.mono fun ω hω => (hq.tendsto _).comp hω
  have hdct : Tendsto (fun n => ∫⁻ ω, q (U n ω) ∂P) atTop (𝓝 (∫⁻ ω, q (L ω) ∂P)) :=
    tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun n => hq.measurable.comp (hU n)) (.of_forall fun _ => .of_forall fun _ => hq1 _)
      (by simp) hl'
  have hWlim : ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (w (U n ω) * L ω)) atTop
      (𝓝 (q (L ω))) := hL.mono fun ω ht =>
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hw.tendsto _).comp ht).mul tendsto_const_nhds)
  let M := ∫⁻ ω, q (L ω) ∂P
  have hM : M ≤ M * c := calc
    M = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (w (U n ω) * L ω)) atTop ∂P :=
      lintegral_congr_ae (hWlim.mono fun ω ht => ht.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (w (U n ω) * L ω) ∂P) atTop :=
      lintegral_liminf_le' fun n => ((hw.measurable.comp (hU n)).aemeasurable.mul haL).ennreal_ofReal
    _ ≤ liminf (fun n => (∫⁻ ω, q (U n ω) ∂P) * c) atTop :=
      Filter.liminf_le_liminf (.of_forall hlim)
    _ = _ := (ENNReal.Tendsto.mul_const hdct (Or.inr hc.ne_top)).liminf_eq
  have hM' : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    simpa [M] using (lintegral_mono fun ω => hq1 (L ω) : (∫⁻ ω, q (L ω) ∂P) ≤ ∫⁻ _ , 1 ∂P))
  have hz : M = 0 := by
    by_contra hn
    have hm := (ENNReal.mul_le_mul_iff_right hn hM').mp (by simpa only [mul_one] using hM :
      M * 1 ≤ M * c)
    exact hc.not_ge hm
  have hL0 : ∀ᵐ ω ∂P, 0 ≤ L ω := hL.mono fun ω hω =>
    ge_of_tendsto hω (.of_forall fun n => hU0 n ω)
  filter_upwards [(lintegral_eq_zero_iff' (hq.measurable.comp_aemeasurable haL)).mp hz, hL0]
    with ω hω h0
  have hprod : w (L ω) * L ω ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
  have hp : 0 < w (L ω) := by dsimp [w]; positivity
  exact (nonpos_of_mul_nonpos_right hprod hp).antisymm h0

end MatrixChaos.Energy
