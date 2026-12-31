module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Convergence of `L^p` norms from an `L^p`-small difference (08:3-39, used for (e.ex.limit))

If `f ν → g` in `L^p` (`1 ≤ p`) for nonnegative a.e. measurable functions and `∫ g^p < ∞`, then
`∫ (f ν)^p → ∫ g^p` (Minkowski in both directions).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- `L^p`-norms converge when the difference tends to `0` in `L^p`. -/
theorem exconv_tendsto_lintegral_rpow {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : ∀ ν, AEMeasurable (f ν) μ) (hg : AEMeasurable g μ) (hf0 : ∀ ν ω, 0 ≤ f ν ω)
    (hg0 : ∀ ω, 0 ≤ g ω) (hfin : ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ < ⊤)
    (hlim : Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (|f ν ω - g ω| ^ p) ∂μ) F (𝓝 0)) :
    Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (f ν ω ^ p) ∂μ) F (𝓝 (∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ)) := by
  have hp0 : 0 < p := by linarith
  set X : ι → Ω → ℝ≥0∞ := fun ν ω ↦ ENNReal.ofReal (f ν ω) with hXd
  set Y : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (g ω) with hYd
  set D : ι → Ω → ℝ≥0∞ := fun ν ω ↦ ENNReal.ofReal |f ν ω - g ω| with hDd
  have hpw : ∀ (x : ℝ), 0 ≤ x → ENNReal.ofReal (x ^ p) = ENNReal.ofReal x ^ p := fun x hx ↦
    (ENNReal.ofReal_rpow_of_nonneg hx hp0.le).symm
  have hX : ∀ ν, AEMeasurable (X ν) μ := fun ν ↦ (hf ν).ennreal_ofReal
  have hY : AEMeasurable Y μ := hg.ennreal_ofReal
  have hD : ∀ ν, AEMeasurable (D ν) μ := fun ν ↦ (continuous_abs.measurable.comp_aemeasurable ((hf ν).sub hg)).ennreal_ofReal
  have h1 : ∀ ν ω, X ν ω ≤ Y ω + D ν ω := fun ν ω ↦ by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [le_abs_self (f ν ω - g ω)]
  have h2 : ∀ ν ω, Y ω ≤ X ν ω + D ν ω := fun ν ω ↦ by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith [neg_abs_le (f ν ω - g ω)]
  have hfin' : ∫⁻ ω, Y ω ^ p ∂μ < ⊤ := by
    simpa only [hYd, ← hpw _ (hg0 _)] using hfin
  have hlim' : Tendsto (fun ν ↦ ∫⁻ ω, D ν ω ^ p ∂μ) F (𝓝 0) := by
    simpa only [hDd, ← hpw _ (abs_nonneg _)] using hlim
  have hq : (1 / p) ≠ 0 := by positivity
  set a : ℝ≥0∞ := (∫⁻ ω, Y ω ^ p ∂μ) ^ (1 / p) with ha
  have haf : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin'.ne
  have hδ : Tendsto (fun ν ↦ (∫⁻ ω, D ν ω ^ p ∂μ) ^ (1 / p)) F (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hlim'
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity)] at this
  have hup : ∀ ν, (∫⁻ ω, X ν ω ^ p ∂μ) ^ (1 / p) ≤ a + (∫⁻ ω, D ν ω ^ p ∂μ) ^ (1 / p) := fun ν ↦ by
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
      ENNReal.rpow_le_rpow (h1 ν ω) hp0.le) (by positivity)) (ENNReal.lintegral_Lp_add_le hY (hD ν) hp)
  have hlo : ∀ ν, a ≤ (∫⁻ ω, X ν ω ^ p ∂μ) ^ (1 / p) + (∫⁻ ω, D ν ω ^ p ∂μ) ^ (1 / p) := fun ν ↦ by
    refine le_trans ?_ (ENNReal.lintegral_Lp_add_le (hX ν) (hD ν) hp)
    exact ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
      ENNReal.rpow_le_rpow (h2 ν ω) hp0.le) (by positivity)
  have hn : Tendsto (fun ν ↦ (∫⁻ ω, X ν ω ^ p ∂μ) ^ (1 / p)) F (𝓝 a) := by
    have h3 : Tendsto (fun ν ↦ a + (∫⁻ ω, D ν ω ^ p ∂μ) ^ (1 / p)) F (𝓝 a) := by
      simpa using tendsto_const_nhds.add hδ
    have h4 : Tendsto (fun ν ↦ a - (∫⁻ ω, D ν ω ^ p ∂μ) ^ (1 / p)) F (𝓝 a) := by
      simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := a)) hδ (Or.inl haf)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h4 h3
      (fun ν ↦ tsub_le_iff_right.2 (hlo ν)) hup
  have := ((ENNReal.continuous_rpow_const (y := p)).tendsto a).comp hn
  rw [ha, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
  simp only [hXd, hYd, ← hpw _ (hg0 _)] at this
  refine this.congr fun ν ↦ ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  exact lintegral_congr fun ω ↦ (hpw _ (hf0 ν ω)).symm

end IntermittentField
