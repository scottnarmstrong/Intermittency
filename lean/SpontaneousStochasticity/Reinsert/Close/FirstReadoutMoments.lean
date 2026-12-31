module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Probability exponents for the first-order energy and Hölder bounds -/

public section

namespace SpontaneousStochasticity.Reinsert

open MeasureTheory
open scoped ENNReal

/-- A nonnegative real moment equals the moment of its extended-real
representation. This is used to combine the oscillation with the load. -/
theorem reinsertion_ofReal_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    MemLp (fun ω => ENNReal.ofReal (f ω)) p μ ∧
      eLpNorm (fun ω => ENNReal.ofReal (f ω)) p μ = eLpNorm f p μ := by
  let F := fun ω => ENNReal.ofReal (f ω)
  have hF := hf.aemeasurable.ennreal_ofReal.aestronglyMeasurable
  have he : ∀ᵐ ω ∂μ, ‖F ω‖ₑ = ‖f ω‖ₑ := by
    filter_upwards [hn] with ω hw
    rw [enorm_eq_self, Real.enorm_eq_ofReal hw]
  have hle := eLpNorm_mono_enorm_ae (p := p) hF (he.mono fun _ hw => hw.le)
  have hge := eLpNorm_mono_enorm_ae (p := p) hf.aestronglyMeasurable (he.mono fun _ hw => hw.ge)
  exact ⟨memLp_iff.mpr (hle.trans_lt hf.eLpNorm_lt_top), le_antisymm hle hge⟩

/-- A finite nonzero probability moment gives pointwise finiteness
almost everywhere for an extended-real observable. -/
theorem reinsertion_readout_ae_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hX : MemLp X p μ) : ∀ᵐ ω ∂μ, X ω < ∞ := by
  have hn := hX.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hX.aestronglyMeasurable] at hn
  simp only [enorm_eq_self] at hn
  have hpos := ENNReal.toReal_pos hp hpt
  have hi : (∫⁻ ω, (X ω) ^ p.toReal ∂μ) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hn
    exact hn rfl
  filter_upwards [ae_lt_top' (hX.aemeasurable.pow_const p.toReal) hi] with ω hw
  by_contra! htop
  rw [top_unique htop, ENNReal.top_rpow_of_pos hpos] at hw
  exact (lt_irrefl ∞) hw

private theorem reinsertion_readout_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} {p q r : ℝ} (hr : 0 < r) (hrp : r < p) (hq : 0 < q)
    (hexp : 1 / r = 1 / p + 1 / q)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    eLpNorm (f * g) (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hp := hr.trans hrp
  have hfg := (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal hq.le, enorm_eq_self, Pi.mul_apply] using
    ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr hrp hexp μ hf.aemeasurable hg.aemeasurable

private theorem reinsertion_readout_ennreal_norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ≥0∞} {X Y : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hX : AEMeasurable X μ) (h : ∀ᵐ ω ∂μ, X ω ≤ C * Y ω) :
    eLpNorm X r μ ≤ C * eLpNorm Y r μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r hX.aestronglyMeasurable
    (by simpa only [enorm_eq_self] using h)

/-- Multiplying the order-ten oscillation and load by the ellipticity
factor at order forty gives the order-eight energy. -/
theorem reinsertion_first_energy_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S O L : Ω → ℝ≥0∞) (D : Ω → ℝ) (C : ℝ≥0∞) (hC : C < ∞)
    (hS : MemLp S 40 μ) (hO : MemLp O 10 μ) (hL : MemLp L 10 μ)
    (hD : AEMeasurable D μ) (hD₀ : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (D ω) ≤ C * S ω * (O ω + L ω)) :
    MemLp D 8 μ ∧ eLpNorm D 8 μ ≤ C * eLpNorm S 40 μ * (eLpNorm O 10 μ + eLpNorm L 10 μ) := by
  have hSum : MemLp (O + L) 10 μ := MemLp.add hO hL
  have hProd : eLpNorm (S * (O + L)) 8 μ ≤ eLpNorm S 40 μ * eLpNorm (O + L) 10 μ := by
    have H := reinsertion_readout_mul (r := 8) (p := 40) (q := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hS) (by simpa only [ENNReal.ofReal_ofNat] using hSum)
    simpa only [ENNReal.ofReal_ofNat] using H
  have hN := reinsertion_readout_ennreal_norm (r := 8) hD.ennreal_ofReal
    (Y := S * (O + L)) (by simpa only [Pi.mul_apply, Pi.add_apply, mul_assoc] using hpt)
  have he : eLpNorm (fun ω => ENNReal.ofReal (D ω)) 8 μ = eLpNorm D 8 μ := by
    have h := hD₀.mono (fun ω hw => (Real.enorm_eq_ofReal hw).symm)
    have hle := eLpNorm_mono_enorm_ae (p := 8) hD.ennreal_ofReal.aestronglyMeasurable
      (by simpa only [enorm_eq_self] using h.mono fun _ hw => hw.le)
    have hge := eLpNorm_mono_enorm_ae (p := 8) (g := fun ω => ENNReal.ofReal (D ω)) hD.aestronglyMeasurable
      (by simpa only [enorm_eq_self] using h.mono fun _ hw => hw.ge)
    exact le_antisymm hle hge
  rw [he] at hN
  have hfin := ENNReal.mul_lt_top hS.eLpNorm_lt_top hSum.eLpNorm_lt_top
  refine ⟨memLp_iff.mpr (hN.trans_lt (ENNReal.mul_lt_top hC (hProd.trans_lt hfin))), hN.trans ?_⟩
  have hadd : eLpNorm (O + L) 10 μ ≤ eLpNorm O 10 μ + eLpNorm L 10 μ := eLpNorm_add_le (by norm_num)
  exact (mul_le_mul_right (hProd.trans (mul_le_mul_right hadd _)) _).trans_eq (by ac_rfl)

/-- The order-fifteen depth factor and order-ten input produce the
order-six Hölder estimate on the child cube. -/
theorem reinsertion_first_holder_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z O L H : Ω → ℝ≥0∞) (C : ℝ≥0∞) (hC : C < ∞)
    (hZ : MemLp Z 15 μ) (hO : MemLp O 10 μ) (hL : MemLp L 10 μ)
    (hH : AEMeasurable H μ)
    (hpt : ∀ᵐ ω ∂μ, H ω ≤ C * Z ω * (O ω + L ω)) :
    MemLp H 6 μ ∧ eLpNorm H 6 μ ≤ C * eLpNorm Z 15 μ * (eLpNorm O 10 μ + eLpNorm L 10 μ) := by
  have hSum : MemLp (O + L) 10 μ := MemLp.add hO hL
  have hProd : eLpNorm (Z * (O + L)) 6 μ ≤ eLpNorm Z 15 μ * eLpNorm (O + L) 10 μ := by
    have Ht := reinsertion_readout_mul (r := 6) (p := 15) (q := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hZ) (by simpa only [ENNReal.ofReal_ofNat] using hSum)
    simpa only [ENNReal.ofReal_ofNat] using Ht
  have hN := reinsertion_readout_ennreal_norm (r := 6) hH (Y := Z * (O + L))
    (by simpa only [Pi.mul_apply, Pi.add_apply, mul_assoc] using hpt)
  have hfin := ENNReal.mul_lt_top hZ.eLpNorm_lt_top hSum.eLpNorm_lt_top
  refine ⟨memLp_iff.mpr (hN.trans_lt (ENNReal.mul_lt_top hC (hProd.trans_lt hfin))), hN.trans ?_⟩
  have hadd : eLpNorm (O + L) 10 μ ≤ eLpNorm O 10 μ + eLpNorm L 10 μ := eLpNorm_add_le (by norm_num)
  exact (mul_le_mul_right (hProd.trans (mul_le_mul_right hadd _)) _).trans_eq (by ac_rfl)

end SpontaneousStochasticity.Reinsert
