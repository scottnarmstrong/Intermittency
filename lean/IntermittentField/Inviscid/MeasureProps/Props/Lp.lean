module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import IntermittentField.Inviscid.Measure.Interior.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# `L^p` transfer tools for the properties of the energy measure

`ivprop_lp P p X = (∫⁻ X^p)^{1/p}` is the `L^p(P)` norm of an `ℝ≥0∞`-valued function. The lemmas:
monotonicity, scaling, Minkowski, the transfer of a bound through a limit in a filter
(`ivprop_lp_le_of_tendsto`, used to pass from `A^ν` to the energy measure), the transfer through a
pointwise limit (Fatou, `ivprop_lp_le_of_ae_tendsto`), and `ivprop_ae_zero`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The `L^p(P)` norm of an `ℝ≥0∞`-valued function. -/
@[expose] noncomputable def ivprop_lp (P : Measure Ω) (p : ℝ) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, X ω ^ p ∂P) ^ (1 / p)

theorem ivprop_lp_mono {X Y : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    ivprop_lp P p X ≤ ivprop_lp P p Y :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hω ↦ ENNReal.rpow_le_rpow hω hp.le))
    (by positivity)

theorem ivprop_lp_const_mul {X : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ivprop_lp P p (fun ω ↦ c * X ω) = c * ivprop_lp P p X := by
  unfold ivprop_lp
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem ivprop_lp_add_le {X Y : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) : ivprop_lp P p (fun ω ↦ X ω + Y ω) ≤ ivprop_lp P p X + ivprop_lp P p Y :=
  ENNReal.lintegral_Lp_add_le hX hY hp

/-- **Transfer through a limit in a filter**: if `X ≤ Y_ν + Z_ν` with `‖Y_ν‖_p ≤ ε` and `Z_ν → 0` in
`L^p`, then `‖X‖_p ≤ ε`. -/
theorem ivprop_lp_le_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot] {X : Ω → ℝ≥0∞}
    {Y Z : ι → Ω → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0∞} (hY : ∀ ν, AEMeasurable (Y ν) P)
    (hZ : ∀ ν, AEMeasurable (Z ν) P) (hX : ∀ ν, ∀ᵐ ω ∂P, X ω ≤ Y ν ω + Z ν ω)
    (hε : ∀ ν, ivprop_lp P p (Y ν) ≤ ε)
    (hZ0 : Tendsto (fun ν ↦ ∫⁻ ω, Z ν ω ^ p ∂P) F (𝓝 0)) : ivprop_lp P p X ≤ ε := by
  have hp0 : 0 < p := by linarith
  have hZ1 : Tendsto (fun ν ↦ ivprop_lp P p (Z ν)) F (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp hZ0
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  have h2 := (tendsto_const_nhds (x := ε)).add hZ1
  rw [add_zero] at h2
  refine ge_of_tendsto h2 (Eventually.of_forall fun ν ↦ ?_)
  calc ivprop_lp P p X ≤ ivprop_lp P p (fun ω ↦ Y ν ω + Z ν ω) := ivprop_lp_mono hp0 (hX ν)
    _ ≤ ivprop_lp P p (Y ν) + ivprop_lp P p (Z ν) := ivprop_lp_add_le hp (hY ν) (hZ ν)
    _ ≤ ε + ivprop_lp P p (Z ν) := by gcongr; exact hε ν

/-- **Fatou**: a pointwise a.e. limit of functions of `L^p` norm at most `ε` has `L^p` norm at most `ε`. -/
theorem ivprop_lp_le_of_ae_tendsto {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {ε : ℝ≥0∞}
    (hm : ∀ m, AEMeasurable (X m) P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ X m ω) atTop (𝓝 (Y ω)))
    (h : ∀ m, ivprop_lp P p (X m) ≤ ε) : ivprop_lp P p Y ≤ ε := by
  have h1 : ∀ m, ∫⁻ ω, X m ω ^ p ∂P ≤ ε ^ p := fun m ↦ by
    have := ENNReal.rpow_le_rpow (h m) hp.le
    rwa [ivprop_lp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at this
  have h2 := (ivmeasC_fatou (f := fun m ω ↦ X m ω ^ p) (g := fun ω ↦ Y ω ^ p) (fun m ↦ (hm m).pow_const p)
    (hlim.mono fun ω hω ↦ ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hω) h1).2
  have := ENNReal.rpow_le_rpow h2 (by positivity : 0 ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at this

/-- If `X ≤ c · Y_ν` a.e. and `∫⁻ Y_ν → 0` along a filter, then `X = 0` a.e. -/
theorem ivprop_ae_zero {ι : Type*} {F : Filter ι} [F.NeBot] {X : Ω → ℝ≥0∞} {Y : ι → Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hX : AEMeasurable X P) (hle : ∀ ν, ∀ᵐ ω ∂P, X ω ≤ c * Y ν ω)
    (hY : Tendsto (fun ν ↦ ∫⁻ ω, Y ν ω ∂P) F (𝓝 0)) : ∀ᵐ ω ∂P, X ω = 0 := by
  have h2 := ENNReal.Tendsto.const_mul hY (Or.inr hc : (0 : ℝ≥0∞) ≠ 0 ∨ c ≠ ⊤)
  rw [mul_zero] at h2
  have h3 : ∫⁻ ω, X ω ∂P ≤ 0 := ge_of_tendsto h2 (Eventually.of_forall fun ν ↦ by
    refine (lintegral_mono_ae (hle ν)).trans ?_
    rw [lintegral_const_mul' _ _ hc])
  exact (lintegral_eq_zero_iff' hX).1 (le_antisymm h3 bot_le)

end IntermittentField
