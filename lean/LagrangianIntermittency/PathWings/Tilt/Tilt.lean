module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import LagrangianIntermittency.Similarity.Tilt.Lemma
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Lemma 4.4 for `ℝ≥0∞`-valued observables, and `(e.sim.input)` (`sections/04:98-110`)

The path observables take values in `ℝ≥0∞` (`𝖬*`, `A_τ`). `ljwing_tail_bounds` turns the moment
bounds `(e.sim.input)`, `|log 𝔼[Z^t] − F(t) H| ≤ C t² (1 + H/h)` for `t₀ ≤ t ≤ 2p`, into the two tail
bounds of Lemma 4.4 with `δ = C/h` and `K₀ = 4 C p²` (Step 2 of the proof of Theorem 3.11), for a
probability measure `ν` and an a.e. measurable `Obs : Y → ℝ≥0∞`; `ν`-a.e. finiteness of `Obs` follows
from the finiteness of one moment. -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {Obs : Y → ℝ≥0∞}

/-- A random variable with a finite moment of positive order is a.e. finite. -/
theorem ljwing_ae_ne_top (hO : AEMeasurable Obs ν) {t : ℝ} (ht : 0 < t)
    (hfin : ∫⁻ y, Obs y ^ t ∂ν < ⊤) : ∀ᵐ y ∂ν, Obs y ≠ ⊤ := by
  filter_upwards [ae_lt_top' (hO.pow_const t) hfin.ne] with y hy
  exact (ENNReal.rpow_lt_top_iff_of_pos ht |>.1 hy).ne

/-- Step 2 of the proof of Theorem 3.11: `(e.sim.input)` on `[t₀, 2p]` gives both tail bounds with
`δ = C/h`, `K₀ = 4 C p²`; `x = β + v p` and the level is `e^{xH}`. -/
theorem ljwing_tail_bounds [IsProbabilityMeasure ν] (hO : AEMeasurable Obs ν)
    {β v t₀ C h H p : ℝ} (hv : 0 < v) (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hh : 0 < h) (hH : 0 < H)
    (hp : t₀ ≤ p)
    (hsim : ∀ t, t₀ ≤ t → t ≤ 2 * p →
      0 < ∫⁻ y, Obs y ^ t ∂ν ∧ ∫⁻ y, Obs y ^ t ∂ν < ⊤ ∧
      |Real.log (∫⁻ y, Obs y ^ t ∂ν).toReal - (β * t + v / 2 * t ^ 2) * H| ≤
        C * t ^ 2 * (1 + H / h)) :
    ν {y | ENNReal.ofReal (Real.exp ((β + v * p) * H)) ≤ Obs y} ≤
        ENNReal.ofReal (Real.exp (-(v / 2 - C / h) * p ^ 2 * H + 4 * C * p * p)) ∧
      ∀ s : ℝ, 0 < s → 3 * s ≤ p →
        2 * (C / h) * (p + 3 * s) ^ 2 * H + 2 * (4 * C * p * p) + Real.log 4 ≤ v / 2 * s ^ 2 * H →
        ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
          C / h * (p + 2 * s) ^ 2) * H - 4 * C * p * p - Real.log 2)) ≤
        ν {y | ENNReal.ofReal (Real.exp ((β + v * p) * H)) ≤ Obs y} := by
  have hp0 : 0 < p := ht₀.trans_le hp
  have hmom : ∀ t, t₀ ≤ t → t ≤ 2 * p →
      0 < ∫⁻ y, Obs y ^ t ∂ν ∧ ∫⁻ y, Obs y ^ t ∂ν < ⊤ ∧
      |Real.log (∫⁻ y, Obs y ^ t ∂ν).toReal - (β * t + v / 2 * t ^ 2) * H| ≤
        C / h * t ^ 2 * H + 4 * C * p * p := fun t h1 h2 ↦ by
    obtain ⟨a, b, c⟩ := hsim t h1 h2
    refine ⟨a, b, c.trans ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans h1
    have : C * t ^ 2 ≤ 4 * C * p * p :=
      calc C * t ^ 2 ≤ C * (2 * p) ^ 2 := by gcongr
        _ = _ := by ring
    calc C * t ^ 2 * (1 + H / h) = C * t ^ 2 + C / h * t ^ 2 * H := by ring
      _ ≤ _ := by linarith
  have hδ : 0 ≤ C / h := div_nonneg hC hh.le
  have hK : 0 ≤ 4 * C * p * p := by positivity
  -- pass to the real-valued observable `(Obs ·).toReal`
  have hae := ljwing_ae_ne_top hO ht₀ (hmom t₀ le_rfl (by linarith)).2.1
  have hint : ∀ t, t₀ ≤ t →
      ∫⁻ y, ENNReal.ofReal ((Obs y).toReal ^ t) ∂ν = ∫⁻ y, Obs y ^ t ∂ν :=
    fun t h1 ↦ lintegral_congr_ae (hae.mono fun y hy ↦ by
      simp only
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (ht₀.le.trans h1),
        ENNReal.ofReal_toReal hy])
  have hset : {y | ENNReal.ofReal (Real.exp ((β + v * p) * H)) ≤ Obs y} =ᵐ[ν]
      {y | Real.exp ((β + v * p) * H) ≤ (Obs y).toReal} :=
    Filter.eventuallyEqSet_iff.2 (hae.mono fun y hy ↦ ENNReal.ofReal_le_iff_le_toReal hy)
  rw [measure_congr hset]
  exact ⟨Tilt.litilt_upper ν hO.ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg) hv ht₀
      (t₁ := 2 * p) (by linarith) hδ hK hH (fun t h1 h2 ↦ by rw [hint t h1]; exact hmom t h1 h2)
      ⟨hp, by linarith⟩,
    fun s hs hs3 hcond ↦ Tilt.litilt_lower ν hO.ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg) hv ht₀
      (t₁ := 2 * p) (by linarith) hδ hK hH (fun t h1 h2 ↦ by rw [hint t h1]; exact hmom t h1 h2) hp
      hs (by linarith) hcond⟩

end LagrangianIntermittency.PathWings
