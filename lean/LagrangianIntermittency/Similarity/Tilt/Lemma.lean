module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import LagrangianIntermittency.Similarity.Tilt.Basic

/-! # Lemma 4.4: exponential change of measure (`sections/04:66-96`)

`litilt_upper` is (i), Markov's inequality for `Z^p`; `litilt_lower` is (ii), the change of measure
by `Z^t e^{-Λ(t)}` with `t = p + 2s` (see `Tilt/Basic.lean` for the pointwise form of the Markov
bounds under the tilted measure). The moment hypothesis carries `0 < E[Z^t] < ∞`, with moments written
as lintegrals of `ENNReal.ofReal (Z ^ t)`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency.Tilt

/-- Lemma 4.4(i): `log P[Z ≥ e^{xH}] ≤ -(v/2 - δ) p² H + K₀` for `x = F'(p) = β + v p`. -/
theorem litilt_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) (_hZ0 : ∀ ω, 0 ≤ Z ω) {β v t₀ t₁ δ K₀ H p : ℝ}
    (_hv : 0 < v) (ht₀ : 0 < t₀) (_ht : t₀ ≤ t₁) (_hδ : 0 ≤ δ) (_hK : 0 ≤ K₀) (_hH : 0 < H)
    (hmom : ∀ t, t₀ ≤ t → t ≤ t₁ →
      0 < ∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ ∧ ∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ).toReal - (β * t + v / 2 * t ^ 2) * H| ≤
        δ * t ^ 2 * H + K₀)
    (hp : t₀ ≤ p ∧ p ≤ t₁) :
    μ {ω | Real.exp ((β + v * p) * H) ≤ Z ω} ≤
      ENNReal.ofReal (Real.exp (-(v / 2 - δ) * p ^ 2 * H + K₀)) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hp : 0 < p := ht₀.trans_le hp0
  obtain ⟨h0, h1, h2⟩ := hmom p hp0 hp1
  have hM := (ofReal_exp_le_and_le_ofReal_exp h0 h1 h2).2
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun ω ↦ ENNReal.ofReal (Z ω ^ p))
    (hZ.pow_const p).ennreal_ofReal (ENNReal.ofReal (Real.exp ((β + v * p) * H) ^ p))
  have hsub : {ω | Real.exp ((β + v * p) * H) ≤ Z ω} ⊆
      {ω | ENNReal.ofReal (Real.exp ((β + v * p) * H) ^ p) ≤ ENNReal.ofReal (Z ω ^ p)} :=
    fun ω h ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.exp_pos _).le h hp.le)
  have heq : Real.exp (-(v / 2 - δ) * p ^ 2 * H + K₀) * Real.exp ((β + v * p) * H) ^ p =
      Real.exp ((β * p + v / 2 * p ^ 2) * H + (δ * p ^ 2 * H + K₀)) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp ((β + v * p) * H) ^ p))
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [mul_comm _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, heq]
  calc _ * μ _ ≤ _ * μ _ := by gcongr
    _ ≤ _ := hmark
    _ ≤ _ := hM

/-- Lemma 4.4(ii): the lower bound on `P[Z ≥ e^{xH}]` by the change of measure with density
`Z^t e^{-Λ(t)}`, `t = p + 2s`. -/
theorem litilt_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) (hZ0 : ∀ ω, 0 ≤ Z ω) {β v t₀ t₁ δ K₀ H p s : ℝ}
    (hv : 0 < v) (ht₀ : 0 < t₀) (_ht : t₀ ≤ t₁) (hδ : 0 ≤ δ) (_hK : 0 ≤ K₀) (hH : 0 < H)
    (hmom : ∀ t, t₀ ≤ t → t ≤ t₁ →
      0 < ∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ ∧ ∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (Z ω ^ t) ∂μ).toReal - (β * t + v / 2 * t ^ 2) * H| ≤
        δ * t ^ 2 * H + K₀)
    (hp : t₀ ≤ p) (hs : 0 < s) (hps : p + 3 * s ≤ t₁)
    (hcond : 2 * δ * (p + 3 * s) ^ 2 * H + 2 * K₀ + Real.log 4 ≤ v / 2 * s ^ 2 * H) :
    ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
        δ * (p + 2 * s) ^ 2) * H - K₀ - Real.log 2)) ≤
      μ {ω | Real.exp ((β + v * p) * H) ≤ Z ω} := by
  have hp0 : 0 < p := ht₀.trans_le hp
  obtain ⟨hm1, hm2, hm3⟩ := hmom (p + 2 * s - s) (by linarith) (by linarith)
  obtain ⟨hn1, hn2, hn3⟩ := hmom (p + 2 * s) (by linarith) (by linarith)
  obtain ⟨hq1, hq2, hq3⟩ := hmom (p + 2 * s + s) (by linarith) (by linarith)
  have hUm := (ofReal_exp_le_and_le_ofReal_exp hm1 hm2 hm3).2
  have hLt := (ofReal_exp_le_and_le_ofReal_exp hn1 hn2 hn3).1
  have hUp := (ofReal_exp_le_and_le_ofReal_exp hq1 hq2 hq3).2
  -- the pointwise bound integrated against `μ`
  set c₁ := (β + v * p + v * s) * H with hc₁
  set c₃ := (β + v * p + 3 * v * s) * H with hc₃
  have hpt : ∀ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s)) ≤
      (Z ⁻¹' Set.Icc (Real.exp c₁) (Real.exp c₃)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp c₃ ^ (p + 2 * s))) ω +
      ENNReal.ofReal (Real.exp c₃ ^ (-s)) * ENNReal.ofReal (Z ω ^ (p + 2 * s + s)) +
      ENNReal.ofReal (Real.exp c₁ ^ s) * ENNReal.ofReal (Z ω ^ (p + 2 * s - s)) := fun ω ↦ by
    have := litilt_pointwise (hZ0 ω) (Real.exp_pos c₁) (Real.exp_pos c₃) hs
      (t := p + 2 * s) (by linarith)
    exact this
  have hmeas : ∀ r : ℝ, AEMeasurable (fun ω ↦ ENNReal.ofReal (Z ω ^ r)) μ :=
    fun r ↦ (hZ.pow_const r).ennreal_ofReal
  have hint : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s)) ∂μ ≤
      ENNReal.ofReal (Real.exp c₃ ^ (p + 2 * s)) * μ (Z ⁻¹' Set.Icc (Real.exp c₁) (Real.exp c₃)) +
      ENNReal.ofReal (Real.exp c₃ ^ (-s)) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s + s)) ∂μ +
      ENNReal.ofReal (Real.exp c₁ ^ s) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s - s)) ∂μ := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right' _ ((hmeas _).const_mul _), lintegral_add_right' _ ((hmeas _).const_mul _),
      lintegral_const_mul'' _ (hmeas _), lintegral_const_mul'' _ (hmeas _)]
    gcongr
    exact lintegral_indicator_const_le _ _
  have hL : ∀ y : ℝ, Real.exp y / 4 = Real.exp (y - Real.log 4) := fun y ↦ by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hδH : 0 ≤ δ * H := mul_nonneg hδ hH.le
  have ht2 : δ * (p + 2 * s) ^ 2 * H ≤ δ * (p + 3 * s) ^ 2 * H := by
    have : (p + 2 * s) ^ 2 ≤ (p + 3 * s) ^ 2 := by nlinarith
    calc _ = δ * H * (p + 2 * s) ^ 2 := by ring
      _ ≤ δ * H * (p + 3 * s) ^ 2 := by gcongr
      _ = _ := by ring
  have hb : ENNReal.ofReal (Real.exp c₃ ^ (-s)) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s + s)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((β * (p + 2 * s) + v / 2 * (p + 2 * s) ^ 2) * H -
        (δ * (p + 2 * s) ^ 2 * H + K₀)) / 4) := by
    refine (mul_le_mul_right hUp _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul, ← Real.exp_add,
      hL]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [hc₃]
    nlinarith
  have hc : ENNReal.ofReal (Real.exp c₁ ^ s) * ∫⁻ ω, ENNReal.ofReal (Z ω ^ (p + 2 * s - s)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((β * (p + 2 * s) + v / 2 * (p + 2 * s) ^ 2) * H -
        (δ * (p + 2 * s) ^ 2 * H + K₀)) / 4) := by
    refine (mul_le_mul_right hUm _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul, ← Real.exp_add,
      hL]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [hc₁]
    nlinarith
  set e := Real.exp ((β * (p + 2 * s) + v / 2 * (p + 2 * s) ^ 2) * H -
        (δ * (p + 2 * s) ^ 2 * H + K₀)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have h2 : ENNReal.ofReal e ≤ ENNReal.ofReal (Real.exp c₃ ^ (p + 2 * s)) *
      μ (Z ⁻¹' Set.Icc (Real.exp c₁) (Real.exp c₃)) + ENNReal.ofReal (e / 2) := by
    calc _ ≤ _ := hLt
      _ ≤ _ := hint
      _ ≤ _ + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) := by gcongr
      _ = _ := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  have h3 : ENNReal.ofReal (e / 2) ≤ ENNReal.ofReal (Real.exp c₃ ^ (p + 2 * s)) *
      μ (Z ⁻¹' Set.Icc (Real.exp c₁) (Real.exp c₃)) := by
    have := tsub_le_iff_right.2 h2
    rwa [← ENNReal.ofReal_sub _ (by positivity), show e - e / 2 = e / 2 by ring] at this
  have hsub : Z ⁻¹' Set.Icc (Real.exp c₁) (Real.exp c₃) ⊆ {ω | Real.exp ((β + v * p) * H) ≤ Z ω} :=
    fun ω hω ↦ (Real.exp_le_exp.2 (by simp only [hc₁]; nlinarith [mul_pos (mul_pos hv hs) hH])).trans hω.1
  refine le_trans ?_ (μ.mono hsub)
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp c₃ ^ (p + 2 * s)))
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne' ENNReal.ofReal_ne_top).1 ?_
  refine le_trans ?_ h3
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul, ← Real.exp_add,
    he, show ∀ y : ℝ, Real.exp y / 2 = Real.exp (y - Real.log 2) from fun y ↦ by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  simp only [hc₃]
  nlinarith

end LagrangianIntermittency.Tilt
