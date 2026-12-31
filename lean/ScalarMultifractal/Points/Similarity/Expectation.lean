module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# From comparisons off small events to comparisons in one realization and in mean

Source: `sections/08-points.tex:50, 56` (proof of Proposition 8.1). Two sequences `E_N`, `X_N` are comparable, up to a
power of `N` and an error `3^{-3N/8} T`, off events of probability at most `C 3^{-2N}`; `E_N` is at most `T` with
`T ∈ L²`, `X_N ≤ C 3^N`, and `3^{N/4} E_N → ∞` on an event of positive probability. Then the comparison holds, without
the error, almost surely on this event for all large `N`, and for the expectations for all large `N`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Points

/-- Removal of the error from the two comparisons. -/
private theorem compare_of_error {D W W' : ℝ} (hW : 1 ≤ D) (hDW : 2 * D ≤ W) (hW' : W' = W⁻¹) {G : ℝ}
    {E X δ : ℝ≥0∞} (hE : E ≠ ⊤) (h1 : X ≤ ENNReal.ofReal D * (ENNReal.ofReal G * E + δ))
    (h2 : ENNReal.ofReal G * E ≤ ENNReal.ofReal D * (X + δ))
    (h3 : 2 * (ENNReal.ofReal D * δ) ≤ ENNReal.ofReal G * E) :
    ENNReal.ofReal (W' * G) * E ≤ X ∧ X ≤ ENNReal.ofReal (W * G) * E := by
  have hW0 : 0 < W := by linarith
  have h2D : 2 * ENNReal.ofReal D ≤ ENNReal.ofReal W := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hDW
  have hGt : ENNReal.ofReal G * E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
  constructor
  · have key : ENNReal.ofReal G * E ≤ ENNReal.ofReal W * X := by
      refine le_trans ?_ (mul_le_mul' h2D le_rfl)
      refine (ENNReal.add_le_add_iff_right hGt).1 ?_
      calc ENNReal.ofReal G * E + ENNReal.ofReal G * E
          ≤ ENNReal.ofReal D * (X + δ) + ENNReal.ofReal D * (X + δ) := add_le_add h2 h2
        _ = 2 * ENNReal.ofReal D * X + 2 * (ENNReal.ofReal D * δ) := by ring
        _ ≤ _ := by gcongr
    rw [ENNReal.ofReal_mul (by rw [hW']; positivity), hW', ENNReal.ofReal_inv_of_pos hW0, mul_assoc]
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hW0).ne' ENNReal.ofReal_ne_top).2 key
  · rw [ENNReal.ofReal_mul hW0.le, mul_assoc]
    refine h1.trans (le_trans ?_ (mul_le_mul' h2D le_rfl))
    have hD1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := ENNReal.one_le_ofReal.2 hW
    calc ENNReal.ofReal D * (ENNReal.ofReal G * E + δ)
        = ENNReal.ofReal D * (ENNReal.ofReal G * E) + ENNReal.ofReal D * δ := mul_add _ _ _
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal G * E) + ENNReal.ofReal D * (ENNReal.ofReal G * E) := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal D * δ ≤ 2 * (ENNReal.ofReal D * δ) := le_mul_of_one_le_left' one_le_two
            _ ≤ ENNReal.ofReal G * E := h3
            _ ≤ _ := le_mul_of_one_le_left' hD1
      _ = _ := by ring

/-- A power is absorbed by the exponential. -/
private theorem eventually_error_le (C L K : ℝ) : ∀ᶠ N : ℕ in atTop,
    2 * (C * ((N : ℝ) + 2 + 3) ^ L * (K * (3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2))))) ≤ (3 : ℝ) ^ (-(((N : ℝ) + 2) / 4)) := by
  have hx : Tendsto (fun N : ℕ ↦ (N : ℝ) + 2 + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb : 0 < 1 / 8 * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero L _ hb).comp hx).const_mul (2 * C * K * (3 : ℝ) ^ (3 / 8 : ℝ))
  rw [mul_zero] at h0
  filter_upwards [h0.eventually (gt_mem_nhds one_pos)] with N hN
  set x : ℝ := (N : ℝ) + 2 with hxd
  have e1 : Real.exp (-(1 / 8 * Real.log 3) * (x + 3)) = (3 : ℝ) ^ (-(1 / 8 * (x + 3))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have e2 : (3 : ℝ) ^ (-(3 / 8 * x)) = (3 : ℝ) ^ (3 / 8 : ℝ) * (3 : ℝ) ^ (-(1 / 8 * (x + 3))) * (3 : ℝ) ^ (-(x / 4)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  simp only [Function.comp_apply] at hN
  rw [← hxd, e1] at hN
  have hp : 0 < (3 : ℝ) ^ (-(x / 4)) := by positivity
  calc 2 * (C * (x + 3) ^ L * (K * (3 : ℝ) ^ (-(3 / 8 * x))))
      = 2 * C * K * (3 : ℝ) ^ (3 / 8 : ℝ) * ((x + 3) ^ L * (3 : ℝ) ^ (-(1 / 8 * (x + 3)))) * (3 : ℝ) ^ (-(x / 4)) := by
        rw [e2]; ring
    _ ≤ 1 * (3 : ℝ) ^ (-(x / 4)) := by gcongr
    _ = _ := one_mul _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The integral of a function that is bounded off an event. -/
private theorem lintegral_le_add_of_notMem {f h : Ω → ℝ≥0∞} (B : Set Ω) (H : ∀ᵐ ω ∂P, ω ∉ B → f ω ≤ h ω) :
    ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, h ω ∂P + ∫⁻ ω in toMeasurable P B, f ω ∂P := by
  rw [← lintegral_add_compl f (measurableSet_toMeasurable P B), add_comm]
  refine add_le_add ?_ le_rfl
  refine (setLIntegral_mono_ae' (measurableSet_toMeasurable P B).compl (H.mono fun ω hω hB ↦ hω fun h' ↦
    hB (subset_toMeasurable P B h'))).trans (setLIntegral_le_lintegral _ _)

/-- The Cauchy–Schwarz inequality on an event. -/
private theorem setLIntegral_le_sqrt {T : Ω → ℝ≥0∞} (hT : AEMeasurable T P) (B : Set Ω) :
    ∫⁻ ω in B, T ω ∂P ≤ (∫⁻ ω, T ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * P B ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict B) Real.HolderConjugate.two_two hT.restrict
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  refine h.trans ?_
  have h1 : (∫⁻ ω in B, T ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ (∫⁻ ω, T ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
  exact mul_le_mul' h1 le_rfl

/-- **Comparison in one realization and in mean.** -/
theorem comparison_of_good_events [IsProbabilityMeasure P] {E X : ℕ → Ω → ℝ≥0∞} {T : Ω → ℝ≥0∞} {B : ℕ → Set Ω}
    {Y : Set Ω} {a C D L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 8) (hC : 0 ≤ C) (hD : 1 ≤ D) (hL : 0 ≤ L) {N₀ : ℕ}
    (hE : ∀ N, AEMeasurable (E N) P) (hT : AEMeasurable T P)
    (hT2 : ∫⁻ ω, T ω ^ (2 : ℝ) ∂P ≠ ⊤)
    (hB : ∀ N, P (B N) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * ((N : ℝ) + 2)))))
    (hET : ∀ᵐ ω ∂P, ∀ N, N₀ ≤ N → E N ω ≤ T ω)
    (hXC : ∀ᵐ ω ∂P, ∀ N, N₀ ≤ N → X N ω ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((N : ℝ) + 2)))
    (hgood : ∀ᵐ ω ∂P, ∀ N, N₀ ≤ N → ω ∉ B N →
      X N ω ≤ ENNReal.ofReal (D * ((N : ℝ) + 2 + 3) ^ L) * (ENNReal.ofReal ((3 : ℝ) ^ (a * ((N : ℝ) + 2))) * E N ω +
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) * T ω) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (a * ((N : ℝ) + 2))) * E N ω ≤ ENNReal.ofReal (D * ((N : ℝ) + 2 + 3) ^ L) * (X N ω +
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) * T ω))
    (hY : P Y ≠ 0)
    (hlow : ∀ᵐ ω ∂P, ω ∈ Y → Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * E N ω) atTop (𝓝 ⊤)) :
    (∀ᵐ ω ∂P, ω ∈ Y → ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (-(L + 1)) * (3 : ℝ) ^ (a * ((N : ℝ) + 2))) * E N ω ≤ X N ω ∧
      X N ω ≤ ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (L + 1) * (3 : ℝ) ^ (a * ((N : ℝ) + 2))) * E N ω) ∧
    ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (-(L + 1)) * (3 : ℝ) ^ (a * ((N : ℝ) + 2))) * ∫⁻ ω, E N ω ∂P ≤ ∫⁻ ω, X N ω ∂P ∧
      ∫⁻ ω, X N ω ∂P ≤ ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (L + 1) * (3 : ℝ) ^ (a * ((N : ℝ) + 2))) * ∫⁻ ω, E N ω ∂P := by
  have hT1 : ∫⁻ ω, T ω ∂P ≠ ⊤ := by
    have h := setLIntegral_le_sqrt hT Set.univ
    rw [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] at h
    exact (h.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hT2)).ne
  -- the constants at the scale `N`
  have hW (N : ℕ) (hN : 2 * D ≤ N) : 1 ≤ D * ((N : ℝ) + 2 + 3) ^ L ∧
      2 * (D * ((N : ℝ) + 2 + 3) ^ L) ≤ ((N : ℝ) + 2 + 3) ^ (L + 1) := by
    have hx : 1 ≤ (N : ℝ) + 2 + 3 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 := Real.one_le_rpow hx hL
    refine ⟨one_le_mul_of_one_le_of_one_le hD h1, ?_⟩
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    nlinarith
  have hNe : ∀ᶠ N : ℕ in atTop, 2 * D ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  -- the error is absorbed
  have habs (N : ℕ) {K : ℝ} (hK : 2 * (D * ((N : ℝ) + 2 + 3) ^ L * (K * (3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2))))) ≤
      (3 : ℝ) ^ (-(((N : ℝ) + 2) / 4))) {e : ℝ≥0∞} (he : 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * e) :
      2 * (ENNReal.ofReal (D * ((N : ℝ) + 2 + 3) ^ L) * ENNReal.ofReal (K * (3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2))))) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (a * ((N : ℝ) + 2))) * e := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    refine (ENNReal.ofReal_le_ofReal hK).trans ?_
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ (a * ((N : ℝ) + 2))) :=
      ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by positivity))
    refine le_trans ?_ (le_mul_of_one_le_left' h1)
    rw [Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
    calc (ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)))⁻¹
        ≤ (ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)))⁻¹ * (ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * e) :=
          le_mul_of_one_le_right' he
      _ = e := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
  have hinv (N : ℕ) : ((N : ℝ) + 2 + 3) ^ (-(L + 1)) = (((N : ℝ) + 2 + 3) ^ (L + 1))⁻¹ :=
    Real.rpow_neg (by positivity) _
  constructor
  · -- one realization
    have hsum : ∑' N, P (B N) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)]
      · exact ENNReal.ofReal_ne_top
      refine Summable.mul_left C ?_
      have e (N : ℕ) : (3 : ℝ) ^ (-(2 * ((N : ℝ) + 2))) = (3 : ℝ) ^ (-4 : ℝ) * ((3 : ℝ) ^ (-2 : ℝ)) ^ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
      simp only [e]
      exact (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _
    filter_upwards [ae_eventually_notMem hsum, hET, hgood, hlow, ae_lt_top' hT hT1] with ω h1 h2 h3 h4 h5 hω
    filter_upwards [h1, eventually_ge_atTop N₀, hNe, (h4 hω).eventually (lt_mem_nhds ENNReal.one_lt_top),
      eventually_error_le D L (T ω).toReal] with N hN1 hN0 hN2 hN3 hN4
    obtain ⟨g1, g2⟩ := h3 N hN0 hN1
    have hδ : ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) * T ω =
        ENNReal.ofReal ((T ω).toReal * (3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h5.ne, mul_comm]
    rw [hδ] at g1 g2
    exact compare_of_error (hW N hN2).1 (hW N hN2).2 (hinv N) ((h2 N hN0).trans_lt h5).ne g1 g2
      (habs N hN4 hN3.le)
  · -- expectations
    have hinf : Tendsto (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * E N ω ∂P) atTop (𝓝 ⊤) := by
      refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
      refine le_trans ?_ (lintegral_liminf_le' fun N ↦ (hE N).const_mul _)
      have h : ∀ᵐ ω ∂P, ω ∈ Y → (⊤ : ℝ≥0∞) ≤
          liminf (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * E N ω) atTop :=
        hlow.mono fun ω hω hy ↦ (hω hy).liminf_eq.ge
      rw [top_le_iff]
      by_contra hne
      refine hY (measure_mono_null (t := {ω | ¬ liminf (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) *
        E N ω) atTop < ⊤} ∪ {ω | ¬ (ω ∈ Y → (⊤ : ℝ≥0∞) ≤
          liminf (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * E N ω) atTop)}) ?_
          (measure_union_null (ae_lt_top' (AEMeasurable.liminf fun N ↦ (hE N).const_mul _) hne) h))
      intro ω hω
      by_cases hy : (⊤ : ℝ≥0∞) ≤ liminf (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) * E N ω) atTop
      · exact Or.inl (not_lt.2 hy)
      · exact Or.inr fun hi ↦ hy (hi hω)
    set S : ℝ := (∫⁻ ω, T ω ∂P).toReal
    set R : ℝ := ((∫⁻ ω, T ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)).toReal
    set K : ℝ := S + (C * C + R * C ^ (1 / 2 : ℝ)) with hK
    have hS : ENNReal.ofReal S = ∫⁻ ω, T ω ∂P := ENNReal.ofReal_toReal hT1
    have hR : ENNReal.ofReal R = (∫⁻ ω, T ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hT2)
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
    filter_upwards [eventually_ge_atTop N₀, hNe, hinf.eventually (lt_mem_nhds ENNReal.one_lt_top),
      eventually_error_le D L K] with N hN0 hN2 hN3 hN4
    rw [lintegral_const_mul'' _ (hE N)] at hN3
    have hEN : ∫⁻ ω, E N ω ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top hT1 (lintegral_mono_ae (hET.mono fun ω h ↦ h N hN0))
    set x : ℝ := (N : ℝ) + 2 with hx
    have hx0 : 0 ≤ x := by positivity
    set W : ℝ := D * (x + 3) ^ L with hWd
    have hW1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal W := ENNReal.one_le_ofReal.2 (hW N hN2).1
    set e : ℝ := (3 : ℝ) ^ (-(3 / 8 * x)) with he
    -- the two integrals over the exceptional event
    have hbX : ∫⁻ ω in toMeasurable P (B N), X N ω ∂P ≤ ENNReal.ofReal (C * C * e) := by
      calc ∫⁻ ω in toMeasurable P (B N), X N ω ∂P
          ≤ ∫⁻ _ in toMeasurable P (B N), ENNReal.ofReal (C * (3 : ℝ) ^ x) ∂P :=
            lintegral_mono_ae (ae_restrict_of_ae (hXC.mono fun ω h ↦ h N hN0))
        _ = ENNReal.ofReal (C * (3 : ℝ) ^ x) * P (B N) := by
            rw [lintegral_const, Measure.restrict_apply_univ, measure_toMeasurable]
        _ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ x) * ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * x))) := by gcongr; exact hB N
        _ = ENNReal.ofReal (C * C * (3 : ℝ) ^ (-x)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have h : (3 : ℝ) ^ (-x) = (3 : ℝ) ^ x * (3 : ℝ) ^ (-(2 * x)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
            rw [h, mul_mul_mul_comm]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbE : ∫⁻ ω in toMeasurable P (B N), ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * E N ω ∂P ≤
        ENNReal.ofReal (R * C ^ (1 / 2 : ℝ) * e) := by
      calc ∫⁻ ω in toMeasurable P (B N), ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * E N ω ∂P
          = ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * ∫⁻ ω in toMeasurable P (B N), E N ω ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * (ENNReal.ofReal R *
              ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * x))) ^ (1 / 2 : ℝ)) := by
            gcongr
            refine (lintegral_mono_ae (ae_restrict_of_ae (hET.mono fun ω h ↦ h N hN0))).trans
              ((setLIntegral_le_sqrt hT _).trans ?_)
            rw [hR, measure_toMeasurable]
            gcongr
            exact hB N
        _ = ENNReal.ofReal (R * C ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (a * x - x)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul hR0,
              ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by norm_num),
              sub_eq_add_neg, Real.rpow_add (by norm_num), show -(2 * x) * (1 / 2) = -x by ring]
            congr 1
            ring
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have he0 : 0 ≤ e := by positivity
    have hKe : ENNReal.ofReal (K * e) = ENNReal.ofReal e * ∫⁻ ω, T ω ∂P +
        (ENNReal.ofReal (C * C * e) + ENNReal.ofReal (R * C ^ (1 / 2 : ℝ) * e)) := by
      rw [← hS, ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [hK]
      ring
    have g1 : ∫⁻ ω, X N ω ∂P ≤ ENNReal.ofReal W *
        (ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * ∫⁻ ω, E N ω ∂P + ENNReal.ofReal (K * e)) := by
      refine (lintegral_le_add_of_notMem (B N) (hgood.mono fun ω h hb ↦ (h N hN0 hb).1)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' ((hE N).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hKe]
      calc _ ≤ ENNReal.ofReal W * (ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * ∫⁻ ω, E N ω ∂P + ENNReal.ofReal e * ∫⁻ ω, T ω ∂P) +
            ENNReal.ofReal W * (ENNReal.ofReal (C * C * e) + ENNReal.ofReal (R * C ^ (1 / 2 : ℝ) * e)) := by
              gcongr
              exact (hbX.trans le_self_add).trans (le_mul_of_one_le_left' hW1)
        _ = _ := by ring
    have g2 : ENNReal.ofReal ((3 : ℝ) ^ (a * x)) * ∫⁻ ω, E N ω ∂P ≤ ENNReal.ofReal W *
        (∫⁻ ω, X N ω ∂P + ENNReal.ofReal (K * e)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_le_add_of_notMem (B N) (hgood.mono fun ω h hb ↦ (h N hN0 hb).2)).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ (hT.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hKe]
      calc _ ≤ ENNReal.ofReal W * (∫⁻ ω, X N ω ∂P + ENNReal.ofReal e * ∫⁻ ω, T ω ∂P) +
            ENNReal.ofReal W * (ENNReal.ofReal (C * C * e) + ENNReal.ofReal (R * C ^ (1 / 2 : ℝ) * e)) := by
              gcongr
              exact (hbE.trans le_add_self).trans (le_mul_of_one_le_left' hW1)
        _ = _ := by ring
    exact compare_of_error (hW N hN2).1 (hW N hN2).2 (hinv N) hEN g1 g2 (habs N hN4 hN3.le)

end ScalarMultifractal.Points
