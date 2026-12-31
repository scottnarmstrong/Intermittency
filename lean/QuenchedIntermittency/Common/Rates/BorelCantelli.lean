module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Borel–Cantelli in the outer-measure form of *Quenched intermittency*

*Quenched intermittency* states an event bound `ℙ[𝖦ᶜ] ≤ ε` as `P Gᶜ ≤ ENNReal.ofReal ε` (outer measure, no
measurability). The bounds are only needed for large `N`, and the summable bounds of the paper are
`C (N+3)^{-α}` and `C e^{-cN}`; these are the forms proved here. -/

public section

open Filter MeasureTheory

namespace QuenchedIntermittency.Common

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Borel–Cantelli for bad events with summable real bounds, eventually in `N`:
almost surely `ω ∉ S N` for all large `N`. -/
theorem qicommon_ae_eventually_notMem (P : Measure Ω) {S : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ᶠ N : ℕ in atTop, P (S N) ≤ ENNReal.ofReal (b N)) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ S N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  classical
  have hsum : (∑' N, P (if N₀ ≤ N then S N else ∅)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' N, ENNReal.ofReal |b N|) ?_ (ENNReal.tsum_le_tsum fun N ↦ ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hb.abs]
      exact ENNReal.ofReal_ne_top
    · by_cases hN : N₀ ≤ N
      · simpa [hN] using (hN₀ N hN).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
      · simp [hN]
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N hN hN'
  simpa [hN'] using hN


private lemma summable_poly {α : ℝ} (hα : 1 < α) (C : ℝ) :
    Summable fun N : ℕ ↦ C * ((N : ℝ) + 3) ^ (-α) := by
  refine Summable.mul_left C ?_
  have := (summable_nat_add_iff 3).2 (Real.summable_nat_rpow.2 (by linarith : -α < -1))
  simpa using this


/-- Borel–Cantelli with the polynomial bound `C (N+3)^{-α}`, `α > 1`, for bad events. -/
theorem qicommon_ae_eventually_notMem_poly (P : Measure Ω) {S : ℕ → Set Ω} {α : ℝ} (hα : 1 < α)
    (C : ℝ) (h : ∀ᶠ N : ℕ in atTop, P (S N) ≤ ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (-α))) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ S N :=
  qicommon_ae_eventually_notMem P (summable_poly hα C) h

/-- Borel–Cantelli with the exponential bound `C e^{-c N}`, `c > 0` (the bound `C e^{-N}` of
Lemma 8.1), for bad events. -/
theorem qicommon_ae_eventually_notMem_exp (P : Measure Ω) {S : ℕ → Set Ω} {c : ℝ} (hc : 0 < c)
    (C : ℝ) (h : ∀ᶠ N : ℕ in atTop, P (S N) ≤ ENNReal.ofReal (C * Real.exp (-c * N))) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ S N :=
  qicommon_ae_eventually_notMem P
    ((Real.summable_exp_nat_mul_iff.2 (by linarith : -c < 0)).mul_left C)
    (h.mono fun N hN ↦ by rwa [mul_comm (N : ℝ)])

end QuenchedIntermittency.Common
