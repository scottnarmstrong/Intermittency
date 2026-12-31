module

public import IntermittentField.Zero.Dissipation.Algebra
import IntermittentField.Genealogy.Descent.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transfer of the first-moment equipartition error to `ν = 0` (09:6)

Abstract form: if at every `N` the quantities `Y0`, `b0` are within `δ_N` of `Yν`, `bν` on the
cells of a finite index set `I_N`, `E δ_N → 0`, `E δ_N² → 0`, the viscous error
`E ⨍_{I_N} |Yν − c bν²|` tends to `0` and `E ⨍_{I_N} Yν` is bounded, then the error
`E ⨍_{I_N} |Y0 − c b0²|` tends to `0` (`zdiss_transfer`).
-/

public section

open MeasureTheory Filter Topology AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Transfer of the cell-averaged error** (09:6). -/
theorem zdiss_transfer {P : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (P N)]
    {I : ℕ → Set (Fin d → ℤ)} (hI : ∀ N, (I N).Finite)
    {Y0 Yν b0 bν : ℕ → (Fin d → ℤ) → Ω → ℝ} {δ : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hb0 : ∀ N y ω, 0 ≤ b0 N y ω) (hbν : ∀ N y ω, 0 ≤ bν N y ω)
    (hY : ∀ N ω, ∀ y ∈ I N, |Yν N y ω - Y0 N y ω| ≤ δ N ω)
    (hb : ∀ N ω, ∀ y ∈ I N, |bν N y ω - b0 N y ω| ≤ δ N ω)
    (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hYm : ∀ᶠ N in atTop, ∀ y ∈ I N, AEMeasurable (Yν N y) (P N))
    (hVm : ∀ᶠ N in atTop, ∀ y ∈ I N,
      AEMeasurable (fun ω ↦ |Yν N y ω - c * bν N y ω ^ 2|) (P N))
    (hδ1 : Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω) ∂P N) atTop (𝓝 0))
    (hδ2 : Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω ^ 2) ∂P N) atTop (𝓝 0))
    (hV : Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦
      |Yν N y ω - c * bν N y ω ^ 2|) ∂P N) atTop (𝓝 0))
    {C : ℝ} (hC : ∀ᶠ N in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦ Yν N y ω) ∂P N ≤
      ENNReal.ofReal C) (hδ0 : ∀ N ω, 0 ≤ δ N ω) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦
      |Y0 N y ω - c * b0 N y ω ^ 2|) ∂P N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ absurd ha (by simp), fun a ha ↦ ?_⟩
  obtain ⟨r, hr0, hr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C / r)
  set K : ℝ := (k : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hCK : C / K < r := by
    by_cases hC0 : C ≤ 0
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hC0 hK0.le) hrpos
    · have : 2 * C / r < K := by linarith
      rw [div_lt_iff₀ hrpos] at this
      rw [div_lt_iff₀ hK0]
      nlinarith
  -- the upper bound sequence
  set A : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (I N) fun y ↦
    |Yν N y ω - c * bν N y ω ^ 2|) ∂P N with hA
  set D1 : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω) ∂P N with hD1
  set D2 : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω ^ 2) ∂P N with hD2
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal (1 + 1 / K) * A N + ENNReal.ofReal (C / K) + D1 N + ENNReal.ofReal (c * (K + 1)) * D2 N) atTop
      (𝓝 (ENNReal.ofReal (C / K))) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / K)) hV (Or.inr ENNReal.ofReal_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c * (K + 1))) hδ2 (Or.inr ENNReal.ofReal_ne_top)
    have h3 := ((h1.add (tendsto_const_nhds (x := ENNReal.ofReal (C / K)))).add
      hδ1).add h2
    simpa only [mul_zero, zero_add, add_zero] using h3
  have hev := hlim.eventually (gt_mem_nhds (show ENNReal.ofReal (C / K) < ENNReal.ofReal r from
    (ENNReal.ofReal_lt_ofReal_iff hrpos).2 hCK))
  filter_upwards [hev, hC, hδm, hYm, hVm] with N hN hCN hδmN hYmN hVmN
  refine lt_of_le_of_lt ?_ (hN.trans hra)
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂P N, ENNReal.ofReal (cellAvg (I N) fun y ↦ |Y0 N y ω - c * b0 N y ω ^ 2|) ≤
      ENNReal.ofReal (1 + 1 / K) * ENNReal.ofReal (cellAvg (I N) fun y ↦
        |Yν N y ω - c * bν N y ω ^ 2|) +
      ENNReal.ofReal (1 / K) * ENNReal.ofReal (cellAvg (I N) fun y ↦ Yν N y ω) +
      ENNReal.ofReal (δ N ω) + ENNReal.ofReal (c * (K + 1)) * ENNReal.ofReal (δ N ω ^ 2) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have h1 := hY N ω
    have h2 := hb N ω
    have hle := zdiss_cellAvg_le (hI N) (P := fun y ↦ |Y0 N y.1 ω - c * b0 N y.1 ω ^ 2|)
      (V := fun y ↦ |Yν N y.1 ω - c * bν N y.1 ω ^ 2|) (Y := fun y ↦ Yν N y.1 ω)
      (α := 1 + 1 / K) (β := 1 / K) (γ := δ N ω + c * (K + 1) * δ N ω ^ 2)
      (fun y ↦ zdiss_pointwise hK0 hc (hb0 N y.1 ω) (hbν N y.1 ω) (h1 y.1 y.2) (h2 y.1 y.2))
      (by have := hδ0 N ω; positivity)
    have hδ := hδ0 N ω
    have hK1 : (0 : ℝ) ≤ 1 + 1 / K := by positivity
    have hK2 : (0 : ℝ) ≤ 1 / K := by positivity
    have hK3 : (0 : ℝ) ≤ c * (K + 1) := by positivity
    calc _ ≤ ENNReal.ofReal ((1 + 1 / K) * cellAvg (I N) (fun y ↦ |Yν N y ω - c * bν N y ω ^ 2|) +
          1 / K * cellAvg (I N) fun y ↦ Yν N y ω) +
          ENNReal.ofReal (δ N ω + c * (K + 1) * δ N ω ^ 2) :=
        (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal ((1 + 1 / K) * cellAvg (I N) (fun y ↦ |Yν N y ω - c * bν N y ω ^ 2|)) +
          ENNReal.ofReal (1 / K * cellAvg (I N) fun y ↦ Yν N y ω)) +
          (ENNReal.ofReal (δ N ω) + ENNReal.ofReal (c * (K + 1) * δ N ω ^ 2)) :=
        add_le_add ENNReal.ofReal_add_le ENNReal.ofReal_add_le
      _ = _ := by
        rw [ENNReal.ofReal_mul hK1, ENNReal.ofReal_mul hK2, ENNReal.ofReal_mul hK3]
        ac_rfl
  have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 + 1 / K) * ENNReal.ofReal (cellAvg (I N)
      fun y ↦ |Yν N y ω - c * bν N y ω ^ 2|)) (P N) :=
    ((gndesc_aemeasurable_cellAvg (hI N) fun y ↦ hVmN y.1 y.2).ennreal_ofReal).const_mul _
  have hm2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 / K) * ENNReal.ofReal (cellAvg (I N)
      fun y ↦ Yν N y ω)) (P N) :=
    ((gndesc_aemeasurable_cellAvg (hI N) fun y ↦ hYmN y.1 y.2).ennreal_ofReal).const_mul _
  have hm3 : AEMeasurable (fun ω ↦ ENNReal.ofReal (δ N ω)) (P N) := hδmN.ennreal_ofReal
  calc _ ≤ _ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (1 + 1 / K) * A N + ENNReal.ofReal (1 / K) * ∫⁻ ω, ENNReal.ofReal
          (cellAvg (I N) fun y ↦ Yν N y ω) ∂P N + D1 N + ENNReal.ofReal (c * (K + 1)) * D2 N := by
        have l1 := lintegral_add_left' ((hm1.add hm2).add hm3)
          (fun ω ↦ ENNReal.ofReal (c * (K + 1)) * ENNReal.ofReal (δ N ω ^ 2))
        have l2 := lintegral_add_left' (hm1.add hm2) (fun ω ↦ ENNReal.ofReal (δ N ω))
        have l3 := lintegral_add_left' hm1 (fun ω ↦ ENNReal.ofReal (1 / K) *
          ENNReal.ofReal (cellAvg (I N) fun y ↦ Yν N y ω))
        simp only [Pi.add_apply] at l1 l2 l3
        rw [l1, l2, l3, lintegral_const_mul'' _ ((gndesc_aemeasurable_cellAvg
            (hI N) fun y ↦ hYmN y.1 y.2).ennreal_ofReal), lintegral_const_mul'' _
            ((gndesc_aemeasurable_cellAvg (hI N) fun y ↦ hVmN y.1 y.2).ennreal_ofReal), lintegral_const_mul'' _
            ((hδmN.pow_const 2).ennreal_ofReal)]
    _ ≤ _ := by
        gcongr
        exact (mul_le_mul_right hCN _).trans (by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div])

end IntermittentField
