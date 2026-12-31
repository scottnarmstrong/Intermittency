module

public import IntermittentField.Genealogy.Split.Slutsky

/-! # Removing the normalization `b_s` (Step 5 of Lemma 9.2, `06:92`)

The design law of Theorem 4.4 is the law of the cell matrices divided by `b_s`, with `b_s → 1`
(Theorem 4.3(7)). If the second moments of the unnormalized tuples `B N` are bounded and `c N → 1`, then
`c N • B N` and `B N` have the same weak limit. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Θ : Type*} [MeasurableSpace Θ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `c N → 1` and the second moments of `B N` are bounded, then `‖c N • B N - B N‖² → 0` in `L¹`. -/
theorem gnsplit_scale_close (ρ : ℕ → Measure Θ) (B : ℕ → Θ → E) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 1))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖B N θ‖ ^ 2) ∂ρ N ≤ ENNReal.ofReal C) :
    Tendsto (fun N ↦ ∫⁻ θ, ENNReal.ofReal (‖B N θ - c N • B N θ‖ ^ 2) ∂ρ N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hmom
  have h1 : Tendsto (fun N ↦ ENNReal.ofReal ((1 - c N) ^ 2) * ENNReal.ofReal C) atTop (𝓝 0) := by
    have : Tendsto (fun N ↦ (1 - c N) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hc).pow 2
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal this) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hC] with N hN
  calc ∫⁻ θ, ENNReal.ofReal (‖B N θ - c N • B N θ‖ ^ 2) ∂ρ N
      = ∫⁻ θ, ENNReal.ofReal ((1 - c N) ^ 2) * ENNReal.ofReal (‖B N θ‖ ^ 2) ∂ρ N := by
        refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), show B N θ - c N • B N θ = (1 - c N) • B N θ by
          rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hN _

/-- Removing the normalization, forward: the weak limit of `B N` is the weak limit of `c N • B N`. -/
theorem gnsplit_tendsto_smul (ρ : ℕ → Measure Θ) [∀ N, IsProbabilityMeasure (ρ N)] (B : ℕ → Θ → E)
    (hB : ∀ N, AEMeasurable (B N) (ρ N)) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖B N θ‖ ^ 2) ∂ρ N ≤ ENNReal.ofReal C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ θ, g (B N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν))) (g : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ θ, g (c N • B N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  refine gnsplit_tendsto_of_L2_close ρ B (fun N θ ↦ c N • B N θ) hB (fun N ↦ (hB N).const_smul _) ν
    (gnsplit_scale_close ρ B c hc hmom) ?_ hweak g
  obtain ⟨C, hC⟩ := hmom
  have hbd : ∀ᶠ N in atTop, c N ^ 2 ≤ 4 := by
    filter_upwards [(Metric.tendsto_nhds.1 hc) 1 one_pos] with N hN
    have := abs_lt.1 hN; rw [Real.dist_eq] at hN
    nlinarith [abs_lt.1 hN]
  refine ⟨4 * C, ?_⟩
  filter_upwards [hC, hbd] with N hN hN'
  calc ∫⁻ θ, ENNReal.ofReal (‖c N • B N θ‖ ^ 2) ∂ρ N
      = ∫⁻ θ, ENNReal.ofReal (c N ^ 2) * ENNReal.ofReal (‖B N θ‖ ^ 2) ∂ρ N := by
        refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal C := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hN') hN
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]

/-- Removing the normalization, backward: the weak limit of `c N • B N` is the weak limit of `B N`. -/
theorem gnsplit_tendsto_of_smul (ρ : ℕ → Measure Θ) [∀ N, IsProbabilityMeasure (ρ N)] (B : ℕ → Θ → E)
    (hB : ∀ N, AEMeasurable (B N) (ρ N)) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖B N θ‖ ^ 2) ∂ρ N ≤ ENNReal.ofReal C)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ θ, g (c N • B N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν)))
    (g : E →ᵇ ℝ) : Tendsto (fun N ↦ ∫ θ, g (B N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  refine gnsplit_tendsto_of_L2_close ρ (fun N θ ↦ c N • B N θ) B (fun N ↦ (hB N).const_smul _) hB ν
    ?_ hmom hweak g
  simpa only [norm_sub_rev] using gnsplit_scale_close ρ B c hc hmom

end IntermittentField
