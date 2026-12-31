module

public import IntermittentField.Zero.LLN.Avg
public import IntermittentField.Zero.LLN.Sq
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transfer of the `L²` law of large numbers to the inviscid limit (09:6)

For arrays `Z N`, `Z₀ N` on `T N × Ω N` (cells and shells) with `Z N - Z₀ N` bounded by a
shell-dependent `δ N` that tends to `0` in every `L^q`, the `L²(P)` convergence of the cell averages
of `g (Z N)` to a constant `c` passes to those of `g (Z₀ N)` for every continuous `g` of
polynomial growth, as soon as the cell averages of `‖Z N‖^r` converge in `L²(P)` for every `r ≥ 0`
(`zlln_tendsto_eLpNorm`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {E ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

/-- **`L^q`-closeness on the mixture**: a pointwise bound by a shell function `δ N` with
`‖δ N‖_{L^q} ≤ 1/N` for large `N` gives `L^q`-closeness. -/
theorem zlln_close_of_delta [NormedAddCommGroup E] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (T : ℕ → Finset ι) (hT : ∀ N, (T N).Nonempty)
    (Z Z₀ : ∀ N, ι × Ω N → E) (δ : ∀ N, Ω N → ℝ)
    (hδm : ∀ᶠ N in atTop, AEMeasurable (δ N) (P N))
    (hδ : ∀ N, ∀ y ∈ T N, ∀ ω, ‖Z N (y, ω) - Z₀ N (y, ω)‖ ≤ δ N ω)
    (hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (P N) ≤ ENNReal.ofReal (1 / N)) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun N ↦ ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂zllnMix (T N) (P N)) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 / (N : ℝ)) ^ q) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := q)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hq0] at this
    exact this.comp (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδm, hnorm q hq] with N hm hn
  have hc : (((T N).card : ℝ≥0∞)⁻¹) * ((T N).card : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by simpa using (hT N).card_pos.ne') (ENNReal.natCast_ne_top _)
  calc ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂zllnMix (T N) (P N)
      ≤ ∫⁻ p, ‖δ N p.2‖ₑ ^ q ∂zllnMix (T N) (P N) := by
        refine lintegral_mono_ae ((zllnMix_ae_mem (T N) (P N)).mono fun p hp ↦
          ENNReal.rpow_le_rpow ?_ hq0.le)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hδ N p.1 hp p.2)).trans (Real.ofReal_le_enorm _)
    _ = ∫⁻ ω, ‖δ N ω‖ₑ ^ q ∂P N := by
        rw [zllnMix_lintegral]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
          hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hn
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
        exact ENNReal.rpow_le_rpow hn hq0.le

/-- **Moments on the mixture**: if the cell averages of `‖Z N‖^r` converge in `L²(P)` to constants,
`Z N` is bounded in every `L^r` on the mixture. -/
theorem zlln_moment_bound [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (T : ℕ → Finset ι) (hT : ∀ N, (T N).Nonempty)
    (Z : ∀ N, ι × Ω N → E)
    (hZ : ∀ᶠ N in atTop, ∀ y ∈ T N, AEMeasurable (fun ω ↦ Z N (y, ω)) (P N))
    (hmom : ∀ r : ℝ, 0 ≤ r → ∃ c : ℝ, Tendsto (fun N ↦ eLpNorm
      (fun ω ↦ (∑ y ∈ T N, ‖Z N (y, ω)‖ ^ r) / (T N).card - c) 2 (P N)) atTop (𝓝 0))
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ N in atTop, ∫⁻ p, ‖Z N p‖ₑ ^ r ∂zllnMix (T N) (P N) ≤ M := by
  obtain ⟨c, hc⟩ := hmom r hr
  refine ⟨ENNReal.ofReal |c| + 1, by simp, ?_⟩
  filter_upwards [hZ, hc.eventually (Iic_mem_nhds one_pos)] with N h1 h2
  have := zlln_lintegral_le_of_condL2 (T N) (hT N) (P N) (fun y ω ↦ ‖Z N (y, ω)‖ ^ r)
    (fun y hy ↦ (h1 y hy).norm.pow_const r) (fun y ω ↦ Real.rpow_nonneg (norm_nonneg _) r) c h2
  refine le_trans (le_of_eq (lintegral_congr fun p ↦ ?_)) this
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]

/-- **Transfer of the `L²` law of large numbers** (09:6): see the module docstring. -/
theorem zlln_tendsto_eLpNorm [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (T : ℕ → Finset ι) (hT : ∀ N, (T N).Nonempty) (Z Z₀ : ∀ N, ι × Ω N → E)
    (hZ : ∀ᶠ N in atTop, ∀ y ∈ T N, AEMeasurable (fun ω ↦ Z N (y, ω)) (P N))
    (hZ₀ : ∀ᶠ N in atTop, ∀ y ∈ T N, AEMeasurable (fun ω ↦ Z₀ N (y, ω)) (P N))
    (hclose : ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun N ↦ ∫⁻ p, ‖Z N p - Z₀ N p‖ₑ ^ q ∂zllnMix (T N) (P N)) atTop (𝓝 0))
    (hmom : ∀ r : ℝ, 0 ≤ r → ∃ c : ℝ, Tendsto (fun N ↦ eLpNorm
      (fun ω ↦ (∑ y ∈ T N, ‖Z N (y, ω)‖ ^ r) / (T N).card - c) 2 (P N)) atTop (𝓝 0))
    {g : E → ℝ} (hg : Continuous g) (hgr : ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) (c : ℝ)
    (h : Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ y ∈ T N, g (Z N (y, ω))) / (T N).card - c) 2 (P N))
      atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ y ∈ T N, g (Z₀ N (y, ω))) / (T N).card - c) 2 (P N))
      atTop (𝓝 0) := by
  have : ∀ N, IsProbabilityMeasure (zllnMix (T N) (P N)) := fun N ↦
    zllnMix_isProbabilityMeasure (T N) (hT N) (P N)
  have hZm : ∀ᶠ N in atTop, AEMeasurable (Z N) (zllnMix (T N) (P N)) :=
    hZ.mono fun N h ↦ zllnMix_aemeasurable _ _ h
  have hZ₀m : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (zllnMix (T N) (P N)) :=
    hZ₀.mono fun N h ↦ zllnMix_aemeasurable _ _ h
  have hsq := zlln_lintegral_sq_sub_tendsto_zero (fun N ↦ zllnMix (T N) (P N)) Z Z₀ hZm hZ₀m hclose
    (fun r hr ↦ zlln_moment_bound P T hT Z hZ hmom r hr) hg hgr
  have hroot : Tendsto (fun N ↦ (∫⁻ p, ‖g (Z N p) - g (Z₀ N p)‖ₑ ^ 2 ∂zllnMix (T N) (P N)) ^
      (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this.comp hsq
  have hup := hroot.add h
  rw [zero_add] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hZ, hZ₀] with N h1 h2
  have hsplit : (fun ω ↦ (∑ y ∈ T N, g (Z₀ N (y, ω))) / (T N).card - c) =
      (fun ω ↦ (∑ y ∈ T N, g (Z₀ N (y, ω))) / (T N).card - (∑ y ∈ T N, g (Z N (y, ω))) / (T N).card) +
      (fun ω ↦ (∑ y ∈ T N, g (Z N (y, ω))) / (T N).card - c) := by
    ext ω; simp
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  refine (zlln_eLpNorm_sub_le (T N) (hT N) (P N) (fun y ω ↦ g (Z₀ N (y, ω)))
    (fun y ω ↦ g (Z N (y, ω))) (fun y hy ↦ hg.measurable.comp_aemeasurable (h2 y hy))
    (fun y hy ↦ hg.measurable.comp_aemeasurable (h1 y hy))).trans (le_of_eq ?_)
  congr 1
  exact lintegral_congr fun p ↦ by rw [enorm_sub_rev]

end IntermittentField
