module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Products of mean-square convergent factors (Step 4 of Lemma 9.2, `06:90`)

If `a_c N → α_c` in mean square on events `E N` with `ρ N (E N)ᶜ → 0`, the factors are uniformly bounded and
`Ψ N = ∏_c a_c N` on `E N`, `Ψ N` bounded, then `∫ Ψ N dρ N → ∏_c α_c`. -/

public section

open MeasureTheory Filter Topology

namespace IntermittentField

private theorem gnsplit_prod_sub_le {ι : Type*} {C : ℝ} (hC : 1 ≤ C) (a α : ι → ℝ) (s : Finset ι)
    (ha : ∀ c, |a c| ≤ C) (hα : ∀ c, |α c| ≤ C) :
    |∏ c ∈ s, a c - ∏ c ∈ s, α c| ≤ C ^ s.card * ∑ c ∈ s, |a c - α c| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.prod_insert hc, Finset.sum_insert hc, Finset.card_insert_of_notMem hc]
    have hp : |∏ c ∈ s, a c| ≤ C ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ ha c).trans (by simp)
    have h0 : 0 ≤ C ^ s.card := by positivity
    have e : a c * ∏ c ∈ s, a c - α c * ∏ c ∈ s, α c =
        (a c - α c) * ∏ c ∈ s, a c + α c * (∏ c ∈ s, a c - ∏ c ∈ s, α c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a c - α c| * |∏ c ∈ s, a c| ≤ |a c - α c| * C ^ s.card := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have h2 : |α c| * |∏ c ∈ s, a c - ∏ c ∈ s, α c| ≤ C * (C ^ s.card * ∑ c ∈ s, |a c - α c|) :=
      mul_le_mul (hα c) ih (abs_nonneg _) (by linarith)
    have h3 : 0 ≤ ∑ c ∈ s, |a c - α c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h4 : |a c - α c| * C ^ s.card ≤ C ^ s.card * C * |a c - α c| := by
      nlinarith [mul_nonneg h0 (abs_nonneg (a c - α c))]
    have h5 : C * (C ^ s.card * ∑ c ∈ s, |a c - α c|) = C ^ s.card * C * ∑ c ∈ s, |a c - α c| := by ring
    rw [pow_succ]
    linarith

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Mean-square convergence on `E N` implies `L¹` convergence on `E N`. -/
private theorem gnsplit_l1_of_l2 {ρ : ℕ → Measure Θ} [∀ N, IsProbabilityMeasure (ρ N)] {E : ℕ → Set Θ}
    {f : ℕ → Θ → ℝ} (hf : ∀ N, AEStronglyMeasurable (f N) (ρ N)) (hint : ∀ N, Integrable (fun u ↦ f N u ^ 2) (ρ N))
    (h : Tendsto (fun N ↦ ∫ u in E N, f N u ^ 2 ∂ρ N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ u in E N, |f N u| ∂ρ N) atTop (𝓝 0) := by
  have hi : ∀ N, Integrable (fun u ↦ |f N u|) (ρ N) := fun N ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hint N)) (by simpa [Real.norm_eq_abs] using (hf N).norm)
      (Eventually.of_forall fun u ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
    nlinarith [sq_abs (f N u), sq_nonneg (|f N u| - 1)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h (ε ^ 2 / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun u ↦ by positivity))] at hN' ⊢
  have key : ∀ u, |f N u| ≤ ε / 2 + (f N u ^ 2) / (2 * ε) := fun u ↦ by
    rw [← sub_nonneg]
    have : ε / 2 + f N u ^ 2 / (2 * ε) - |f N u| = (|f N u| - ε) ^ 2 / (2 * ε) := by
      field_simp; nlinarith [sq_abs (f N u)]
    rw [this]; positivity
  calc ∫ u in E N, |f N u| ∂ρ N ≤ ∫ u in E N, (ε / 2 + (f N u ^ 2) / (2 * ε)) ∂ρ N :=
        setIntegral_mono (hi N).integrableOn (((integrable_const _).add ((hint N).div_const _)).integrableOn) key
    _ = ε / 2 * (ρ N (E N)).toReal + (∫ u in E N, f N u ^ 2 ∂ρ N) / (2 * ε) := by
        rw [integral_add (integrable_const _).integrableOn ((hint N).div_const _).integrableOn]
        simp [integral_div, mul_comm, Measure.real]
    _ < ε := by
        have : (ρ N (E N)).toReal ≤ 1 := by
          have := prob_le_one (μ := ρ N) (s := E N)
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
        have h2 : (∫ u in E N, f N u ^ 2 ∂ρ N) / (2 * ε) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        nlinarith

/-- **Products of mean-square convergent factors.** -/
theorem gnsplit_prod_tendsto {ρ : ℕ → Measure Θ} [∀ N, IsProbabilityMeasure (ρ N)] {ι : Type*} [Fintype ι]
    {E : ℕ → Set Θ} (hE : ∀ N, MeasurableSet (E N)) (hEt : Tendsto (fun N ↦ ρ N (E N)ᶜ) atTop (𝓝 0))
    (a : ι → ℕ → Θ → ℝ) (α : ι → ℝ) {C : ℝ} (hC : 1 ≤ C) (hab : ∀ c N u, |a c N u| ≤ C)
    (hαb : ∀ c, |α c| ≤ C) (ham : ∀ c N, AEStronglyMeasurable (a c N) (ρ N))
    (hms : ∀ c, Tendsto (fun N ↦ ∫ u in E N, (a c N u - α c) ^ 2 ∂ρ N) atTop (𝓝 0))
    (Ψ : ℕ → Θ → ℝ) (hΨ : ∀ N, ∀ᵐ u ∂ρ N, u ∈ E N → Ψ N u = ∏ c, a c N u) {C' : ℝ} (hΨb : ∀ N u, |Ψ N u| ≤ C')
    (hΨm : ∀ N, AEStronglyMeasurable (Ψ N) (ρ N)) :
    Tendsto (fun N ↦ ∫ u, Ψ N u ∂ρ N) atTop (𝓝 (∏ c, α c)) := by
  classical
  set P : ℝ := ∏ c, α c
  have hP : |P| ≤ C ^ Fintype.card ι := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ hαb c).trans (by simp)
  have hint : ∀ N (f : Θ → ℝ) (K : ℝ), AEStronglyMeasurable f (ρ N) → (∀ u, |f u| ≤ K) → Integrable f (ρ N) :=
    fun N f K hf hK ↦ Integrable.of_bound hf K (Eventually.of_forall fun u ↦ by simpa using hK u)
  have habsm : ∀ N (f : Θ → ℝ), AEStronglyMeasurable f (ρ N) → AEStronglyMeasurable (fun u ↦ |f u|) (ρ N) :=
    fun N f hf ↦ by simpa [Real.norm_eq_abs] using hf.norm
  have hsq : ∀ c N, Integrable (fun u ↦ (a c N u - α c) ^ 2) (ρ N) := fun c N ↦
    hint N _ ((C + C) ^ 2) (((ham c N).sub aestronglyMeasurable_const).pow 2) fun u ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hab c N u) (hαb c))) 2
  have h1 : ∀ c, Tendsto (fun N ↦ ∫ u in E N, |a c N u - α c| ∂ρ N) atTop (𝓝 0) := fun c ↦
    gnsplit_l1_of_l2 (fun N ↦ (ham c N).sub aestronglyMeasurable_const) (hsq c) (hms c)
  have h2 : Tendsto (fun N ↦ C ^ Fintype.card ι * ∑ c, ∫ u in E N, |a c N u - α c| ∂ρ N +
      (C' + C ^ Fintype.card ι) * (ρ N (E N)ᶜ).toReal) atTop (𝓝 (C ^ Fintype.card ι * ∑ c, 0 +
      (C' + C ^ Fintype.card ι) * 0)) :=
    (tendsto_finsetSum _ fun c _ ↦ h1 c).const_mul _ |>.add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hEt).const_mul _)
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at h2
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun N ↦ ?_) h2
  have hΨi := hint N _ C' (hΨm N) (hΨb N)
  have hdiff : Integrable (fun u ↦ Ψ N u - P) (ρ N) := hΨi.sub (integrable_const _)
  have hE' : ∫ u, Ψ N u ∂ρ N - P = ∫ u, (Ψ N u - P) ∂ρ N := by
    rw [integral_sub hΨi (integrable_const _)]; simp
  rw [hE', Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_add_compl (hE N) hdiff.abs]
  refine add_le_add ?_ ?_
  · calc ∫ u in E N, |Ψ N u - P| ∂ρ N = ∫ u in E N, |∏ c, a c N u - P| ∂ρ N := by
          refine setIntegral_congr_ae (hE N) ?_
          filter_upwards [hΨ N] with u hu hmem
          simp only [hu hmem]
      _ ≤ ∫ u in E N, C ^ Fintype.card ι * ∑ c, |a c N u - α c| ∂ρ N := by
          refine setIntegral_mono_on ?_ ?_ (hE N) fun u _ ↦ ?_
          · exact (hint N _ (C ^ Fintype.card ι + C ^ Fintype.card ι) (habsm N _ ((Finset.aestronglyMeasurable_fun_prod _
              fun c _ ↦ ham c N).sub aestronglyMeasurable_const)) fun u ↦ by
                rw [abs_abs]
                refine (abs_sub _ _).trans (add_le_add ?_ hP)
                rw [Finset.abs_prod]
                exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ hab c N u).trans (by simp)).integrableOn
          · exact (integrable_finsetSum _ fun c _ ↦ (hint N _ (C + C) (habsm N _ ((ham c N).sub aestronglyMeasurable_const))
              fun u ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hab c N u) (hαb c)))).const_mul _ |>.integrableOn
          · exact gnsplit_prod_sub_le hC (fun c ↦ a c N u) α Finset.univ (fun c ↦ hab c N u) hαb |>.trans (by simp)
      _ = C ^ Fintype.card ι * ∑ c, ∫ u in E N, |a c N u - α c| ∂ρ N := by
          rw [integral_const_mul, integral_finsetSum]
          intro c _
          exact (hint N _ (C + C) (habsm N _ ((ham c N).sub aestronglyMeasurable_const))
            fun u ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hab c N u) (hαb c))).integrableOn
  · calc ∫ u in (E N)ᶜ, |Ψ N u - P| ∂ρ N ≤ ∫ u in (E N)ᶜ, (C' + C ^ Fintype.card ι) ∂ρ N := by
          refine setIntegral_mono_on hdiff.abs.integrableOn (integrable_const _).integrableOn (hE N).compl fun u _ ↦ ?_
          exact (abs_sub _ _).trans (add_le_add (hΨb N u) hP)
      _ = (C' + C ^ Fintype.card ι) * (ρ N (E N)ᶜ).toReal := by
          simp [Measure.real, mul_comm]

end IntermittentField
