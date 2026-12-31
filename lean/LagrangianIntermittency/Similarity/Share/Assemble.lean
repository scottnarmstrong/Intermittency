module

public import LagrangianIntermittency.Similarity.Share.Average
public import LagrangianIntermittency.Similarity.Share.Gaussian
public import LagrangianIntermittency.Similarity.Share.Limit

/-! # The share of the intense cells from the convergence in law of the cells (`04-similarity.tex:121-123`)

If the laws of `Y Q` (`Q` uniform among the cells `C N`) converge weakly to `lognormal v` and the means
converge to `1`, then `ℙ[Y > s] → Φ(z)` and `E[Y 1_{Y > s}]/E[Y] → Φ(z + √v)`, `s = exp(-v/2 - √v z)`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real AnomalousScaling
open scoped NNReal ENNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Share

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem tendsto_share_of_cellLaws {P : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (P N)]
    {C : ℕ → Set (Fin d → ℤ)} (hC : ∀ N, (C N).Finite) (hne : ∀ N, (C N).Nonempty)
    {Y : ℕ → (Fin d → ℤ) → Ω → ℝ} (hY : ∀ N, ∀ y ∈ C N, AEMeasurable (Y N y) (P N))
    (hY0 : ∀ N, ∀ y ∈ C N, ∀ ω, 0 ≤ Y N y ω) {v : ℝ≥0} (hv : v ≠ 0)
    (hweak : ∀ G : ℝ →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, cellAvg (C N) (fun y ↦ G (Y N y ω)) ∂P N) atTop
      (𝓝 (∫ x, G x ∂lognormal v)))
    (hint : ∀ᶠ N in atTop, ∀ y ∈ C N, Integrable (Y N y) (P N))
    (hmean : Tendsto (fun N ↦ ∫ ω, cellAvg (C N) (fun y ↦ Y N y ω) ∂P N) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (C N) fun y ↦
        if exp (-(v : ℝ) / 2 - √(v : ℝ) * z) < Y N y ω then 1 else 0) ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) z))) ∧
    Tendsto (fun N ↦ (∫⁻ ω, ENNReal.ofReal (cellAvg (C N) fun y ↦
          if exp (-(v : ℝ) / 2 - √(v : ℝ) * z) < Y N y ω then Y N y ω else 0) ∂P N) /
        ∫⁻ ω, ENNReal.ofReal (cellAvg (C N) fun y ↦ Y N y ω) ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (z + √(v : ℝ))))) := by
  set s := exp (-(v : ℝ) / 2 - √(v : ℝ) * z) with hs
  have hpm : ∀ N, IsProbabilityMeasure (cellLaw (P N) (hC N) (Y N)) := fun N ↦
    isProbabilityMeasure_cellLaw (hC := hC N) (hne N) (hY N)
  have hmeas1 : Measurable fun x : ℝ ↦ if s < x then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hmeas2 : Measurable fun x : ℝ ↦ if s < x then x else 0 :=
    Measurable.ite measurableSet_Ioi measurable_id' measurable_const
  -- weak convergence of the cell laws
  have hρ : ∀ G : ℝ →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, G x ∂cellLaw (P N) (hC N) (Y N)) atTop
      (𝓝 (∫ x, G x ∂lognormal v)) := fun G ↦ by
    refine (hweak G).congr fun N ↦ ?_
    exact ((integral_cellLaw (hC := hC N) (hne N) G.continuous.measurable (hY N) fun y hy ↦
      Integrable.of_bound (G.continuous.measurable.comp_aemeasurable (hY N y hy)).aestronglyMeasurable
        ‖G‖ (ae_of_all _ fun ω ↦ G.norm_coe_le_norm _))).2.symm
  obtain ⟨h1, h2⟩ := tendsto_share_limits hρ (fun N ↦ ae_nonneg_cellLaw (hC := hC N) (hY N) (hY0 N))
    (ae_nonneg_lognormal v) (lognormal_singleton hv) (s := s) (exp_pos _).le
  have hbdd : ∀ N, ∀ y ∈ C N, Integrable (fun ω ↦ if s < Y N y ω then (1 : ℝ) else 0) (P N) :=
    fun N y hy ↦ Integrable.of_bound (hmeas1.comp_aemeasurable (hY N y hy)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hnn1 : ∀ N ω, 0 ≤ cellAvg (C N) fun y ↦ if s < Y N y ω then (1 : ℝ) else 0 := fun N ω ↦
    cellAvg_nonneg (hC N) (F := fun y ↦ if s < Y N y ω then (1 : ℝ) else 0)
      fun y _ ↦ by split_ifs <;> norm_num
  -- the share of cells above `s`
  have hA : ∀ N, ∫ ω, cellAvg (C N) (fun y ↦ if s < Y N y ω then (1 : ℝ) else 0) ∂P N =
      (cellLaw (P N) (hC N) (Y N)).real (Ioi s) := fun N ↦ by
    have := hpm N
    rw [← integral_ite_one]
    exact (integral_cellLaw (hC := hC N) (hne N) hmeas1 (hY N) (hbdd N)).2.symm
  have tA : Tendsto (fun N ↦ ∫ ω, cellAvg (C N) (fun y ↦ if s < Y N y ω then (1 : ℝ) else 0) ∂P N)
      atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
    rw [← lognormal_real_Ioi hv z]
    exact h1.congr fun N ↦ (hA N).symm
  refine ⟨?_, ?_⟩
  · refine (ENNReal.tendsto_ofReal tA).congr fun N ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_cellAvg (hC N) (F := fun y ω ↦ if s < Y N y ω then (1 : ℝ) else 0) (hbdd N))
      (ae_of_all _ (hnn1 N))
  -- the share of the dissipation carried by the cells above `s`
  have hYint : ∀ N, (∀ y ∈ C N, Integrable (Y N y) (P N)) → ∀ y ∈ C N,
      Integrable (fun ω ↦ if s < Y N y ω then Y N y ω else 0) (P N) := fun N hN y hy ↦
    (hN y hy).mono (hmeas2.comp_aemeasurable (hY N y hy)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hnn2 : ∀ N ω, 0 ≤ cellAvg (C N) fun y ↦ if s < Y N y ω then Y N y ω else 0 := fun N ω ↦
    cellAvg_nonneg (hC N) (F := fun y ↦ if s < Y N y ω then Y N y ω else 0)
      fun y hy ↦ by split_ifs <;> [exact hY0 N y hy ω; exact le_rfl]
  have hnn3 : ∀ N ω, 0 ≤ cellAvg (C N) fun y ↦ Y N y ω := fun N ω ↦
    cellAvg_nonneg (hC N) (F := fun y ↦ Y N y ω) fun y hy ↦ hY0 N y hy ω
  have hid := lognormal_integral_id v
  have hL : ∫ x, (if s < x then x else 0) ∂lognormal v = 1 - ∫ x, (if x ≤ s then x else 0) ∂lognormal v := by
    linarith [integral_ite_lt_add_le (lognormal v) hid.1 s, hid.2]
  have hnum : ∀ᶠ N in atTop, ∫ ω, cellAvg (C N) (fun y ↦ if s < Y N y ω then Y N y ω else 0) ∂P N =
      ∫ ω, cellAvg (C N) (fun y ↦ Y N y ω) ∂P N - ∫ x, (if x ≤ s then x else 0) ∂cellLaw (P N) (hC N) (Y N) := by
    filter_upwards [hint] with N hN
    have := hpm N
    obtain ⟨hi, he⟩ := integral_cellLaw (hC := hC N) (hne N) measurable_id' (hY N) hN
    rw [← (integral_cellLaw (hC := hC N) (hne N) hmeas2 (hY N) (hYint N hN)).2,
      ← he]
    linarith [integral_ite_lt_add_le (cellLaw (P N) (hC N) (Y N)) hi s]
  have tB : Tendsto (fun N ↦ ∫ ω, cellAvg (C N) (fun y ↦ if s < Y N y ω then Y N y ω else 0) ∂P N)
      atTop (𝓝 (cdf (gaussianReal 0 1) (z + √(v : ℝ)))) := by
    rw [← lognormal_integral_ite hv z, hL]
    exact (hmean.sub h2).congr' (hnum.mono fun N hN ↦ hN.symm)
  have hden : ∀ᶠ N in atTop, ENNReal.ofReal (∫ ω, cellAvg (C N) (fun y ↦ Y N y ω) ∂P N) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (C N) fun y ↦ Y N y ω) ∂P N := by
    filter_upwards [hint] with N hN
    exact ofReal_integral_eq_lintegral_ofReal (integrable_cellAvg (hC N) (F := Y N) hN)
      (ae_of_all _ (hnn3 N))
  have hnumL : ∀ᶠ N in atTop, ENNReal.ofReal (∫ ω, cellAvg (C N) (fun y ↦ if s < Y N y ω then Y N y ω else 0) ∂P N) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (C N) fun y ↦ if s < Y N y ω then Y N y ω else 0) ∂P N := by
    filter_upwards [hint] with N hN
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_cellAvg (hC N) (F := fun y ω ↦ if s < Y N y ω then Y N y ω else 0) (hYint N hN))
      (ae_of_all _ (hnn2 N))
  have := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal tB) (Or.inr (by simp)) (ENNReal.tendsto_ofReal hmean)
    (Or.inl (by simp))
  rw [ENNReal.ofReal_one, div_one] at this
  exact this.congr' ((hnumL.and hden).mono fun N hN ↦ by simp only [hN.1, hN.2])

end LagrangianIntermittency.Share
