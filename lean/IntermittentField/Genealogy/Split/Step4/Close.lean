module

public import IntermittentField.Genealogy.Split.Propagate
import IntermittentField.Genealogy.Split.Slutsky
import IntermittentField.Limits.Convergence.MatSpace

/-! # Adding the ending marks (Step 4 of Lemma 9.2, `06:84-88`)

If the pair laws of the tuples `X` (the continuing marks) converge to `π ⊗ π`, and `Y` is `L²`-close to `Φ ∘ X`
(`Φ` inserts `Id` at the ending marks) with bounded second moments, then the laws of `Y` and of two copies of `Y`
converge to `Φ_* π` and `Φ_* π ⊗ Φ_* π` (`gnsplit_tendsto_of_L2_close`, applied to one and two copies). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

theorem gnsplit_slutsky_ext {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {k k' : ℕ}
    (Φ : (Fin k' → Mat d) → (Fin k → Mat d)) (hΦc : Continuous Φ) (hΦn : ∀ x, ‖x‖ ≤ ‖Φ x‖)
    (μ : ℕ → Measure α) [∀ N, IsProbabilityMeasure (μ N)] (P : ℕ → Measure Ω)
    [∀ N, IsProbabilityMeasure (P N)] (X : ℕ → α × Ω → Fin k' → Mat d) (Y : ℕ → α × Ω → Fin k → Mat d)
    (hX : ∀ N, AEMeasurable (X N) ((μ N).prod (P N))) (hY : ∀ N, AEMeasurable (Y N) ((μ N).prod (P N)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2) ∂(μ N).prod (P N) ≤
      ENNReal.ofReal (δ N))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖Y N θ‖ ^ 2) ∂(μ N).prod (P N) ≤ ENNReal.ofReal C)
    (π : Measure (Fin k' → Mat d)) [IsProbabilityMeasure π]
    (hpair : (∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ q : α × (Ω × Ω),
        ENNReal.ofReal (‖(X N (q.1, q.2.1), X N (q.1, q.2.2))‖ ^ 2) ∂(μ N).prod ((P N).prod (P N)) ≤
          ENNReal.ofReal C) →
      ∀ g : ((Fin k' → Mat d) × (Fin k' → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω',
        g (X N (u, ω), X N (u, ω')) ∂P N ∂P N ∂μ N) atTop (𝓝 (∫ x, g x ∂π.prod π))) :
    (∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (Y N (u, ω)) ∂P N ∂μ N) atTop
      (𝓝 (∫ x, g x ∂π.map Φ))) ∧
    (∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω',
      g (Y N (u, ω), Y N (u, ω')) ∂P N ∂P N ∂μ N) atTop (𝓝 (∫ x, g x ∂(π.map Φ).prod (π.map Φ)))) := by
  have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hΦm : Measurable Φ := hΦc.measurable
  have hΦX : ∀ N, AEMeasurable (fun θ ↦ Φ (X N θ)) ((μ N).prod (P N)) := fun N ↦ hΦm.comp_aemeasurable (hX N)
  have hδ' : Tendsto (fun N ↦ ENNReal.ofReal (δ N)) atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal hδ
  have hc1 : Tendsto (fun N ↦ ∫⁻ θ, ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2) ∂(μ N).prod (P N)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ' (Eventually.of_forall fun _ ↦ zero_le) hclose
  -- second moments of `X`
  obtain ⟨C, hC⟩ := hmom
  have hmX : ∃ C' : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖X N θ‖ ^ 2) ∂(μ N).prod (P N) ≤ ENNReal.ofReal C' := by
    refine ⟨2 * max C 0 + 2, ?_⟩
    filter_upwards [hC, hclose, hδ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1) |> fun h ↦ h)] with N h1 h2 h3
    have hpt : ∀ θ, ENNReal.ofReal (‖X N θ‖ ^ 2) ≤ 2 * ENNReal.ofReal (‖Y N θ‖ ^ 2) +
        2 * ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2) := fun θ ↦ by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : ‖Φ (X N θ)‖ ≤ ‖Φ (X N θ) - Y N θ‖ + ‖Y N θ‖ := by
        simpa using norm_add_le (Φ (X N θ) - Y N θ) (Y N θ)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) ((hΦn (X N θ)).trans h4) 2
      nlinarith [sq_nonneg (‖Φ (X N θ) - Y N θ‖ - ‖Y N θ‖)]
    calc _ ≤ ∫⁻ θ, (2 * ENNReal.ofReal (‖Y N θ‖ ^ 2) + 2 * ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2))
          ∂(μ N).prod (P N) := lintegral_mono hpt
      _ = 2 * ∫⁻ θ, ENNReal.ofReal (‖Y N θ‖ ^ 2) ∂(μ N).prod (P N) +
          2 * ∫⁻ θ, ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2) ∂(μ N).prod (P N) := by
        have hB : AEMeasurable (fun θ ↦ ENNReal.ofReal (‖Φ (X N θ) - Y N θ‖ ^ 2)) ((μ N).prod (P N)) :=
          (((hΦX N).sub (hY N)).norm.pow_const 2).ennreal_ofReal
        have hA : AEMeasurable (fun θ ↦ ENNReal.ofReal (‖Y N θ‖ ^ 2)) ((μ N).prod (P N)) :=
          ((hY N).norm.pow_const 2).ennreal_ofReal
        rw [lintegral_add_left' (hA.const_mul _), lintegral_const_mul'' _ hA, lintegral_const_mul'' _ hB]
      _ ≤ 2 * ENNReal.ofReal (max C 0) + 2 * ENNReal.ofReal 1 :=
        add_le_add (mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _)
          (mul_le_mul_right (h2.trans (ENNReal.ofReal_le_ofReal h3)) _)
      _ ≤ ENNReal.ofReal (2 * max C 0 + 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (le_max_right _ _)) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left C 0])
  have hp := hpair (gnsplit_pair_moment_ev μ P X hX hmX)
  have : IsProbabilityMeasure (π.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
  have hw1 : ∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (Φ (X N (u, ω))) ∂P N ∂μ N) atTop
      (𝓝 (∫ x, g x ∂π.map Φ)) := fun g ↦ by
    have h := hp ((g.compContinuous ⟨Φ, hΦc⟩).compContinuous ⟨Prod.fst, continuous_fst⟩)
    have e2 : ∫ x, ((g.compContinuous ⟨Φ, hΦc⟩).compContinuous ⟨Prod.fst, continuous_fst⟩) x ∂π.prod π =
        ∫ x, g x ∂π.map Φ := by
      rw [integral_map hΦm.aemeasurable g.continuous.aestronglyMeasurable]
      simpa using integral_prod_mul (μ := π) (ν := π) (fun x ↦ g (Φ x)) (fun _ ↦ (1 : ℝ))
    rw [e2] at h
    simpa [integral_const] using h
  have hS1 : ∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (Y N (u, ω)) ∂P N ∂μ N) atTop
      (𝓝 (∫ x, g x ∂π.map Φ)) := fun g ↦ by
    have := gnsplit_tendsto_of_L2_close (fun N ↦ (μ N).prod (P N)) (fun N θ ↦ Φ (X N θ)) Y hΦX hY (π.map Φ)
      hc1 ⟨C, hC⟩ (fun g ↦ (hw1 g).congr fun N ↦
        (gnsplit_integral_prod_bcf (μ N) (P N) _ (hΦX N) g).symm) g
    exact this.congr fun N ↦ gnsplit_integral_prod_bcf (μ N) (P N) (Y N) (hY N) g
  refine ⟨hS1, fun g ↦ ?_⟩
  set X2 : ℕ → α × (Ω × Ω) → (Fin k → Mat d) × (Fin k → Mat d) :=
    fun N q ↦ (Φ (X N (q.1, q.2.1)), Φ (X N (q.1, q.2.2))) with hX2d
  set Y2 : ℕ → α × (Ω × Ω) → (Fin k → Mat d) × (Fin k → Mat d) :=
    fun N q ↦ (Y N (q.1, q.2.1), Y N (q.1, q.2.2)) with hY2d
  have hX2 : ∀ N, AEMeasurable (X2 N) ((μ N).prod ((P N).prod (P N))) := fun N ↦
    (gnsplit_ae_fst (P N) (hΦX N)).prodMk (gnsplit_ae_snd (P N) (hΦX N))
  have hY2 : ∀ N, AEMeasurable (Y2 N) ((μ N).prod ((P N).prod (P N))) := fun N ↦
    (gnsplit_ae_fst (P N) (hY N)).prodMk (gnsplit_ae_snd (P N) (hY N))
  have hδ0 : Tendsto (fun N ↦ ENNReal.ofReal (max (δ N) 0 + max (δ N) 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ max (δ N) 0) atTop (𝓝 0) := by
      simpa using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
    have := ENNReal.tendsto_ofReal (h1.add h1)
    simpa using this
  have hc2 : Tendsto (fun N ↦ ∫⁻ q, ENNReal.ofReal (‖X2 N q - Y2 N q‖ ^ 2) ∂(μ N).prod ((P N).prod (P N)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ0
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hclose] with N hN
    exact gnsplit_pair_moment (B := fun θ ↦ Φ (X N θ) - Y N θ) ((hΦX N).sub (hY N)) (le_max_right _ _)
      (hN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨C2, hC2⟩ := gnsplit_pair_moment_ev μ P Y hY ⟨C, hC⟩
  have := gnsplit_tendsto_of_L2_close (fun N ↦ (μ N).prod ((P N).prod (P N))) X2 Y2 hX2 hY2
    ((π.map Φ).prod (π.map Φ)) hc2 ⟨C2, hC2⟩ (fun g ↦ ?_) g
  · exact this.congr fun N ↦ gnsplit_integral_prod_pair (μ N) (P N) (P N) (Y2 N) (hY2 N) g
  · have hPc : Continuous (Prod.map Φ Φ) := by fun_prop
    have h := hp (g.compContinuous ⟨Prod.map Φ Φ, hPc⟩)
    have e2 : ∫ x, (g.compContinuous ⟨Prod.map Φ Φ, hPc⟩) x ∂π.prod π =
        ∫ x, g x ∂(π.map Φ).prod (π.map Φ) := by
      rw [Measure.map_prod_map _ _ hΦm hΦm,
        integral_map (hΦm.prodMap hΦm).aemeasurable g.continuous.aestronglyMeasurable]
      rfl
    rw [e2] at h
    exact h.congr fun N ↦ (gnsplit_integral_prod_pair (μ N) (P N) (P N) (X2 N) (hX2 N) g).symm

end IntermittentField
