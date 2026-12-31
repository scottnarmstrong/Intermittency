module

public import IntermittentField.Exponents.Projections.Approx
public import IntermittentField.Inviscid.Measure.Test
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.TietzeExtension

/-!
# Weak limits of measures carried by `D̄` (Step 3 of Theorem 3.1(d))

If finite measures `μ_i` carried by `D̄ = closedBall 0 (1/2)` have bounded mass, converge on every `χ ∈ C^∞_c(D)` along a
filter `F`, and lose no mass at `∂D`, then `∫ g dμ_i` converges for every continuous `g` (`ivmeasA_tendsto_integral`, Step 5:
approximate `g` by `φ_δ g_δ`), and by Riesz–Markov–Kakutani the limit is integration against a finite measure `λ`
carried by `D̄` (`ivmeasA_exists_limit`).
-/

public section

open MeasureTheory Metric Set Filter Topology CompactlySupported

namespace IntermittentField

section

variable {d : ℕ}

/-- A continuous function is integrable against a finite measure carried by `D̄`. -/
theorem ivmeasA_integrable_of_null {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]
    (h : μ (closedBall (0 : Fin d → ℝ) (1 / 2))ᶜ = 0) {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (1 / 2)).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C ((ae_iff.2 h).mono fun x hx ↦ hC x hx)

/-- **Convergence of integrals of continuous functions** (the argument of Step 5, 07:276-278). -/
theorem ivmeasA_tendsto_integral {F : Filter ℕ} [F.NeBot] {μ : ℕ → Measure (Fin d → ℝ)}
    [∀ i, IsFiniteMeasure (μ i)] (hK : ∀ i, μ i (closedBall (0 : Fin d → ℝ) (1 / 2))ᶜ = 0) {C : ℝ}
    (hC : ∀ᶠ i in F, (μ i).real univ ≤ C)
    (hint : ∀ χ, ivmeasA_IsTest χ → ∃ ℓ, Tendsto (fun i ↦ ∫ x, χ x ∂μ i) F (𝓝 ℓ))
    (hbdry : ∀ ε > 0, ∃ φ, ivmeasA_IsTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ᶠ i in F, (μ i).real univ - ∫ x, φ x ∂μ i ≤ ε)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    ∃ ℓ, Tendsto (fun i ↦ ∫ x, g x ∂μ i) F (𝓝 ℓ) := by
  have hKc : IsCompact (closedBall (0 : Fin d → ℝ) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn hg.continuousOn
  have hae (i) : ∀ᵐ x ∂μ i, x ∈ closedBall (0 : Fin d → ℝ) (1 / 2) := ae_iff.2 (hK i)
  have hIc (i) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Integrable f (μ i) :=
    ivmeasA_integrable_of_null (hK i) hf
  set A : ℝ := max C 0 + 1 with hA
  set B : ℝ := max G 0 + 1 with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have key : ∀ ε > 0, ∃ y₀, ∀ᶠ i in F, |∫ x, g x ∂μ i - y₀| < ε := by
    intro ε hε
    set δ : ℝ := min 1 (ε / (6 * A)) with hδdef
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨φ, hφ, hφ01, hφev⟩ := hbdry (ε / (6 * (B + 1))) (by positivity)
    obtain ⟨gδ, hgδ, hgδK⟩ := exists_contDiff_dist_le_on_compact hg hKc hδ
    have hχ : ivmeasA_IsTest (fun x ↦ φ x * gδ x) :=
      ⟨hφ.1.mul (hgδ.of_le (by exact_mod_cast le_top)), hφ.2.1.mul_right, (tsupport_mul_subset_left).trans hφ.2.2⟩
    obtain ⟨ℓ, hℓ⟩ := hint _ hχ
    refine ⟨ℓ, ?_⟩
    filter_upwards [hC, hφev, hℓ.eventually (Metric.ball_mem_nhds ℓ (by positivity : 0 < ε / 3))]
      with i h1 h2 h3
    have hφi : Integrable φ (μ i) := hIc i hφ.1.continuous
    have hgi : Integrable g (μ i) := hIc i hg
    have hχi : Integrable (fun x ↦ φ x * gδ x) (μ i) :=
      hIc i (hφ.1.continuous.mul hgδ.continuous)
    have hI1 : Integrable (fun x ↦ 1 - φ x) (μ i) := (integrable_const (1 : ℝ)).sub hφi
    have hI2 : Integrable (fun x ↦ (B + δ) * (1 - φ x)) (μ i) := hI1.const_mul (B + δ)
    have hdom : Integrable (fun x ↦ δ + (B + δ) * (1 - φ x)) (μ i) := (integrable_const δ).add hI2
    have hpt : ∀ᵐ x ∂μ i, ‖g x - φ x * gδ x‖ ≤ δ + (B + δ) * (1 - φ x) := by
      filter_upwards [hae i] with x hx
      have h1 := hgδK x hx
      have h2 := hφ01 x
      have h3 := hG x hx
      rw [Real.norm_eq_abs] at h3 ⊢
      have h4 : |gδ x| ≤ B + δ := by
        have := abs_sub_abs_le_abs_sub (gδ x) (g x)
        have hGB : G ≤ max G 0 := le_max_left _ _
        have hδ1 : |gδ x - g x| ≤ δ := h1
        linarith [abs_nonneg (g x)]
      calc |g x - φ x * gδ x| = |(g x - gδ x) + (1 - φ x) * gδ x| := by ring_nf
        _ ≤ |g x - gδ x| + |(1 - φ x) * gδ x| := abs_add_le _ _
        _ ≤ δ + (B + δ) * (1 - φ x) := by
          rw [abs_mul, abs_of_nonneg (by linarith [h2.2] : 0 ≤ 1 - φ x), abs_sub_comm]
          have : |(1 - φ x)| = 1 - φ x := abs_of_nonneg (by linarith [h2.2])
          have h5 : |gδ x - g x| ≤ δ := h1
          nlinarith [abs_nonneg (gδ x), h2.1, h2.2]
    have hnorm := norm_integral_le_of_norm_le hdom hpt
    have hval : ∫ x, (δ + (B + δ) * (1 - φ x)) ∂μ i =
        δ * (μ i).real univ + (B + δ) * ((μ i).real univ - ∫ x, φ x ∂μ i) := by
      rw [integral_add (integrable_const δ) hI2, integral_const, integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hφi, integral_const]
      simp [smul_eq_mul, mul_comm]
    have hsub : ∫ x, (g x - φ x * gδ x) ∂μ i = ∫ x, g x ∂μ i - ∫ x, φ x * gδ x ∂μ i :=
      integral_sub hgi hχi
    rw [hval, hsub, Real.norm_eq_abs] at hnorm
    have hm : 0 ≤ (μ i).real univ := measureReal_nonneg
    have h1' : δ * (μ i).real univ ≤ ε / 6 := by
      calc δ * (μ i).real univ ≤ ε / (6 * A) * A :=
            mul_le_mul (min_le_right _ _) (h1.trans (by rw [hA]; linarith [le_max_left C 0])) hm (by positivity)
        _ = ε / 6 := by field_simp
    have h2' : (B + δ) * ((μ i).real univ - ∫ x, φ x ∂μ i) ≤ ε / 6 := by
      calc (B + δ) * ((μ i).real univ - ∫ x, φ x ∂μ i) ≤ (B + 1) * (ε / (6 * (B + 1))) :=
            (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
              (mul_le_mul_of_nonneg_right (by linarith [min_le_left (1 : ℝ) (ε / (6 * A))])
                (by positivity))
        _ = ε / 6 := by field_simp
    rw [Real.dist_eq] at h3
    calc |∫ x, g x ∂μ i - ℓ| ≤ |∫ x, g x ∂μ i - ∫ x, φ x * gδ x ∂μ i| + |∫ x, φ x * gδ x ∂μ i - ℓ| :=
          abs_sub_le _ _ _
      _ < ε := by linarith
  have hc : Cauchy (map (fun i ↦ ∫ x, g x ∂μ i) F) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨y₀, hy⟩ := key (ε / 2) (by positivity)
    refine ⟨{y | |y - y₀| < ε / 2}, hy, fun x hx y hy' ↦ ?_⟩
    rw [Real.dist_eq]
    have hx' : |x - y₀| < ε / 2 := hx
    have hy'' : |y - y₀| < ε / 2 := hy'
    calc |x - y| = |(x - y₀) - (y - y₀)| := by ring_nf
      _ ≤ |x - y₀| + |y - y₀| := abs_sub _ _
      _ < ε := by linarith
  exact cauchy_map_iff_exists_tendsto.1 hc

end

section

variable {d : ℕ}

/-- **The weak limit** of measures carried by `D̄` along a filter, under the hypotheses of
`ivmeasA_tendsto_integral`: a finite measure `λ` carried by `D̄` with `∫ g dμ_i → ∫ g dλ` for every continuous `g`. -/
theorem ivmeasA_exists_limit {F : Filter ℕ} [F.NeBot] {μ : ℕ → Measure (Fin d → ℝ)}
    [∀ i, IsFiniteMeasure (μ i)] (hK : ∀ i, μ i (closedBall (0 : Fin d → ℝ) (1 / 2))ᶜ = 0) {C : ℝ}
    (hC : ∀ᶠ i in F, (μ i).real univ ≤ C)
    (hint : ∀ χ, ivmeasA_IsTest χ → ∃ ℓ, Tendsto (fun i ↦ ∫ x, χ x ∂μ i) F (𝓝 ℓ))
    (hbdry : ∀ ε > 0, ∃ φ, ivmeasA_IsTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ᶠ i in F, (μ i).real univ - ∫ x, φ x ∂μ i ≤ ε) :
    ∃ lam : Measure (Fin d → ℝ), IsFiniteMeasure lam ∧ lam (closedBall (0 : Fin d → ℝ) (1 / 2))ᶜ = 0 ∧
      ∀ g : (Fin d → ℝ) → ℝ, Continuous g →
        Tendsto (fun i ↦ ∫ x, g x ∂μ i) F (𝓝 (∫ x, g x ∂lam)) := by
  classical
  set K := closedBall (0 : Fin d → ℝ) (1 / 2) with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hae (i) : ∀ᵐ x ∂μ i, x ∈ K := ae_iff.2 (hK i)
  have hIc (i) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Integrable f (μ i) :=
    ivmeasA_integrable_of_null (hK i) hf
  set Ltot : ((Fin d → ℝ) → ℝ) → ℝ := fun g ↦ limUnder F (fun i ↦ ∫ x, g x ∂μ i) with hLtot
  have hT : ∀ g, Continuous g → Tendsto (fun i ↦ ∫ x, g x ∂μ i) F (𝓝 (Ltot g)) := fun g hg ↦ by
    obtain ⟨ℓ, hℓ⟩ := ivmeasA_tendsto_integral hK hC hint hbdry hg
    have h : Ltot g = ℓ := hℓ.limUnder_eq
    rwa [h]
  have hmono : ∀ g₁ g₂, Continuous g₁ → Continuous g₂ → (∀ x ∈ K, g₁ x ≤ g₂ x) → Ltot g₁ ≤ Ltot g₂ :=
    fun g₁ g₂ h₁ h₂ h ↦ le_of_tendsto_of_tendsto' (hT g₁ h₁) (hT g₂ h₂) fun i ↦
      integral_mono_ae (hIc i h₁) (hIc i h₂) ((hae i).mono h)
  have hcongr : ∀ g₁ g₂, Continuous g₁ → Continuous g₂ → (∀ x ∈ K, g₁ x = g₂ x) → Ltot g₁ = Ltot g₂ :=
    fun g₁ g₂ h₁ h₂ h ↦ le_antisymm (hmono _ _ h₁ h₂ fun x hx ↦ (h x hx).le)
      (hmono _ _ h₂ h₁ fun x hx ↦ (h x hx).ge)
  have hadd : ∀ g₁ g₂ : C(Fin d → ℝ, ℝ), Ltot ⇑(g₁ + g₂) = Ltot g₁ + Ltot g₂ := fun g₁ g₂ ↦ by
    refine tendsto_nhds_unique (hT _ (g₁ + g₂).continuous) ?_
    have := (hT g₁ g₁.continuous).add (hT g₂ g₂.continuous)
    refine this.congr fun i ↦ ?_
    exact (integral_add (hIc i g₁.continuous) (hIc i g₂.continuous)).symm
  have hsmul : ∀ (c : ℝ) (g : C(Fin d → ℝ, ℝ)), Ltot ⇑(c • g) = c * Ltot g := fun c g ↦ by
    refine tendsto_nhds_unique (hT _ (c • g).continuous) ?_
    refine ((hT g g.continuous).const_mul c).congr fun i ↦ ?_
    exact (integral_const_mul c _).symm
  choose ext hext using fun f : C(K, ℝ) ↦ ContinuousMap.exists_restrict_eq isClosed_closedBall f
  have hextK : ∀ (f : C(K, ℝ)) (x : K), ext f x = f x := fun f x ↦ DFunLike.congr_fun (hext f) x
  set Λ0 : C(K, ℝ) → ℝ := fun f ↦ Ltot (ext f) with hΛ0
  have hP : ∀ g : C(Fin d → ℝ, ℝ), Λ0 (g.restrict K) = Ltot g := fun g ↦
    hcongr _ _ (ext _).continuous g.continuous fun x hx ↦ hextK (g.restrict K) ⟨x, hx⟩
  have hΛadd : ∀ f h, Λ0 (f + h) = Λ0 f + Λ0 h := fun f h ↦ by
    have : (ext f + ext h).restrict K = f + h := by
      ext x; simp [hextK]
    rw [← this, hP, hadd]
  have hΛsmul : ∀ (c : ℝ) f, Λ0 (c • f) = c * Λ0 f := fun c f ↦ by
    have : (c • ext f).restrict K = c • f := by
      ext x; simp [hextK]
    rw [← this, hP, hsmul]
  have hΛmono : ∀ f h : C(K, ℝ), f ≤ h → Λ0 f ≤ Λ0 h := fun f h hfh ↦
    hmono _ _ (ext f).continuous (ext h).continuous fun x hx ↦ by
      have := hfh ⟨x, hx⟩
      have e1 := hextK f ⟨x, hx⟩
      have e2 := hextK h ⟨x, hx⟩
      simp only at e1 e2
      rw [e1, e2]; exact this
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ Λ0 f.toContinuousMap
      map_add' := fun f h ↦ hΛadd f.toContinuousMap h.toContinuousMap
      map_smul' := fun c f ↦ hΛsmul c f.toContinuousMap
      monotone' := fun f h hfh ↦ hΛmono _ _ hfh }
  refine ⟨(RealRMK.rieszMeasure Λ).map (↑), inferInstance, ?_, fun g hg ↦ ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet.compl]
    rw [Set.preimage_compl, show (Subtype.val ⁻¹' closedBall (0 : Fin d → ℝ) (1 / 2) : Set K) = univ from
      Subtype.coe_preimage_self _, compl_univ, measure_empty]
  · rw [integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
    let f : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
      ⟨fun x : K ↦ g x, hg.comp continuous_subtype_val⟩
    have h1 := RealRMK.integral_rieszMeasure Λ f
    have h2 : Λ f = Ltot g := hP ⟨g, hg⟩
    have h3 : ∫ x : K, g x ∂(RealRMK.rieszMeasure Λ) = Λ f := h1
    rw [h3, h2]
    exact hT g hg

end

end IntermittentField
