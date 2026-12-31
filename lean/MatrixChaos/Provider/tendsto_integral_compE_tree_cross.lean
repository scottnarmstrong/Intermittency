module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.CrossDoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_path
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Composition.BackProv.Measurable
import MatrixChaos.Composition.Double.Coupling3.General
import MatrixChaos.Composition.Double.Cross.Intensity
import MatrixChaos.Composition.Double.CrossDriver.Driver
import MatrixChaos.Composition.Double.Limit.Final
import MatrixChaos.Composition.Double.Limit.Law
import MatrixChaos.Frozen.isTreeData_of_crossDoubleLimitHyp
import MatrixChaos.Frozen.tendsto_integral_eulerLimit_tree

/-! Proof of `MatrixChaos.tendsto_integral_compE_tree_cross`.

Theorem 3.6(iv) (`sections/07-pf-composition.tex:75-77`), following the proof of (ii) with the
intensity `g_γ(v) = γ / (1 + ρ γ e^{2γv})` (`∫₀ᵘ g_γ = crossClock γ (ρ γ) u`). The drivers in the
`τ` clock and the `L²` limits `N^γ_i` of their Euler products come from
`IsCompNoise.exists_crossEulerDriver` (the times are cut at `crossClock ≤ Λ = 1 + ∑ λ_i`, which
holds eventually). Lemma 6.1(ii) (`tendsto_integral_eulerLimit_tree`, covariance density
`crossKernel`, `tendsto_crossKernel`) gives the limits of the `N^γ_i`; `E_{u_i}(x_i)` is `L²`-close
to `N^γ_i` by the coupling bound `integral_frobNorm_compE_sub_le_gen`, so the conclusions transfer
(`tendsto_integral_tree_of_sq_close`); the moments of `E` come from
`integral_one_add_sum_frobNorm_compE_le_of_continuous`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

open Classical in
/-- Theorem 3.6(iv), values: with `R`, `ρ` and the hypothesis as in
`isTreeData_of_crossDoubleLimitHyp`, let the composition chaos `E^γ` be defined with
`γ(u)^{1/2} W(du, ·)`, `γ(u) = γ / (1 + ρ e^{2γu})`, in place of `β W(du, ·)` (a flow `φ γ` of
intensity `γ(·)`), and let `𝒯` have the heights `λ_i` and branch heights `λ_ij`. Then the
conclusions of (ii) hold. -/
theorem tendsto_integral_compE_tree_cross (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      IsCompFlow P W (fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v))) (φ γ))
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂)
    (T : RootedMetricTree m) (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
        Integrable (fun ω => f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  classical
  have hlam0 (i : Fin m) : 0 ≤ lam i := (h.1 i).1
  have hsum : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hlam0 i
  set Λ : ℝ := 1 + ∑ i, lam i with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛlt (i : Fin m) : lam i < Λ := by
    have := Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)
    linarith
  have hρ0 (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ ρ γ := (hρ γ hγ).1
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hbig : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, crossClock γ (ρ γ) (u γ i) < Λ :=
    eventually_all.2 fun i => (h.1 i).2.eventually_lt_const (hΛlt i)
  -- the times are cut at `crossClock ≤ Λ`
  obtain ⟨t, htu, htΛ⟩ : ∃ t : ℝ → Fin m → ℝ≥0,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, t γ i = (u γ i).toNNReal) ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, crossClock γ (ρ γ) (t γ i) ≤ ((Λ.toNNReal : ℝ≥0) : ℝ) := by
    refine ⟨fun γ i => if crossClock γ (ρ γ) (u γ i) ≤ Λ then (u γ i).toNNReal else 0, ?_, ?_⟩
    · filter_upwards [hbig] with γ hb i
      exact ite_eq_left (hb i).le
    · intro γ hγ i
      rw [Real.coe_toNNReal _ hΛ0]
      by_cases hc : crossClock γ (ρ γ) (u γ i) ≤ Λ
      · simpa only [ite_eq_left hc, Real.coe_toNNReal _ (hu γ hγ i)] using hc
      · simp only [ite_eq_right hc, NNReal.coe_zero]
        simpa [crossClock] using hΛ0
  -- the drivers in the `τ` clock
  have hex : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ, _ :=
    fun γ hγ => hW.exists_crossEulerDriver hQ hγ.1 (hρ0 γ hγ)
      (g := fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v))) (fun _ => rfl) (t γ) (x γ)
      Λ.toNNReal (htΛ γ hγ)
  choose! B hB using hex
  choose! N hN using fun γ (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) i => (hB γ hγ).2.2.2.2.2.2.2 i
  obtain ⟨C₀, hC₀0, hC₀⟩ := hQ.exists_abs_nvKer_le
  -- the covariance limit, Lemma 6.1(i)
  have hSiglim (i j : Fin m) : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Icc (0 : ℝ) (Λ.toNNReal : ℝ≥0) →
      Tendsto (fun γ => (fun k l k' l' : Fin d =>
        crossKernel (nvKer Q k l k' l') γ (ρ γ) (x γ i) (x γ j) (t γ i) (t γ j) s))
        (𝓝[>] 0) (𝓝 (if s < lam₂ i j then chat d else 0)) := by
    filter_upwards [Measure.ae_ne volume (lam₂ i j)] with s hs hsΛ
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c =>
      tendsto_pi_nhds.2 fun e => ?_
    have hker := tendsto_crossKernel hu (fun γ hγ => hρ0 γ hγ) h (hQ.continuous_nvKer a b c e)
      (hQ.tendsto_nvKer a b c e) i j hsΛ.1 hs
    have hlim : (if s < lam₂ i j then chat d else 0) a b c e =
        (if s < lam₂ i j then (1 : ℝ) else 0) * nvKer Q a b c e 0 := by
      split_ifs <;> simp [hQ.nvKer_zero hd]
    rw [hlim]
    refine hker.congr' ?_
    filter_upwards [hJ, htu] with γ hγ hγt
    rw [hγt i, hγt j, Real.coe_toNNReal _ (hu γ hγ i), Real.coe_toNNReal _ (hu γ hγ j)]
  have hmain := MatrixChaos.tendsto_integral_eulerLimit_tree hd Λ.toNNReal C₀ (P := P)
    (fun i => ⟨hlam0 i, by rw [Real.coe_toNNReal _ hΛ0]; exact (hΛlt i).le⟩)
    (MatrixChaos.isTreeData_of_crossDoubleLimitHyp hu hρ h) T hTh hTb B
    (fun γ i j s k l k' l' =>
      crossKernel (nvKer Q k l k' l') γ (ρ γ) (x γ i) (x γ j) (t γ i) (t γ j) s)
    (fun γ hγ => (hB γ hγ).1) (fun γ hγ => (hB γ hγ).2.1) (fun γ hγ => (hB γ hγ).2.2.1)
    (fun γ hγ => (hB γ hγ).2.2.2.1) (fun γ hγ => (hB γ hγ).2.2.2.2.1)
    (fun γ hγ τ _ i k l => (hB γ hγ).2.2.2.2.2.1 τ i k l)
    (fun γ hγ i j k l k' l' => measurable_crossKernel (hQ.continuous_nvKer k l k' l') hγ.1
      (hρ0 γ hγ) _ _ _ _)
    (fun γ _ i j s _ k l k' l' => abs_crossKernel_le (hC₀ k l k' l') hC₀0 _ _ _ _ _ _ _)
    (fun γ hγ τ _ i j k l k' l' => (hB γ hγ).2.2.2.2.2.2.1 τ i j k l k' l') hSiglim N
    (fun γ hγ i => (hN γ hγ i).2) hG₀ hΞ
  let A : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ :=
    fun γ ω i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)
  have hAm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P := fun γ hγ =>
    (measurable_pi_iff.2 fun i => (hφ γ hγ).measurable_compE zero_le (x γ i)).aemeasurable
  have hBm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (fun ω i => N γ i ω) P := fun γ hγ =>
    aemeasurable_pi_iff.2 fun i => ((aemeasurable_pi_iff.2 fun a =>
      aemeasurable_pi_iff.2 fun b => ((hN γ hγ i).1.1 a b).aestronglyMeasurable.aemeasurable) :
        AEMeasurable (fun ω => N γ i ω) P)
  -- moments of `E`
  have hAint : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ,
      Integrable (fun ω => (1 + ∑ i, frobNorm (A γ ω i)) ^ k) P := fun γ hγ k =>
    (integral_one_add_sum_frobNorm_compE_le_of_continuous hd hQ hW
      (g := fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v)))
      (continuous_crossIntensity (hρ0 γ hγ)) (fun r => (crossIntensity_bounds hγ.1 (hρ0 γ hγ) r).1)
      (hφ γ hγ) hG₀ (x γ) (fun i => (u γ i).toNNReal) k
      (Λ := ∑ j, crossClock γ (ρ γ) (u γ j)) fun i =>
        (integral_crossIntensity (hu γ hγ i)).trans_le
          (Finset.single_le_sum (f := fun j => crossClock γ (ρ γ) (u γ j))
            (fun j _ => crossClock_nonneg hγ.1 (hρ0 γ hγ) (hu γ hγ j)) (Finset.mem_univ i))).1
  have hAmom : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∫ ω, (1 + ∑ i, frobNorm (A γ ω i)) ^ k ∂P ≤ M := fun k =>
    ⟨((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
      Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))), by
    filter_upwards [hJ, hbig] with γ hγ hb
    exact (integral_one_add_sum_frobNorm_compE_le_of_continuous hd hQ hW
      (g := fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v)))
      (continuous_crossIntensity (hρ0 γ hγ)) (fun r => (crossIntensity_bounds hγ.1 (hρ0 γ hγ) r).1)
      (hφ γ hγ) hG₀ (x γ) (fun i => (u γ i).toNNReal) k (Λ := Λ) fun i =>
        (integral_crossIntensity (hu γ hγ i)).trans_le (hb i).le).2⟩
  -- the coupling
  obtain ⟨C, hC⟩ := integral_frobNorm_compE_sub_le_gen (Q := Q) hd hQ Λ
  have hcoup : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i,
      Integrable (fun ω => frobNorm (A γ ω i - N γ i ω) ^ 2) P ∧
        ∫ ω, frobNorm (A γ ω i - N γ i ω) ^ 2 ∂P ≤ C * γ := by
    filter_upwards [hJ, hbig, htu] with γ hγ hb ht i
    have hNi := (hN γ hγ i).1
    rw [ht i] at hNi
    exact hC P W hW γ hγ.1 _ (continuous_crossIntensity (hρ0 γ hγ))
      (crossIntensity_bounds hγ.1 (hρ0 γ hγ)) (φ γ) (hφ γ hγ) (x γ i) (u γ i).toNNReal
      ((integral_crossIntensity (hu γ hγ i)).trans_le (hb i).le) (N γ i) hNi
  have hABint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - N γ i ω) ^ 2) P := by
    filter_upwards [hcoup] with γ hγ
    exact integrable_finsetSum _ fun i _ => (hγ i).1
  have hAB : Tendsto (fun γ => ∫ ω, ∑ i, frobNorm (A γ ω i - N γ i ω) ^ 2 ∂P) (𝓝[>] 0)
      (𝓝 0) := by
    have hlim : Tendsto (fun γ : ℝ => (m : ℝ) * (C * γ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun γ : ℝ => (m : ℝ) * (C * γ)) (𝓝 0) (𝓝 ((m : ℝ) * (C * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with γ
      exact integral_nonneg fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
    · filter_upwards [hcoup] with γ hγ
      rw [integral_finsetSum _ fun i _ => (hγ i).1]
      calc ∑ i, ∫ ω, frobNorm (A γ ω i - N γ i ω) ^ 2 ∂P ≤ ∑ _i : Fin m, C * γ :=
            Finset.sum_le_sum fun i _ => (hγ i).2
        _ = (m : ℝ) * (C * γ) := by simp
  exact tendsto_integral_tree_of_sq_close hd T hTh hG₀ hΞ hAm hBm hmain.1
    (fun f hf hg => (hmain.2 f hf hg).2.1) hAint hAmom hABint hAB

end MatrixChaos.Provider
