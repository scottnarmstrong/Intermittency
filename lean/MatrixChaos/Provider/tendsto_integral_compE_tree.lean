module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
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
import MatrixChaos.Composition.Double.Limit.Euler
import MatrixChaos.Composition.Double.Limit.Final
import MatrixChaos.Composition.Double.Limit.Law
import MatrixChaos.Frozen.integral_frobNorm_compE_sub_le

/-! Proof of `MatrixChaos.tendsto_integral_compE_tree`.

Theorem 3.6(ii) (`sections/07-pf-composition.tex:71`): the Euler products `N^γ_i` of the transposed
Jacobians of the noise (`exists_tendsto_integral_nvEuler_tree`, Lemma 6.1(ii) for the continuous
modifications of the time-changed drivers) satisfy the three conclusions, and `E_{u_i}(x_i)` is
`L²`-close to `N^γ_i` by the coupling bound of Theorem 3.6(i) (`integral_frobNorm_compE_sub_le`),
so the conclusions transfer (`tendsto_integral_tree_of_sq_close`); the moments of `E` come from
`identDistrib_compE_brownianSL` (`integral_one_add_sum_frobNorm_compE_le`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

open Classical in
/-- Theorem 3.6(ii): let `x_i`, `u_i ≥ 0`, depending on `γ ∈ (0, 1]`, satisfy (e.double.hyp),
and `𝒯` be a finite rooted metric tree whose marked vertices have the heights `λ_i` and branch
heights `λ_ij`. As `γ → 0`, `(E_{u_i}(x_i))_i → (𝐅^𝒯(v_i))_i` in law;
`E[f((E_{u_i}(x_i))_i)] → E[f((𝐅^𝒯(v_i))_i)]` for every continuous `f` of polynomial growth; and,
for `e ∈ S^{d-1}`, `(e^{-λ_i} |E_{u_i}(x_i) e|²)_i` converges jointly in law, with all its moments,
to the lognormal cascade of Proposition 2.8(iii) (the products along the paths of independent
factors `exp(2 b^{1/2} N_E - 2 b |E|)`, `N_E ≐ 𝒩(0, |E|)`). -/
theorem tendsto_integral_compE_tree (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ, 0 < γ → IsCompFlow P W (fun _ => γ) (φ γ))
    {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) (T : RootedMetricTree m)
    (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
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
  obtain ⟨N, hN1, hN2, hN3⟩ := hW.exists_tendsto_integral_nvEuler_tree hd hQ hu h T hTh hTb hG₀ hΞ
  have hlam0 (i : Fin m) : 0 ≤ lam i := (h.1 i).1
  set Λ : ℝ := 1 + ∑ i, lam i with hΛ
  have hΛlt (i : Fin m) : lam i < Λ := by
    have := Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)
    linarith
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hbig : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, γ * u γ i < Λ :=
    eventually_all.2 fun i => (h.1 i).2.eventually_lt_const (hΛlt i)
  let A : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ :=
    fun γ ω i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)
  have hAm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P := fun γ hγ =>
    (measurable_pi_iff.2 fun i => (hφ γ hγ.1).measurable_compE zero_le (x γ i)).aemeasurable
  -- a modification of `N` that is measurable for every `γ ∈ (0, 1]`
  have hex : ∃ B : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ,
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (B γ) P) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), B γ = fun ω i => N γ i ω := by
    refine ⟨fun γ => if ∀ i, TendstoInL2 P (fun n : ℕ => eulerProduct
      (nvJac W (x γ i)) (Real.sqrt γ) (u γ i).toNNReal (2 ^ n)) atTop (N γ i) then
        (fun ω i => N γ i ω) else A γ, fun γ hγ => ?_, ?_⟩
    · beta_reduce
      split_ifs with hc
      · exact aemeasurable_pi_iff.2 fun i => ((aemeasurable_pi_iff.2 fun a =>
          aemeasurable_pi_iff.2 fun b => (hc i).1 a b |>.aestronglyMeasurable.aemeasurable) :
            AEMeasurable (fun ω => N γ i ω) P)
      · exact hAm γ hγ
    · filter_upwards [hN1] with γ hγ
      simp [hγ]
  obtain ⟨B, hBm, hBeq⟩ := hex
  have hB1 : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (B γ ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) := fun f =>
    (hN2 f).congr' (by filter_upwards [hBeq] with γ hγ; rw [hγ])
  have hAint : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ,
      Integrable (fun ω => (1 + ∑ i, frobNorm (A γ ω i)) ^ k) P := fun γ hγ k =>
    (integral_one_add_sum_frobNorm_compE_le hd hQ hW hγ.1 (hφ γ hγ.1) hG₀ (x γ)
      (fun i => (u γ i).toNNReal) k (Λ := ∑ i, γ * ((u γ i).toNNReal : ℝ))
      (fun i => Finset.single_le_sum (f := fun j => γ * ((u γ j).toNNReal : ℝ))
        (fun j _ => mul_nonneg hγ.1.le (NNReal.coe_nonneg _)) (Finset.mem_univ i))).1
  have hAmom : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∫ ω, (1 + ∑ i, frobNorm (A γ ω i)) ^ k ∂P ≤ M := fun k =>
    ⟨((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
      Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))), by
    filter_upwards [hJ, hbig] with γ hγ hb
    exact (integral_one_add_sum_frobNorm_compE_le hd hQ hW hγ.1 (hφ γ hγ.1) hG₀ (x γ)
      (fun i => (u γ i).toNNReal) k (Λ := Λ) fun i => by
        rw [Real.coe_toNNReal _ (hu γ hγ i)]; exact (hb i).le).2⟩
  -- the coupling
  obtain ⟨C, hC⟩ := integral_frobNorm_compE_sub_le (Q := Q) hd hQ Λ
  have hcoup : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i,
      Integrable (fun ω => frobNorm (A γ ω i - N γ i ω) ^ 2) P ∧
        ∫ ω, frobNorm (A γ ω i - N γ i ω) ^ 2 ∂P ≤ C * γ := by
    filter_upwards [hJ, hbig, hN1] with γ hγ hb hN i
    refine hC P W hW γ hγ.1 (φ γ) (hφ γ hγ.1) (x γ i) (u γ i).toNNReal ?_ (N γ i) (hN i)
    rw [Real.coe_toNNReal _ (hu γ hγ i), le_div_iff₀ hγ.1, mul_comm]
    exact (hb i).le
  have hABint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2) P := by
    filter_upwards [hcoup, hBeq] with γ hγ hB
    rw [hB]
    exact integrable_finsetSum _ fun i _ => (hγ i).1
  have hAB : Tendsto (fun γ => ∫ ω, ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P) (𝓝[>] 0)
      (𝓝 0) := by
    have hlim : Tendsto (fun γ : ℝ => (m : ℝ) * (C * γ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun γ : ℝ => (m : ℝ) * (C * γ)) (𝓝 0) (𝓝 ((m : ℝ) * (C * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with γ
      exact integral_nonneg fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
    · filter_upwards [hcoup, hBeq] with γ hγ hB
      rw [hB]
      rw [integral_finsetSum _ fun i _ => (hγ i).1]
      calc ∑ i, ∫ ω, frobNorm (A γ ω i - N γ i ω) ^ 2 ∂P ≤ ∑ _i : Fin m, C * γ :=
            Finset.sum_le_sum fun i _ => (hγ i).2
        _ = (m : ℝ) * (C * γ) := by simp
  exact tendsto_integral_tree_of_sq_close hd T hTh hG₀ hΞ hAm hBm hB1
    (fun f hf hg => (hN3 f hf hg).1) hAint hAmom hABint hAB

end MatrixChaos.Provider
