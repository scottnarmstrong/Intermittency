module

public import MatrixChaos.Composition.Double.Limit.Modif
public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.isTreeData_of_doubleLimitHyp
import MatrixChaos.Frozen.tendsto_integral_eulerLimit_tree
import MatrixChaos.Frozen.tendsto_kernel_of_doubleLimitHyp
import MatrixChaos.Composition.NvJacobian.Transfer
import MatrixChaos.Common.Law.Convergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The double limit for the Euler products of the noise Jacobians

Lemma 6.1(ii) applied to the drivers `B^γ_i(τ) = β (D W_{(τ/γ) ∧ u_i}(x_i))ᵗ`
(`sections/07-pf-composition.tex:71`): the Euler limits `N_{u_i}(x_i)` of Theorem 3.6(i) converge
jointly in law to `(𝐅^𝒯(v_i))_i`, with all moments of polynomial growth. The horizon is
`Λ > max_i λ_i`, and the times are cut at `Λ/γ`, which does not matter for small `γ`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 3.6(ii) for the Euler limits `N^γ_i` of the backward equations at the fixed points
`x_i`: some choice of `L²` limits `N γ i` of the dyadic Euler products of `√γ (D W(x_i))ᵗ` on
`[0, u_i]` (for small `γ`) converges jointly in law to `(𝐅^𝒯(v_i))_i`, with all moments of
polynomial growth. -/
theorem IsCompNoise.exists_tendsto_integral_nvEuler_tree {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P W Q) (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) {m : ℕ}
    {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) (T : RootedMetricTree m)
    (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    ∃ N : ℝ → Fin m → Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, TendstoInL2 P (fun n : ℕ => eulerProduct
        (nvJac W (x γ i)) (Real.sqrt γ) (u γ i).toNNReal (2 ^ n)) atTop (N γ i)) ∧
      (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => N γ i ω) ∂P) (𝓝[>] 0)
          (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
      ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
        (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
        Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
        Tendsto (fun γ => ∫ ω, f (fun i => N γ i ω) ∂P) (𝓝[>] 0)
          (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) := by
  have := hW.gaussian.isProbabilityMeasure
  have hlam0 (i : Fin m) : 0 ≤ lam i := (h.1 i).1
  have hsum : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hlam0 i
  set Λ : ℝ≥0 := (1 + ∑ i, lam i).toNNReal with hΛ
  have hΛlt (i : Fin m) : lam i < (Λ : ℝ) := by
    rw [hΛ, Real.coe_toNNReal _ (by linarith)]
    have := Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)
    linarith
  set t : ℝ → Fin m → ℝ≥0 := fun γ i => min (u γ i).toNNReal (Λ / γ.toNNReal) with ht
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have htu : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, t γ i = (u γ i).toNNReal := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [hJ, (h.1 i).2.eventually_lt_const (hΛlt i)] with γ hγ hlt
    refine min_eq_left ((le_div_iff₀ (Real.toNNReal_pos.2 hγ.1)).2 ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (hu γ hγ i),
      Real.coe_toNNReal _ hγ.1.le, mul_comm]
    exact hlt.le
  obtain ⟨C₀, hC₀⟩ := exists_abs_nvSig_le (d := d) (m := m) hQ
  -- the covariance limit, Lemma 6.1(i)
  have hSiglim (i j : Fin m) : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.Icc (0 : ℝ) Λ →
      Tendsto (fun γ => nvSig Q γ.toNNReal (t γ) (x γ) i j τ)
        (𝓝[>] 0) (𝓝 (if τ < lam₂ i j then chat d else 0)) := by
    filter_upwards [Measure.ae_ne volume (lam₂ i j)] with τ hτ hτΛ
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c =>
      tendsto_pi_nhds.2 fun e => ?_
    have hker := MatrixChaos.tendsto_kernel_of_doubleLimitHyp hu h (hQ.continuous_nvKer a b c e)
      (hQ.bound_nvKer a b c e) (hQ.tendsto_nvKer a b c e) i j hτΛ.1 hτ
    have hlim : (if τ < lam₂ i j then chat d else 0) a b c e =
        (if τ < lam₂ i j then (1 : ℝ) else 0) * nvKer Q a b c e 0 := by
      split_ifs <;> simp [hQ.nvKer_zero hd]
    rw [hlim]
    refine hker.congr' ?_
    filter_upwards [hJ, htu] with γ hγ hγt
    have hcast : ((γ.toNNReal : ℝ≥0) : ℝ) * (min (t γ i) (t γ j) : ℝ≥0) =
        γ * min (u γ i) (u γ j) := by
      rw [hγt, hγt, NNReal.coe_min, Real.coe_toNNReal _ hγ.1.le,
        Real.coe_toNNReal _ (hu γ hγ i), Real.coe_toNNReal _ (hu γ hγ j)]
    unfold nvSig
    rw [hcast, Real.coe_toNNReal _ hγ.1.le]
    split_ifs <;> simp
  -- the drivers
  have hex : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ, _ :=
    fun γ hγ => hW.exists_nvEulerDriver hQ (Real.sqrt γ) γ.toNNReal
      (Real.toNNReal_pos.2 hγ.1) (by rw [Real.sq_sqrt hγ.1.le, Real.coe_toNNReal _ hγ.1.le])
      (t γ) (x γ) Λ (fun i => min_le_right _ _)
  choose! B hB using hex
  choose N hN using fun γ i =>
    hW.exists_tendstoInL2_eulerProduct_nvJac hQ (Real.sqrt γ) (t γ i) (x γ i)
  have hmain := MatrixChaos.tendsto_integral_eulerLimit_tree hd Λ C₀ (P := P)
    (fun i => ⟨hlam0 i, (hΛlt i).le⟩) (MatrixChaos.isTreeData_of_doubleLimitHyp hu h) T hTh hTb
    B (fun γ => nvSig Q γ.toNNReal (t γ) (x γ))
    (fun γ hγ => (hB γ hγ).1) (fun γ hγ => (hB γ hγ).2.1) (fun γ hγ => (hB γ hγ).2.2.1)
    (fun γ hγ => (hB γ hγ).2.2.2.1) (fun γ hγ => (hB γ hγ).2.2.2.2.1)
    (fun γ hγ τ _ i k l => (hB γ hγ).2.2.2.2.2.1 τ i k l)
    (fun γ _ i j a b c e => measurable_nvSig _ _ _ hQ i j a b c e)
    (fun γ _ i j ρ _ a b c e => hC₀ _ _ _ i j ρ a b c e)
    (fun γ hγ τ _ i j a b c e => (hB γ hγ).2.2.2.2.2.2.1 τ i j a b c e) hSiglim N
    (fun γ hγ i => (hB γ hγ).2.2.2.2.2.2.2 i (N γ i) (hN γ i)) hG₀ hΞ
  refine ⟨N, ?_, hmain.1, fun f hf hg => ?_⟩
  · filter_upwards [htu] with γ hγt i
    have := hN γ i
    rwa [hγt i] at this
  · obtain ⟨-, hint, hlim⟩ := hmain.2 f hf hg
    exact ⟨hint, hlim⟩

end MatrixChaos
