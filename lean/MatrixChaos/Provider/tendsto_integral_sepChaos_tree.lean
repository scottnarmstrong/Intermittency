module

public import MatrixChaos.Frozen.Defs.DoubleLimitHyp
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.sepChaos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Frozen.isTreeData_of_doubleLimitHyp
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.tendsto_integral_eulerLimit_tree
import MatrixChaos.Frozen.tendsto_kernel_of_doubleLimitHyp
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Process.Exist.Drivers
import MatrixChaos.Separable.Double.Driver
import MatrixChaos.Separable.Double.Identify
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.tendsto_integral_sepChaos_tree`.

Theorem 4.7 (`sections/08-pf-separable.tex:50-52`): Lemma 6.1(ii) applied to the driver
`B^γ_i(τ) = β X_{(τ/γ) ∧ u_i}(x_i)` on `[0, Λ]`, `Λ > max_i λ_i`, with the covariance limit given
by Lemma 6.1(i). Since Lemma 6.1(ii) asks for the driver for every `γ ∈ (0, 1]`, the times are
`u_i ∧ (Λ/γ)`, which is `u_i` for small `γ`. The integrability for every `γ > 0` comes from the
moments of the Euler limits. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- A function of polynomial growth of finitely many random matrices with all moments is
integrable. -/
private theorem sepDouble_integrable_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {L : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hm : AEMeasurable (fun ω i => Matrix.of.symm (L i ω)) P) {k : ℕ}
    (hmom : ∀ i, MemLp (fun ω => frobNorm (L i ω)) (k : ℝ≥0∞) P)
    {f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ} (hf : Continuous f) {C : ℝ}
    (hk : ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) :
    Integrable (fun ω => f (fun i => L i ω)) P := by
  have hsum : MemLp (fun ω => ∑ i, frobNorm (L i ω)) (k : ℝ≥0∞) P :=
    memLp_finsetSum Finset.univ fun i _ => hmom i
  have hS : MemLp (fun ω => 1 + ∑ i, frobNorm (L i ω)) (k : ℝ≥0∞) P :=
    ((memLp_const (1 : ℝ)).add hsum).ae_eq (.of_forall fun _ => rfl)
  have hf' : Continuous fun A : Fin m → Fin d → Fin d → ℝ => f fun i => Matrix.of (A i) := hf
  have hfm : AEStronglyMeasurable (fun ω => f (fun i => L i ω)) P :=
    (hf'.measurable.comp_aemeasurable hm).aestronglyMeasurable
  refine (hS.integrable_norm_pow'.const_mul |C|).mono' hfm (.of_forall fun ω => ?_)
  have h0 : 0 ≤ 1 + ∑ i, frobNorm (L i ω) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg h0]
  exact (hk _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h0 k))

/-- The chaos has moments of every order. -/
private theorem sepDouble_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (fun ω => frobNorm (sepChaos hX β t y ω)) (k : ℝ≥0∞) P := by
  obtain ⟨C₀, hD⟩ := hX.isEulerDriver_apply β y t
  have hlim := (MatrixChaos.sepChaos_spec hX β t y).1
  simp only [eulerProduct_eq_eulerProd] at hlim
  exact (hD.tendsto_eLpNorm_limit hlim (ENNReal.natCast_ne_top k)).1

/-- Theorem 4.7: let `𝖢 = Ĉ`, `k₀` satisfy (K1) with `κ₀ = 1`, and, for `γ > 0`, `E^γ` be the
separable ordered chaos with a coupling `β(γ)`, `β(γ)² = γ`. Let `x_i`, `u_i ≥ 0`, depending on
`γ`, satisfy (e.double.hyp), and `𝒯` be a tree whose marked vertices have the heights `λ_i` and
branch heights `λ_ij`. Then `(E^γ_{u_i}(x_i))_i → (𝐅^𝒯(v_i))_i` in law as `γ → 0`, and
`E[f(E^γ_{u_1}(x_1), …)] → E[f(𝐅^𝒯(v_1), …)]` for every continuous `f` of polynomial growth. -/
theorem tendsto_integral_sepChaos_tree (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (β : ℝ → ℝ) (hβ : ∀ γ, 0 < γ → β γ ^ 2 = γ)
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
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ, 0 < γ →
        Integrable (fun ω => f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) := by
  -- the horizon `Λ > max_i λ_i`
  have hlam0 (i : Fin m) : 0 ≤ lam i := (h.1 i).1
  have hsum : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hlam0 i
  set Λ : ℝ≥0 := (1 + ∑ i, lam i).toNNReal with hΛ
  have hΛlt (i : Fin m) : lam i < (Λ : ℝ) := by
    rw [hΛ, Real.coe_toNNReal _ (by linarith)]
    have := Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)
    linarith
  -- the truncated times and the driver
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
  obtain ⟨C₀, hC₀⟩ := Separable.exists_abs_doubleSig_le (d := d) (m := m) hk₀.2.1 (1 / 2) (1 / 2)
  -- the covariance limit, Lemma 6.1(i)
  have hk0 : Tendsto k₀ (Bornology.cobounded _) (𝓝 0) := by
    obtain ⟨-, -, -, -, -, α, -, C₁, -, hα, -, -, -, hdec⟩ := hk₀
    have h1 : Tendsto (fun z : EuclideanSpace ℝ (Fin d) => C₁ * (1 + ‖z‖) ^ (-α))
        (Bornology.cobounded _) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hα).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_norm_cobounded_atTop)).const_mul C₁
    exact squeeze_zero_norm hdec h1
  have hSiglim (i j : Fin m) : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.Icc (0 : ℝ) Λ →
      Tendsto (fun γ => Separable.doubleSig k₀ (1 / 2) (1 / 2) γ.toNNReal (t γ) (x γ) i j τ)
        (𝓝[>] 0) (𝓝 (if τ < lam₂ i j then chat d else 0)) := by
    filter_upwards [Measure.ae_ne volume (lam₂ i j)] with τ hτ hτΛ
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun c =>
      tendsto_pi_nhds.2 fun e => ?_
    have hker := (MatrixChaos.tendsto_kernel_of_doubleLimitHyp hu h hk₀.1 hk₀.2.1 hk0 i j
      hτΛ.1 hτ).mul_const (chat d a b c e)
    have hlim : (if τ < lam₂ i j then chat d else 0) a b c e =
        (if τ < lam₂ i j then (1 : ℝ) else 0) * k₀ 0 * chat d a b c e := by
      split_ifs <;> simp [hk₀1]
    rw [hlim]
    refine hker.congr' ?_
    filter_upwards [hJ, htu] with γ hγ hγt
    have hcast : ((γ.toNNReal : ℝ≥0) : ℝ) * (min (t γ i) (t γ j) : ℝ≥0) =
        γ * min (u γ i) (u γ j) := by
      rw [hγt, hγt, NNReal.coe_min, Real.coe_toNNReal _ hγ.1.le,
        Real.coe_toNNReal _ (hu γ hγ i), Real.coe_toNNReal _ (hu γ hγ j)]
    unfold Separable.doubleSig
    rw [hcast, Real.coe_toNNReal _ hγ.1.le]
    split_ifs <;> simp [chat]
  -- Lemma 6.1(ii)
  have hmain := MatrixChaos.tendsto_integral_eulerLimit_tree hd Λ C₀ (P := P)
    (fun i => ⟨hlam0 i, (hΛlt i).le⟩) (MatrixChaos.isTreeData_of_doubleLimitHyp hu h) T hTh hTb
    (fun γ => Separable.doubleDriver X (β γ) γ.toNNReal (t γ) (x γ))
    (fun γ => Separable.doubleSig k₀ (1 / 2) (1 / 2) γ.toNNReal (t γ) (x γ))
    (fun γ _ => Separable.measurable_doubleDriver _ _ _ _ hX)
    (fun γ _ ω => (Separable.continuous_doubleDriver _ _ _ _ hX ω).continuousOn)
    (fun γ _ => Separable.doubleDriver_zero _ _ _ _ hX)
    (fun γ _ => by
      have hg : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
          (fun τ ω i => Matrix.of.symm
            (Separable.doubleDriver X (β γ) γ.toNNReal (t γ) (x γ) τ ω i)) P :=
        Separable.isGaussianProcess_doubleDriver (β γ) γ.toNNReal (t γ) (x γ) hX
      exact hg.restrict (Set.Iic Λ))
    (fun γ _ n s hs => Separable.hasIndepIncrements_doubleDriver _ _ _ _ hX n
      (fun a => (s a : ℝ≥0)) hs)
    (fun γ _ τ _ i a b => Separable.integral_doubleDriver _ _ _ _ hX τ i a b)
    (fun γ _ i j a b c e => Separable.measurable_doubleSig _ _ _ hk₀.1 i j a b c e)
    (fun γ _ i j ρ _ a b c e => hC₀ _ _ _ i j ρ a b c e)
    (fun γ hγ τ _ i j a b c e => Separable.integral_doubleDriver_mul _ _ _ _ hX
      (Real.toNNReal_pos.2 hγ.1)
      (by rw [hβ γ hγ.1, Real.coe_toNNReal _ hγ.1.le]) τ i j a b c e)
    hSiglim
    (fun γ i ω => sepChaos hX (β γ) (t γ i) (x γ i) ω)
    (fun γ _ i => Separable.tendstoInL2_eulerProduct_timeChange hX (β γ) (min_le_right _ _)
      (x γ i))
    hG₀ hΞ
  have hev (f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ) :
      (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (t γ i) (x γ i) ω) ∂P) =ᶠ[𝓝[>] 0]
        fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P :=
    htu.mono fun γ hγ => by simp only [hγ]
  refine ⟨fun f => (hmain.1 f).congr' (hev f), fun f hf hg => ?_⟩
  obtain ⟨-, hint, hlim⟩ := hmain.2 f hf hg
  obtain ⟨C, k, hk⟩ := hg
  refine ⟨fun γ _ => ?_, hint, hlim.congr' (hev f)⟩
  exact sepDouble_integrable_of_memLp
    (L := fun i ω => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω)
    (.of_eval fun i => TendstoInL2.aemeasurable
      (MatrixChaos.sepChaos_spec hX (β γ) (u γ i).toNNReal (x γ i)).1)
    (fun i => sepDouble_memLp hX (β γ) _ (x γ i) k) hf hk

end MatrixChaos.Provider
