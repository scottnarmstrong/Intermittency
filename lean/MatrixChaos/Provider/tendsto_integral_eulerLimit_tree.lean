module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import MatrixChaos.Tree.Limit.Approximation
import MatrixChaos.Tree.Limit.Density
import MatrixChaos.Tree.Limit.Growth
import MatrixChaos.Tree.Limit.Reference
import MatrixChaos.Tree.Limit.Samples
import MatrixChaos.Tree.Limit.Tests
import MatrixChaos.Tree.Law.Clock
import MatrixChaos.Tree.Law.Covariance
import MatrixChaos.Tree.Comb.Paths
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Frozen.identDistrib_edgeProduct_leftBrownian_brownianSL
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic

/-! Proof of `MatrixChaos.tendsto_integral_eulerLimit_tree`: Lemma 6.1(ii): the Gaussian driver approximations
`H^γ_i(Λ)` converge in law to `𝐅^𝒯(v_i)`, with convergence of expectations of test functions. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

open MatrixChaos.Tree MatrixChaos.EulerL2

variable {d : ℕ}

private theorem pathDyadic_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : ℝ≥0} {K : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsEulerDriver P Λ K B Sig)
    (hL : TendstoInL2 P (fun n => eulerProd B (pathDyadic Λ n)) atTop L)
    (r : ℕ) (hr : 2 ≤ r) :
    Integrable (fun ω => frobNorm (L ω) ^ r) P ∧
      (∫ ω, frobNorm (L ω) ^ r ∂P) ≤
        (d : ℝ) ^ ((r : ℝ) / 2) *
          Real.exp ((r : ℝ) * ((r : ℝ) - 1) / 2 * ((d : ℝ) ^ 2 * max K 0) * Λ) := by
  let κ := (d : ℝ) ^ 2 * max K 0
  have hκ : 0 ≤ κ := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have he (n : ℕ) : eulerProd B (uniformPartition Λ (2 ^ n)) =
      eulerProd B (pathDyadic Λ n) := by
    funext ω
    by_cases h : Λ = 0
    · simp only [h, pathDyadic, ite_true, eulerProd_uniformPartition_zero, eulerProd_singleton]
    · simp only [pathDyadic, ite_eq_right h]
  have hLu : TendstoInL2 P (fun n => eulerProd B (uniformPartition Λ (2 ^ n))) atTop L := by
    simpa only [he] using hL
  have hsq (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ Λ) (Z : Matrix (Fin d) (Fin d) ℝ) :
      (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
        κ * ((b : ℝ) - a) * frobNorm Z ^ 2 :=
    (hB.integral_frobNorm_sq_increment_mul_le hab hb Z).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
          (sub_nonneg.mpr (NNReal.coe_le_coe.2 hab))) (sq_nonneg _))
  simpa only [κ, Real.rpow_natCast] using
    hB.integral_frobNorm_rpow_limit_le (q := (r : ℝ)) (by exact_mod_cast hr) hκ hsq hLu

/-- Lemma 6.1(ii): let `λ_i ∈ [0, Λ]`, `λ_ij` satisfy (e.tree.data), and `𝒯` be a tree with
these heights and branch heights. For `γ ∈ (0, 1]` let `(B^γ_1, …, B^γ_m)` be a continuous
centred Gaussian process on `[0, Λ]` with independent increments, `B^γ_i(0) = 0`, and
(e.tree.limit.cov) with measurable `Σ^γ_ij` bounded by `C₀` and
`Σ^γ_ij(τ) → 1{τ < λ_ij} Ĉ` for almost every `τ`. Let `H^γ_i(Λ)` be the solution of
`dH = dB^γ_i H` at `Λ` (the `L²(P)` limit of the dyadic Euler products). Then `(H^γ_i(Λ))_i → (𝐅^𝒯(v_i))_i` in law,
and `E[f((H^γ_i(Λ))_i)] → E[f((𝐅^𝒯(v_i))_i)]` for every continuous `f` of polynomial growth, as `γ → 0`. -/
theorem tendsto_integral_eulerLimit_tree (hd : 2 ≤ d) {m : ℕ} (Λ : ℝ≥0) (C₀ : ℝ)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) Λ)
    (htd : IsTreeData lam lam₂) (T : RootedMetricTree m) (hTh : T.height = lam)
    (hTb : T.branchHeight = lam₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ → ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Sig : ℝ → Fin m → Fin m → ℝ → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hBm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ, Measurable (B γ τ))
    (hBc : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ ω, ContinuousOn (fun τ => B γ τ ω) (Set.Iic Λ))
    (hB0 : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ᵐ ω ∂P, B γ 0 ω = 0)
    (hBg : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, IsGaussianProcess (fun τ : Set.Iic Λ => B γ τ) P)
    (hBi : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, HasIndepIncrements (fun τ : Set.Iic Λ => B γ τ) P)
    (hBe : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ≤ Λ, ∀ i k l, ∫ ω, B γ τ ω i k l ∂P = 0)
    (hSigm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j k l k' l', Measurable fun ρ => Sig γ i j ρ k l k' l')
    (hSigb : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l',
      |Sig γ i j ρ k l k' l'| ≤ C₀)
    (hBcov : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ≤ Λ, ∀ i j k l k' l',
      ∫ ω, B γ τ ω i k l * B γ τ ω j k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig γ i j ρ k l k' l')
    (hSiglim : ∀ i j, ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) Λ →
      Tendsto (fun γ => Sig γ i j τ) (𝓝[>] 0) (𝓝 (if τ < lam₂ i j then chat d else 0)))
    (H : ℝ → Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun τ ω => B γ τ ω i) 1 Λ (2 ^ n)) atTop (H γ i))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => H γ i ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (fun i => H γ i ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => H γ i ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) :=
  by
    classical
    let J := Set.Ioc (0 : ℝ) 1
    have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ J :=
      (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
    let π (n : ℕ) := pathDyadic Λ n
    have hπ := (pathDyadic_partitions Λ).1
    have hπm := (pathDyadic_partitions Λ).2
    let Ψ (γ : ℝ) (n : ℕ) (ω : Ω) (i : Fin m) :=
      eulerProd (fun t ω' => B γ t ω' i) (π n) ω
    let X (γ : ℝ) (ω : Ω) (i : Fin m) := H γ i ω
    have hdriver (γ : ℝ) (hγ : γ ∈ J) (i : Fin m) :
        IsEulerDriver P Λ C₀ (fun t ω => B γ t ω i) (fun ρ => Sig γ i i ρ) := by
      let F : (Fin m → Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
        ContinuousLinearMap.proj i
      have hg : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
          (fun t : Set.Iic Λ => B γ t) P := hBg γ hγ
      refine ⟨fun t => (measurable_pi_apply i).comp (hBm γ hγ t),
        fun ω => (continuous_apply i).comp_continuousOn (hBc γ hγ ω),
        (hB0 γ hγ).mono (fun ω h => congrFun h i), hg.comp_left (fun _ => F), ?_,
        fun t ht => hBe γ hγ t ht i, hSigm γ hγ i i,
        fun r hr => hSigb γ hγ i i r hr, fun t ht => hBcov γ hγ t ht i i⟩
      have hi : HasIndepIncrements
          (fun (t : Set.Iic Λ) (ω : Ω) => (B γ t ω : Fin m → Fin d → Fin d → ℝ)) P := hBi γ hγ
      exact hi.map' (f := F.toLinearMap)
        (show Measurable (fun x : Fin m → Fin d → Fin d → ℝ => x i) from measurable_pi_apply i)
    have hXlim (γ : ℝ) (hγ : γ ∈ J) (i : Fin m) :
        TendstoInL2 P (fun n ω => Ψ γ n ω i) atTop (H γ i) := by
      have he (n : ℕ) : (fun ω => Ψ γ n ω i) =
          eulerProduct (fun t ω => B γ t ω i) 1 Λ (2 ^ n) := by
        funext ω
        by_cases h : Λ = 0
        · simp only [Ψ, π, pathDyadic, h, ite_true, eulerProd_singleton,
            eulerProduct_eq_eulerProd, one_smul, eulerProd_uniformPartition_zero]
        · simp only [Ψ, π, pathDyadic, ite_eq_right h, eulerProduct_eq_eulerProd, one_smul]
      rw [funext he]
      exact hH γ hγ i
    have hXm (γ : ℝ) (hγ : γ ∈ J) : AEMeasurable (X γ : Ω → Fin m → Fin d → Fin d → ℝ) P :=
      .of_eval fun i => (hXlim γ hγ i).aemeasurable
    let : Finite T.V := T.finite
    let : Fintype (Sym2 T.V) := Fintype.ofFinite _
    let Q := Measure.pi fun _ : Sym2 T.V => P₀
    let len (e : Sym2 T.V) := (T.len e).toNNReal
    let es (i : Fin m) := (T.path (T.mark i)).edges
    let D (t : ℝ≥0) (ω : Sym2 T.V → Ω₀) (i : Fin m) := pathDriver G₀ len 1 0 (es i) t ω
    let V (n : ℕ) (ω : Sym2 T.V → Ω₀) (i : Fin m) :=
      eulerProd (fun t ω' => D t ω' i) (π n) ω
    let Y (ω : Sym2 T.V → Ω₀) (i : Fin m) :=
      T.edgeProduct (fun e => leftBrownian hG₀ 1 (len e) (ω e)) (T.mark i)
    let Z (ω : Ω₁) (i : Fin m) := T.edgeProduct (fun E => Ξ E ω) (T.mark i)
    let K : ℝ := ⨆ i, ⨆ j, ⨆ k, ⨆ l, |chat d i j k l|
    have hlen (i : Fin m) : pathLength len (es i) ≤ Λ := by
      exact NNReal.coe_le_coe.1 (by rw [pathLength_height T i, hTh]; exact (hlam i).2)
    have hnodup (i : Fin m) : (es i).Nodup := (T.path_isPath (T.mark i)).edges_nodup
    have hYlim (i : Fin m) : TendstoInL2 Q (fun n ω => V n ω i) atTop (fun ω => Y ω i) := by
      exact tendstoInL2_pathProduct_at hG₀ (hnodup i) (hlen i) hπ hπm
    have hYm : AEMeasurable (Y : (Sym2 T.V → Ω₀) → Fin m → Fin d → Fin d → ℝ) Q :=
      .of_eval fun i => (hYlim i).aemeasurable
    have hDdriver (i : Fin m) :
        IsEulerDriver Q Λ K (fun t ω => D t ω i)
          (fun ρ a b c e => if ρ < (pathLength len (es i) : ℝ) then chat d a b c e else 0) :=
      pathDriver_isEulerDriver_stopped hG₀ (hnodup i) Λ
    have hYZ : IdentDistrib (γ := Fin m → Fin d → Fin d → ℝ) Y Z Q P₁ := by
      have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
        inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
      have hp := iIndepFun_pi (μ := fun _ : Sym2 T.V => P₀)
        (X := fun e => leftBrownian hG₀ 1 (len e)) fun e => (leftBrownian hG₀ 1 (len e)).aemeasurable
      have he : IsEdgeFamily T Q (fun e ω => leftBrownian hG₀ 1 (len e) (ω e))
          P₀ (leftBrownian hG₀ 1) := by
        refine ⟨hp.precomp Subtype.val_injective, fun e _ => ?_⟩
        have hm := measurePreserving_eval (fun _ : Sym2 T.V => P₀) e
        have h₀ : IdentDistrib (fun ω : Sym2 T.V → Ω₀ => ω e) id Q P₀ :=
          ⟨hm.measurable.aemeasurable, measurable_id.aemeasurable, by rw [Measure.map_id]; exact hm.map_eq⟩
        exact h₀.comp (leftBrownian hG₀ 1 (len e)).measurable
      have hi := MatrixChaos.identDistrib_edgeProduct_leftBrownian_brownianSL hd hG₀ T he hΞ
      exact hi.comp (u := fun M : T.V → Matrix (Fin d) (Fin d) ℝ => fun i => M (T.mark i))
        (.of_eval fun i => measurable_pi_apply (T.mark i))
    have hcov (s t : Set.Iic Λ) (i j : Fin m) (a b c e : Fin d) :
        Tendsto (fun γ => ∫ ω, B γ s ω i a b * B γ t ω j c e ∂P) (𝓝[>] 0)
          (𝓝 (∫ ω, D s ω i a b * D t ω j c e ∂Q)) := by
      have hlim := (hSiglim i j).mono fun ρ hr hρ =>
        ((((hr hρ).apply_nhds a).apply_nhds b).apply_nhds c).apply_nhds e
      have hlim' : ∀ᵐ ρ ∂volume, ρ ∈ Set.Icc (0 : ℝ) Λ →
          Tendsto (fun γ => Sig γ i j ρ a b c e) (𝓝[>] 0)
            (𝓝 (if ρ < lam₂ i j then chat d a b c e else 0)) := by
        filter_upwards [hlim] with ρ hρ hρ'
        specialize hρ hρ'
        split_ifs at hρ ⊢ <;> exact hρ
      have hh := tendsto_integral_covDensity
        (min s t).1.coe_nonneg (NNReal.coe_le_coe.2 (min s t).2) (htd i j j).2.1
        (chat d a b c e) (fun γ ρ => Sig γ i j ρ a b c e)
        (fun γ hγ => hSigm γ hγ i j a b c e)
        (fun γ hγ ρ hρ => hSigb γ hγ i j ρ hρ a b c e) hlim'
      have hl := integral_pathDriver_mul_pathDriver (P := P₀) T hG₀ i j s t a b c e
      change (∫ ω, D s ω i a b * D t ω j c e ∂Q) = _ at hl
      rw [hTb] at hl
      rw [hl, ← NNReal.coe_min]
      refine hh.congr' (hJ.mono fun γ hγ => ?_)
      have hc₁ := (hBcov γ hγ ((min s t).1) (min s t).2 i j a b c e).symm
      have hc₂ := (integral_gaussian_eval_mul_eq_min
        (hBg γ hγ) (hBi γ hγ) (hB0 γ hγ)
        (fun u => hBe γ hγ u u.2) s t i j a b c e).symm
      exact hc₁.trans hc₂
    obtain ⟨C, hC, hCerr⟩ := IsEulerDriver.exists_integral_frobNorm_sq_eulerProd_sub_limit_le d C₀ Λ
    obtain ⟨C', hC', hCerr'⟩ := IsEulerDriver.exists_integral_frobNorm_sq_eulerProd_sub_limit_le d K Λ
    have hXerr (γ : ℝ) (hγ : γ ∈ J) (n : ℕ) (i : Fin m) :=
      hCerr (hdriver γ hγ i) hπ hπm (hXlim γ hγ i) (π n) (hπ n)
    have hYerr (n : ℕ) (i : Fin m) :=
      hCerr' (hDdriver i) hπ hπm (hYlim i) (π n) (hπ n)
    have hweak (f : (Fin m → Fin d → Fin d → ℝ) →ᵇ ℝ) :
        Tendsto (fun γ => ∫ ω, f (X γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
      refine tendsto_iff_seq_tendsto.2 fun γ hγ => ?_
      let g (n : ℕ) := if γ n ∈ J then γ n else 1
      have hgJ (n : ℕ) : g n ∈ J := by
        dsimp [g, J]
        split_ifs with h
        · exact h
        · exact ⟨zero_lt_one, le_rfl⟩
      have hgEq : γ =ᶠ[atTop] g := (hγ.eventually hJ).mono fun n hn => (ite_eq_left hn).symm
      have hgt := hγ.congr' hgEq
      have hUV (k : ℕ) : TendstoInDistribution (E := Fin m → Fin d → Fin d → ℝ)
          (fun n => Ψ (g n) k) atTop (V k) (fun _ => P) Q :=
        tendstoInDistribution_eulerProd (B := fun n => B (g n)) (D := D)
          (fun n => hBg (g n) (hgJ n)) (isGaussianProcess_markedPathDrivers T hG₀ Λ)
          (fun n t => hBe (g n) (hgJ n) t t.2)
          (fun t i => pathDriver_centred hG₀ 0 t (es i))
          (fun s t i j a b c e => (hcov s t i j a b c e).comp hgt)
          (fun _ _ => rfl) (fun _ => rfl) (hπ k)
      have hw := tendstoInDistribution_of_lipschitz_approx
        (fun n => hXm (g n) (hgJ n)) hYm hUV ?_
      · have htst := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
          hw.forall_aemeasurable hw.aemeasurable_limit).mp hw f
        exact htst.congr' (hgEq.symm.mono fun n hn =>
          congrArg (fun x => ∫ ω, f (X x ω) ∂P) hn)
      · intro F L hLip
        refine ⟨fun k => (L : ℝ) * Real.sqrt (m * ((C + C') * mesh (π k))), ?_, ?_⟩
        · simpa only [mul_zero, Real.sqrt_zero] using
            (((hπm.const_mul (C + C')).const_mul (m : ℝ)).sqrt.const_mul (L : ℝ))
        · intro k
          have hC₁ : C * mesh (π k) ≤ (C + C') * mesh (π k) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC') (mesh _).coe_nonneg
          have hC₂ : C' * mesh (π k) ≤ (C + C') * mesh (π k) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (mesh _).coe_nonneg
          refine ⟨fun n => ?_, abs_integral_lipschitz_sub_le (hUV k).aemeasurable_limit hYm
            (fun i => ⟨(hYerr k i).1, (hYerr k i).2.trans hC₂⟩) F hLip⟩
          rw [abs_sub_comm]
          exact abs_integral_lipschitz_sub_le ((hUV k).forall_aemeasurable n) (hXm _ (hgJ n))
            (fun i => ⟨(hXerr _ (hgJ n) k i).1, (hXerr _ (hgJ n) k i).2.trans hC₁⟩) F hLip
    refine ⟨fun f => ?_, ?_⟩
    · let F : (Fin m → Fin d → Fin d → ℝ) →ᵇ ℝ := f
      have h := hweak F
      have he := (hYZ.comp F.continuous.measurable).integral_eq
      change (∫ ω, F (Y ω) ∂Q) = ∫ ω, F (Z ω) ∂P₁ at he
      rwa [he] at h
    · intro f hf hg
      obtain ⟨A, k, hk⟩ := hg
      let r : ℕ := 2 * k + 2
      have hr : 2 ≤ r := by dsimp [r]; omega
      let M (c : ℝ) := (d : ℝ) ^ ((r : ℝ) / 2) *
        Real.exp ((r : ℝ) * ((r : ℝ) - 1) / 2 * ((d : ℝ) ^ 2 * max c 0) * Λ)
      let M₀ := max (M C₀) (M K)
      have hx (γ : ℝ) (hγ : γ ∈ J) := integrable_sq_of_frob_moments (hXm γ hγ) hf hk
        (M := M₀) (fun i => by
          have h := pathDyadic_moment (hdriver γ hγ i) (hXlim γ hγ i) r hr
          exact ⟨h.1, h.2.trans (le_max_left _ _)⟩)
      have hy := integrable_sq_of_frob_moments hYm hf hk (M := M₀) (fun i => by
        have h := pathDyadic_moment (hDdriver i) (hYlim i) r hr
        exact ⟨h.1, h.2.trans (le_max_right _ _)⟩)
      have hf' : Continuous (fun x : Fin m → Fin d → Fin d → ℝ => f x) := hf
      have hz := hYZ.comp hf'.measurable
      refine ⟨fun γ hγ => (hx γ hγ).1, hz.integrable_iff.mp hy.1, ?_⟩
      have h := @tendsto_integral_of_boundedTests_sq Ω (Sym2 T.V → Ω₀) _ _ P Q _ _
        (Fin m → Fin d → Fin d → ℝ) ℝ inferInstance inferInstance inferInstance
        (𝓝[>] 0) X Y (hJ.mono fun γ hγ => hXm γ hγ) hYm hweak _ hf'
        _ (hJ.mono fun γ hγ => hx γ hγ) hy
      have he := hz.integral_eq
      change (∫ ω, f (Y ω) ∂Q) = ∫ ω, f (Z ω) ∂P₁ at he
      change Tendsto (fun γ => ∫ ω, f (X γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Y ω) ∂Q)) at h
      rwa [he] at h

end MatrixChaos.Provider
