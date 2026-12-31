module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.cellAverage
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
import MatrixChaos.Composition.Double.Cells.Moment
import MatrixChaos.Composition.Double.Cross.Intensity
import MatrixChaos.Composition.Double.Limit.Final
import MatrixChaos.Frozen.tendsto_integral_compE_tree_cross

/-! Proof of `MatrixChaos.tendsto_integral_cellAverage_compE_tree_cross`.

Theorem 3.6(iv), averages (`sections/07-pf-composition.tex:73-77`): as in the proof of (iii) with a constant
intensity, now with the intensity `g_γ(v) = γ / (1 + ρ γ e^{2γv})`, `∫₀ᵘ g_γ = crossClock γ (ρ γ) u`.
The cell averages are `L²`-close with error `O(γ)` to the point values (`integral_frobNorm_cellAverage_compE_sub_le_gen`)
and have uniformly bounded moments (`integral_one_add_sum_frobNorm_cellAverage_compE_le_of_continuous`);
the point values satisfy the conclusions by `tendsto_integral_compE_tree_cross`, so they transfer
(`tendsto_integral_tree_of_sq_close`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

open Classical in
/-- Theorem 3.6(iv), averages: in the setting of `tendsto_integral_compE_tree_cross`, the
conclusions of (iii) hold. -/
theorem tendsto_integral_cellAverage_compE_tree_cross (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {m : ℕ}
    {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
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
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  classical
  have hS := MatrixChaos.tendsto_integral_compE_tree_cross.{_, _, _, 0} hd hQ hW hu hρ φ hφ h T hTh
    hTb hG₀ hΞ
  have hlam0 (i : Fin m) : 0 ≤ lam i := (h.1 i).1
  set Λ : ℝ := 1 + ∑ i, lam i with hΛ
  have hΛlt (i : Fin m) : lam i < Λ := by
    have := Finset.single_le_sum (fun j _ => hlam0 j) (Finset.mem_univ i)
    linarith
  have hρ0 (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ ρ γ := (hρ γ hγ).1
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hbig : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i, crossClock γ (ρ γ) (u γ i) < Λ :=
    eventually_all.2 fun i => (h.1 i).2.eventually_lt_const (hΛlt i)
  let A : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ :=
    fun γ ω i => cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)
  let B : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ :=
    fun γ ω i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)
  have hAm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P := fun γ hγ =>
    (measurable_pi_iff.2 fun i => measurable_cellAverage_compE (hφ γ hγ) _ _ _).aemeasurable
  have hBm : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (B γ) P := fun γ hγ =>
    (measurable_pi_iff.2 fun i => (hφ γ hγ).measurable_compE zero_le (x γ i)).aemeasurable
  have hAint : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ,
      Integrable (fun ω => (1 + ∑ i, frobNorm (A γ ω i)) ^ k) P := fun γ hγ k =>
    (integral_one_add_sum_frobNorm_cellAverage_compE_le_of_continuous hd hQ hW
      (g := fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v)))
      (continuous_crossIntensity (hρ0 γ hγ)) (fun r => (crossIntensity_bounds hγ.1 (hρ0 γ hγ) r).1)
      (hφ γ hγ) hG₀ (x γ) (u γ) (hu γ hγ) k
      (Λ := ∑ j, crossClock γ (ρ γ) (u γ j)) fun i =>
        (integral_crossIntensity (hu γ hγ i)).trans_le
          (Finset.single_le_sum (f := fun j => crossClock γ (ρ γ) (u γ j))
            (fun j _ => crossClock_nonneg hγ.1 (hρ0 γ hγ) (hu γ hγ j)) (Finset.mem_univ i))).1
  have hAmom : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∫ ω, (1 + ∑ i, frobNorm (A γ ω i)) ^ k ∂P ≤ M := fun k =>
    ⟨((m : ℝ) + 1) ^ (k + 1) * (1 + m * ((d : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) *
      Real.exp (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * Λ / 2))), by
    filter_upwards [hJ, hbig] with γ hγ hb
    exact (integral_one_add_sum_frobNorm_cellAverage_compE_le_of_continuous hd hQ hW
      (g := fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v)))
      (continuous_crossIntensity (hρ0 γ hγ)) (fun r => (crossIntensity_bounds hγ.1 (hρ0 γ hγ) r).1)
      (hφ γ hγ) hG₀ (x γ) (u γ) (hu γ hγ) k (Λ := Λ) fun i =>
        (integral_crossIntensity (hu γ hγ i)).trans_le (hb i).le).2⟩
  obtain ⟨C, hC⟩ := integral_frobNorm_cellAverage_compE_sub_le_gen (Q := Q) hd hQ Λ
  have hcoup : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i,
      Integrable (fun ω => frobNorm (A γ ω i - B γ ω i) ^ 2) P ∧
        ∫ ω, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P ≤ C * γ := by
    filter_upwards [hJ, hbig] with γ hγ hb i
    exact hC P W hW γ hγ.1 _ (continuous_crossIntensity (hρ0 γ hγ))
      (crossIntensity_bounds hγ.1 (hρ0 γ hγ)) (φ γ) (hφ γ hγ) (u γ i) (hu γ hγ i)
      ((integral_crossIntensity (hu γ hγ i)).trans_le (hb i).le) (x γ i)
  have hABint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2) P := by
    filter_upwards [hcoup] with γ hγ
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
    · filter_upwards [hcoup] with γ hγ
      rw [integral_finsetSum _ fun i _ => (hγ i).1]
      calc ∑ i, ∫ ω, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P ≤ ∑ _i : Fin m, C * γ :=
            Finset.sum_le_sum fun i _ => (hγ i).2
        _ = (m : ℝ) * (C * γ) := by simp
  exact tendsto_integral_tree_of_sq_close hd T hTh hG₀ hΞ hAm hBm hS.1
    (fun f hf hg => (hS.2.1 f hf hg).2.1) hAint hAmom hABint hAB

end MatrixChaos.Provider
