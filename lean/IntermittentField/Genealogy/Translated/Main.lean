module

public import IntermittentField.Genealogy.Split.Stmt
public import IntermittentField.Genealogy.Translated.Moment
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.cellOf
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Genealogy.Translated.Tree
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Limits.Convergence.PolyGrowth
import IntermittentField.Genealogy.Translated.Energy
import IntermittentField.Genealogy.Translated.Close
import IntermittentField.Genealogy.Translated.Cond
import IntermittentField.Genealogy.Translated.Space
import MatrixChaos.Frozen.identDistrib_edgeProduct_brownianSL

/-! # Theorem 3.6(a) for `ν > 0`, from Lemma 9.2 (`06:100-106`)

`tendsto_cells_translated_of_split`: the statement of `tendsto_cells_translated` with the premise
`GnsplitL2 d cstar k` for every `k ≥ 1` (Lemma 9.2, (e.gen.split)). The tree data is (e.gen.pairs); the matrices `𝕐_Q`
are replaced by `e^{-λ} 𝔹_Qᵗ 𝔹_Q` using (e.gen.energy) (`gncells_energy_l1`: the Corollary 3.9(a), polarization,
density `≤ K`); Lemma 9.2 applied to `f(B) = g((B_i, e^{-λ_i} B_iᵗ B_i))` gives the conditional clause, which gives
the expectations; moments by Lemma 9.1(1) and `energyTensor_moment_le` (`gncells_moment`) and
`cvlaw_polyGrowth_of_weak`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `B ↦ (B_i, e^{-c_i} B_iᵗ B_i)_i`: the cell matrices and the energy tensors they predict. -/
@[expose] def gncellsPhi (k d : ℕ) (c : Fin k → ℝ) (B : Fin k → Mat d) : Fin k → Mat d × Mat d :=
  fun i ↦ (B i, Real.exp (-c i) • ((B i).transpose * B i))

theorem gncellsPhi_continuous (k d : ℕ) (c : Fin k → ℝ) : Continuous (gncellsPhi k d c) := by
  unfold gncellsPhi
  fun_prop

/-- Moments of lower order are bounded by those of higher order. -/
theorem gncells_moment_mono {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ θ, ENNReal.ofReal (x θ ^ q) ∂ρ ≤ ENNReal.ofReal C) :
    ∫⁻ θ, ENNReal.ofReal (x θ ^ p) ∂ρ ≤ ENNReal.ofReal (1 + C) := by
  calc ∫⁻ θ, ENNReal.ofReal (x θ ^ p) ∂ρ ≤ ∫⁻ θ, (1 + ENNReal.ofReal (x θ ^ q)) ∂ρ := by
        refine lintegral_mono fun θ ↦ ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hx θ) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : 0 ≤ x θ ^ q := Real.rpow_nonneg (hx θ) _
        by_cases h1 : x θ ≤ 1
        · linarith [Real.rpow_le_one (hx θ) h1 hp]
        · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.1 h1).le hpq]
    _ = 1 + ∫⁻ θ, ENNReal.ofReal (x θ ^ q) ∂ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (1 + C) := by
        rw [ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one]
        exact add_le_add le_rfl h

/-- **Theorem 3.6(a) at `ν > 0`, given Lemma 9.2** (`06:100-106`): `tendsto_cells_translated` with the induction
predicate `GnsplitL2` (Lemma 9.2 for every number of cells) as a premise. -/
theorem tendsto_cells_translated_of_split (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hsplit : ∀ k : ℕ, 1 ≤ k → GnsplitL2 d cstar k) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → Vec d × (ℤ → ShellField d) → Fin k → Mat d × Mat d := fun N p i ↦
      (cubeMatrix (M N).nu_pos (m N) 0
          (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2,
        energyTensor (M N) (m N)
          (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2)
    MatrixChaos.IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
          Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
      (∀ N, AEMeasurable (X N) ((μ N).prod (M N).P.toMeasure)) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (M N).P.toMeasure)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω)) ∂(M N).P.toMeasure -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)) := by
  have hne : NeZero d := ⟨by omega⟩
  intro X
  have htree := gncells_isTreeData hcstar.1 hγ hγ0 hn hlim
  refine ⟨htree, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T hTh hTb Ω₁ _ P₁ _ Ξ hΞ Y
  have hK : 0 ≤ K := by
    by_contra hneg
    have h1 := hdens 0 Set.univ
    rw [(hμ 0).measure_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (by positivity)),
      zero_mul] at h1
    exact absurd h1 (by simp)
  have hXm : ∀ N, AEMeasurable (X N) ((μ N).prod (M N).P.toMeasure) := fun N ↦ by
    refine aemeasurable_pi_iff.2 fun i ↦ AEMeasurable.prodMk ?_ ?_
    · exact aemeasurable_pi_iff.1 (gnsplitB_aemeasurable (M N) (hn N) (r N) (μ N) (hr N)) i
    · exact gncells_aemeasurable_cell (M N) (hn N i) (r N i) (hr N i)
        (fun y ω ↦ energyTensor (M N) (m N) (cube (latticePt (n N i) y) (n N i)) ω) fun y hy ↦
        aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦
          (gncells_measurable_energyTensor (M N) (m N) (n N i) (latticePt (n N i) y)
            (gncells_cube_sub (by linarith [hn N i]) hy) a b).aemeasurable
  have hZ : AEMeasurable (fun ω i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) P₁ :=
    (MatrixChaos.identDistrib_edgeProduct_brownianSL hd hG₀ (T := T) (T' := T) rfl rfl hΞ hΞ).aemeasurable_fst
  set φ := gncellsPhi k d (fun i ↦ lam i i) with hφ
  have hφc : Continuous φ := gncellsPhi_continuous _ _ _
  have hYm : AEMeasurable Y P₁ := hφc.measurable.comp_aemeasurable hZ
  have hBm : ∀ N, AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦
      φ (gnsplitB (M N) (m N) (n N) (r N) p.1 p.2)) ((μ N).prod (M N).P.toMeasure) := fun N ↦
    hφc.measurable.comp_aemeasurable (gnsplitB_aemeasurable (M N) (hn N) (r N) (μ N) (hr N))
  have hself : ∀ i, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N i)) atTop (𝓝 (lam i i)) :=
    fun i ↦ by simpa only [gnsplit_pairScale_self _ _ (hn _ i)] using hlim i i
  have hlam0 : ∀ i, 0 ≤ lam i i := fun i ↦ (htree i i i).2.1
  -- (e.gen.energy)
  have hE : ∀ i, Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal ‖(X N p i).2 - Real.exp (-lam i i) •
      ((X N p i).1.transpose * (X N p i).1)‖ ∂(μ N).prod (M N).P.toMeasure) atTop (𝓝 0) := fun i ↦
    gncells_energy_l1 d hd cstar hcstar R γ hγ hγ0 M hM hRot m (fun N ↦ n N i) (fun N ↦ hn N i)
      (fun N ↦ hϱ N i) (lam i i) (hlam0 i) (hself i) hK μ hμ hdens (fun N ↦ r N i) fun N ↦ hr N i
  have hclose : Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal ‖X N p - φ (gnsplitB (M N) (m N) (n N) (r N) p.1 p.2)‖
      ∂(μ N).prod (M N).P.toMeasure) atTop (𝓝 0) := by
    have hDm : ∀ i N, AEMeasurable (fun p ↦ ENNReal.ofReal ‖(X N p i).2 - Real.exp (-lam i i) •
        ((X N p i).1.transpose * (X N p i).1)‖) ((μ N).prod (M N).P.toMeasure) := fun i N ↦ by
      have hc : Continuous fun x : Fin k → Mat d × Mat d ↦ ‖(x i).2 -
          Real.exp (-lam i i) • ((x i).1.transpose * (x i).1)‖ := by fun_prop
      exact (ENNReal.continuous_ofReal.measurable.comp hc.measurable).comp_aemeasurable (hXm N)
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hE i
    rw [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) fun N ↦ ?_
    rw [← lintegral_finsetSum' _ fun i _ ↦ hDm i N]
    refine lintegral_mono fun p ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _)).2 fun i ↦ ?_)
    have e : (X N p - φ (gnsplitB (M N) (m N) (n N) (r N) p.1 p.2)) i =
        (0, (X N p i).2 - Real.exp (-lam i i) • ((X N p i).1.transpose * (X N p i).1)) := by
      simp [hφ, gncellsPhi, X, gnsplitB]
    rw [e, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact Finset.single_le_sum (f := fun j ↦ ‖(X N p j).2 - Real.exp (-lam j j) •
      ((X N p j).1.transpose * (X N p j).1)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hmoment : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      ∫⁻ x, ENNReal.ofReal (‖X N x‖ ^ p) ∂(μ N).prod (M N).P.toMeasure ≤ ENNReal.ofReal C := fun p hp ↦ by
    set T₀ : ℝ := ∑ i, (|lam i i| + 1) with hT₀
    have hT : ∀ᶠ N in atTop, ∀ i, height (M N).nu (γ N) cstar (m N) (n N i) ≤ T₀ := by
      refine Filter.eventually_all.2 fun i ↦ ?_
      filter_upwards [(hself i).eventually (gt_mem_nhds (lt_add_one (lam i i)))] with N hN
      calc _ ≤ lam i i + 1 := hN.le
        _ ≤ |lam i i| + 1 := by linarith [le_abs_self (lam i i)]
        _ ≤ T₀ := Finset.single_le_sum (f := fun j ↦ |lam j j| + 1) (fun j _ ↦ by positivity)
          (Finset.mem_univ i)
    obtain ⟨C, hC⟩ := gncells_moment d hd cstar hcstar k K R T₀ hK γ hγ hγ0 M hM hRot m n hn hϱ hT μ hμ
      hdens r hr (max p 2) (le_max_right _ _)
    refine ⟨1 + max C 0, by positivity, ?_⟩
    filter_upwards [hC] with N hN
    have := hμ N
    exact gncells_moment_mono (ρ := (μ N).prod (M N).P.toMeasure) (x := fun x ↦ ‖X N x‖)
      (fun _ ↦ norm_nonneg _) (p := p) (q := max p 2) (by linarith) (le_max_left _ _) (le_max_right C 0)
      (hN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hcond : ∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω))
      ∂(M N).P.toMeasure - ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0) := fun g ↦ by
    have hsp := hsplit k hk hd hcstar hk K R γ hγ hγ0 M hM hRot m n hn hϱ μ hμ hdens r hr0 hr lam hlim
      Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ (g.compContinuous ⟨φ, hφc⟩)
    obtain ⟨C, -, hC⟩ := hmoment 1 le_rfl
    exact gncells_cond_l2 μ (fun N ↦ (M N).P.toMeasure) (fun N ↦ X N)
      (fun N p ↦ φ (gnsplitB (M N) (m N) (n N) (r N) p.1 p.2)) hXm hBm
      ⟨C, by simpa only [Real.rpow_one] using hC⟩ hclose g _ hsp
  have hweak : ∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (X N p)
      ∂(μ N).prod (M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)) := fun g ↦
    gncells_tendsto_of_cond μ (fun N ↦ (M N).P.toMeasure) X hXm g _ (hcond g)
  refine ⟨hXm, hweak, ?_, hcond⟩
  intro g hg ⟨Cg, q, hgq⟩
  set ρ : ℕ → Measure (Fin k → Mat d × Mat d) := fun N ↦ ((μ N).prod (M N).P.toMeasure).map (X N) with hρ
  have hρp : ∀ N, IsProbabilityMeasure (ρ N) := fun N ↦ by
    have := hμ N
    exact (Measure.isProbabilityMeasure_map_iff (hXm N)).2 inferInstance
  have : IsProbabilityMeasure (P₁.map Y) := (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have hintX : ∀ (f : (Fin k → Mat d × Mat d) → ℝ), Continuous f → ∀ N,
      ∫ x, f x ∂ρ N = ∫ p, f (X N p) ∂(μ N).prod (M N).P.toMeasure := fun f hf N ↦
    integral_map (hXm N) hf.aestronglyMeasurable
  have hintY : ∀ (f : (Fin k → Mat d × Mat d) → ℝ), Continuous f →
      ∫ x, f x ∂(P₁.map Y) = ∫ ω, f (Y ω) ∂P₁ := fun f hf ↦ integral_map hYm hf.aestronglyMeasurable
  have hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)) ∂ρ N ≤
      ENNReal.ofReal C := by
    obtain ⟨C, -, hC⟩ := hmoment (max q 0 + 1) (by linarith [le_max_right q 0])
    refine ⟨C, hC.mono fun N hN ↦ ?_⟩
    have hc : Continuous fun x : Fin k → Mat d × Mat d ↦ ENNReal.ofReal (‖x‖ ^ (max q 0 + 1)) :=
      ENNReal.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith [le_max_right q 0]))
    rw [hρ]
    simp only
    rw [lintegral_map' hc.aemeasurable (hXm N)]
    exact hN
  have hweak' : ∀ gb : (Fin k → Mat d × Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, gb x ∂ρ N) atTop
      (𝓝 (∫ x, gb x ∂(P₁.map Y))) := fun gb ↦ by
    have h := hweak gb
    rw [← hintY gb gb.continuous] at h
    exact h.congr fun N ↦ (hintX gb gb.continuous N).symm
  have := hρp
  obtain ⟨h1, h2, h3⟩ := cvlaw_polyGrowth_of_weak ρ (P₁.map Y) hweak' g hg Cg q hgq hmom
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with N hN
    exact (integrable_map_measure hg.aestronglyMeasurable (hXm N)).1 hN
  · exact (integrable_map_measure hg.aestronglyMeasurable hYm).1 h2
  · simpa only [hintX g hg, hintY g hg] using h3

end

end IntermittentField