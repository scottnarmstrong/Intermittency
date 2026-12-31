module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LagrangianIntermittency.Tree.Bind.Observable
public import LagrangianIntermittency.Tree.Gauss.Coef
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Split.Main.Pi0
import LagrangianIntermittency.Tree.Gauss.Main
import LagrangianIntermittency.Tree.Induction.Main
import LagrangianIntermittency.Tree.Reduction.Increments
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Theorem 3.21(a): convergence in law of `(𝔹_j, Δ_j)_j`

`sections/13-tree.tex:72-79`. Lemmas 16.1 and 16.2 give `e.tree.products` for bounded 1-Lipschitz
tests with values in `[-1,1]`; by homogeneity it holds for all bounded Lipschitz tests, and the
characteristic function of `(𝔹_j, Δ_j)_j` is a linear combination of `2^r` such expectations
(`lltree_tendsto_law`). The increments may be stopped at the exit from any `□_k`, `k ≥ m − 2`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The limit variables `(F_j, √2 |F_j ξ| z_j)_j`. -/
@[expose] def lltree_mark (ξ : Vec d) (F : Fin r → Mat d) (z : Fin r → ℝ) : Fin r → Mat d × ℝ :=
  fun j ↦ (F j, Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F j) ξ) * z j)

/-- `lltree_mark` is continuous. -/
theorem lltree_continuous_mark (ξ : Vec d) :
    Continuous fun p : (Fin r → Mat d) × (Fin r → ℝ) ↦ lltree_mark ξ p.1 p.2 := by
  have h : Continuous fun p : (Fin r → Mat d) × (Fin r → ℝ) ↦
      treeMark ξ (fun j ↦ (p.1 j, (0 : Mat d))) p.2 :=
    (continuous_treeMark ξ).comp (f := fun p : (Fin r → Mat d) × (Fin r → ℝ) ↦
      ((fun j ↦ (p.1 j, (0 : Mat d))), p.2)) (by fun_prop)
  refine continuous_pi fun j ↦ ?_
  exact (((continuous_apply j).comp continuous_fst).prodMk
    (continuous_snd.comp (continuous_snd.comp ((continuous_apply j).comp h))))

/-- `e.tree.products` for bounded continuous tests which are Lipschitz in the increment. -/
private theorem lltree_tendsto_products {ρ : ℕ → Measure (Fin r → Mat d × ℝ)}
    {ν : Measure (Fin r → Mat d × ℝ)}
    (h : ∀ Φ : Fin r → Mat d → ℝ → ℝ, (∀ j, Continuous (Function.uncurry (Φ j))) →
      (∀ j B a, |Φ j B a| ≤ 1) → (∀ j B a b, |Φ j B a - Φ j B b| ≤ |a - b|) →
      Tendsto (fun N ↦ ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ρ N) atTop
        (𝓝 (∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ν)))
    (Φ : Fin r → Mat d → ℝ → ℝ) (hΦm : ∀ j, Continuous (Function.uncurry (Φ j)))
    (K : Fin r → ℝ) (hK : ∀ j, 1 ≤ K j) (hΦ1 : ∀ j B a, |Φ j B a| ≤ 1)
    (hΦL : ∀ j B a b, |Φ j B a - Φ j B b| ≤ K j * |a - b|) :
    Tendsto (fun N ↦ ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ρ N) atTop
      (𝓝 (∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ν)) := by
  have hK0 : ∀ j, 0 < K j := fun j ↦ one_pos.trans_le (hK j)
  have h1 := (h (fun j B a ↦ Φ j B a / K j) (fun j ↦ (hΦm j).div_const _)
    (fun j B a ↦ by
      rw [abs_div, abs_of_pos (hK0 j)]
      exact (div_le_one (hK0 j)).2 ((hΦ1 j B a).trans (hK j)))
    fun j B a b ↦ by
      rw [← sub_div, abs_div, abs_of_pos (hK0 j), div_le_iff₀ (hK0 j), mul_comm]
      exact hΦL j B a b).const_mul (∏ j, K j)
  have e : ∀ μ : Measure (Fin r → Mat d × ℝ),
      (∏ j, K j) * ∫ y, ∏ j, Φ j (y j).1 (y j).2 / K j ∂μ =
        ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂μ := fun μ ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hK0 j).ne'
  simpa only [e] using h1

/-- If the products of bounded 1-Lipschitz tests converge, then so do the laws
(`13:77`: characteristic functions). -/
private theorem lltree_tendsto_of_products {ρ : ℕ → Measure (Fin r → Mat d × ℝ)}
    {ν : Measure (Fin r → Mat d × ℝ)} [∀ N, IsProbabilityMeasure (ρ N)] [IsProbabilityMeasure ν]
    (h : ∀ Φ : Fin r → Mat d → ℝ → ℝ, (∀ j, Continuous (Function.uncurry (Φ j))) →
      (∀ j B a, |Φ j B a| ≤ 1) → (∀ j B a b, |Φ j B a - Φ j B b| ≤ |a - b|) →
      Tendsto (fun N ↦ ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ρ N) atTop
        (𝓝 (∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ν))) :
    ∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ y, f y ∂ρ N) atTop (𝓝 (∫⁻ y, f y ∂ν)) := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  set L := toEuclidean (E := Fin r → Mat d × ℝ) with hL
  have hLm : Measurable L := L.continuous.measurable
  have hpm : ∀ μ : Measure (Fin r → Mat d × ℝ), IsProbabilityMeasure μ →
      IsProbabilityMeasure (μ.map L) := fun μ _ ↦
    (Measure.isProbabilityMeasure_map_iff hLm.aemeasurable).2 inferInstance
  -- characteristic functions
  have hchar : ∀ ℓ : (Fin r → Mat d × ℝ) →L[ℝ] ℝ,
      Tendsto (fun N ↦ ∫ y, Complex.exp (ℓ y * Complex.I) ∂ρ N) atTop
        (𝓝 (∫ y, Complex.exp (ℓ y * Complex.I) ∂ν)) := by
    intro ℓ
    set c : Fin r → ℝ := fun j ↦ ℓ (Pi.single j ((0, 1) : Mat d × ℝ)) with hc
    set A : Fin r → Mat d → ℝ := fun j B ↦ ℓ (Pi.single j ((B, 0) : Mat d × ℝ)) with hA
    have hAc : ∀ j, Continuous (A j) := fun j ↦
      ℓ.continuous.comp ((continuous_single j).comp (continuous_id.prodMk continuous_const))
    -- cosines and sines
    set Ψ : Finset (Fin r) → Fin r → Mat d → ℝ → ℝ := fun S j B a ↦
      if j ∈ S then Real.sin (A j B + a * c j) else Real.cos (A j B + a * c j) with hΨ
    have harg : ∀ y : Fin r → Mat d × ℝ, ℓ y = ∑ j, (A j (y j).1 + (y j).2 * c j) := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have e : (Pi.single j (y j) : Fin r → Mat d × ℝ) =
          Pi.single j (((y j).1, 0) : Mat d × ℝ) + (y j).2 • (Pi.single j ((0, 1) : Mat d × ℝ) : Fin r → Mat d × ℝ) := by
        rw [← Pi.single_smul, ← Pi.single_add]
        congr 1
        ext <;> simp
      rw [e, map_add, map_smul, smul_eq_mul]
    have hexp : ∀ y : Fin r → Mat d × ℝ, Complex.exp (ℓ y * Complex.I) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          Complex.I ^ S.card * ((∏ j, Ψ S j (y j).1 (y j).2 : ℝ) : ℂ) := by
      intro y
      rw [harg y, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      have e : ∀ j : Fin r, Complex.exp (((A j (y j).1 + (y j).2 * c j : ℝ) : ℂ) * Complex.I) =
          Complex.I * (Real.sin (A j (y j).1 + (y j).2 * c j) : ℂ) +
            (Real.cos (A j (y j).1 + (y j).2 * c j) : ℂ) := fun j ↦ by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_comm, mul_comm]
      simp only [e]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc, Complex.ofReal_prod]
      congr 1
      rw [← Finset.prod_sdiff (Finset.mem_powerset.1 hS), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [hΨ, (Finset.mem_sdiff.1 hj).2, ite_false]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [hΨ, hj, ite_true]
    have hΨc : ∀ S j, Continuous (Function.uncurry (Ψ S j)) := by
      intro S j
      have h0 : Continuous fun p : Mat d × ℝ ↦ A j p.1 + p.2 * c j :=
        ((hAc j).comp continuous_fst).add (continuous_snd.mul continuous_const)
      by_cases hj : j ∈ S
      · simp only [hΨ, hj, ite_true]
        exact Real.continuous_sin.comp h0
      · simp only [hΨ, hj, ite_false]
        exact Real.continuous_cos.comp h0
    have hΨ1 : ∀ S j B a, |Ψ S j B a| ≤ 1 := by
      intro S j B a
      simp only [hΨ]
      split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hΨL : ∀ S j B a b, |Ψ S j B a - Ψ S j B b| ≤ max 1 |c j| * |a - b| := by
      intro S j B a b
      have e : |(A j B + a * c j) - (A j B + b * c j)| ≤ max 1 |c j| * |a - b| := by
        rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      refine le_trans ?_ e
      simp only [hΨ]
      split_ifs
      · exact Real.abs_sin_sub_sin_le _ _
      · exact Real.abs_cos_sub_cos_le _ _
    have hint : ∀ (μ : Measure (Fin r → Mat d × ℝ)) [IsProbabilityMeasure μ],
        ∫ y, Complex.exp (ℓ y * Complex.I) ∂μ =
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            Complex.I ^ S.card * ((∫ y, ∏ j, Ψ S j (y j).1 (y j).2 ∂μ : ℝ) : ℂ) := by
      intro μ _
      have hi : ∀ S, Integrable (fun y : Fin r → Mat d × ℝ ↦ ∏ j, Ψ S j (y j).1 (y j).2) μ := by
        intro S
        have hm : Continuous fun y : Fin r → Mat d × ℝ ↦ ∏ j, Ψ S j (y j).1 (y j).2 :=
          continuous_finsetProd _ fun j _ ↦ (hΨc S j).comp (continuous_apply j)
        exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦
          lltree2_abs_prod_le_one _ fun j ↦ hΨ1 S j _ _)
      simp only [hexp]
      rw [integral_finsetSum _ fun S _ ↦ (hi S).ofReal.const_mul _]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [integral_const_mul, integral_complex_ofReal]
    simp only [hint]
    exact tendsto_finsetSum _ fun S _ ↦ ((Complex.continuous_ofReal.tendsto _).comp
      (lltree_tendsto_products h (Ψ S) (hΨc S) (fun j ↦ max 1 |c j|) (fun j ↦ le_max_left _ _)
        (hΨ1 S) (hΨL S))).const_mul _
  -- the laws of the Euclidean coordinates converge
  let P : ℕ → ProbabilityMeasure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin r → Mat d × ℝ)))) := fun N ↦
    ⟨(ρ N).map L, hpm (ρ N) inferInstance⟩
  let P₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin r → Mat d × ℝ)))) :=
    ⟨ν.map L, hpm ν inferInstance⟩
  have hlaw : Tendsto P atTop (𝓝 P₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    have e : ∀ μ : Measure (Fin r → Mat d × ℝ), charFun (μ.map L) t =
        ∫ y, Complex.exp (((innerSL ℝ t).comp (L : _ →L[ℝ] _)) y * Complex.I) ∂μ := by
      intro μ
      rw [charFun_apply, integral_map hLm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      rfl
    change Tendsto (fun N ↦ charFun ((ρ N).map L) t) atTop (𝓝 (charFun (ν.map L) t))
    simp only [e]
    exact hchar _
  have hback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlaw L.symm.continuous
  have hmap : ∀ μ : Measure (Fin r → Mat d × ℝ), (μ.map L).map L.symm = μ := fun μ ↦ by
    rw [Measure.map_map L.symm.continuous.measurable hLm]
    have : (L.symm ∘ L) = id := funext L.symm_apply_apply
    rw [this, Measure.map_id]
  intro f
  have := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hback f
  change Tendsto (fun N ↦ ∫⁻ y, f y ∂((ρ N).map L).map L.symm) atTop
    (𝓝 (∫⁻ y, f y ∂(ν.map L).map L.symm)) at this
  simpa only [hmap] using this

/-- **Theorem 3.21(a)**, `Δ_j` or `Δ°_j` (`k = m` or `k = m − 2`): `(𝔹_j, Δ_j)_j →
(F_j, √2 |F_j ξ| Z_j)_j` in law. -/
theorem lltree_tendsto_law (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (r : ℕ) (hr : 2 ≤ r) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (θ : Fin (r - 1) → ℝ)
    (hθlim : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (T : MatrixChaos.RootedMetricTree r) (hT : T.height = fun _ ↦ lam)
    (hTb : T.branchHeight = treeLam lam θ)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Mat d}
    (hΞ : MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀))
    (k : ℕ → ℤ) (hk : ∀ N, m N - 2 ≤ k N) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun ω w ↦
          f (lltree_obs (M N) (m N) (n N) ξ (k N) (treeTime (M N) (n N) (s N) (α N)) ω w)) atTop
        (𝓝 (∫⁻ ω₁, ∫⁻ z, f (lltree_mark ξ
            (fun j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)) z)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  have : NeZero d := ⟨by omega⟩
  intro f
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hnm : ∀ N, n N ≤ m N - 2 := fun N ↦ by
    have := hs N ⟨0, by omega⟩
    omega
  have hα0 : ∀ N l, 0 ≤ α N l := fun N l ↦ hα.1.le.trans (hαN N l).1
  choose ρ hρp hρL hρB using fun N ↦ lltree_exists_law (M N) hd (hγ N) (hnm N) ξ (k N)
    (treeTime (M N) (n N) (s N) (α N))
  set F : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j) with hF
  set Z := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hZ
  set W : Ω₁ × (Fin r → ℝ) → Fin r → Mat d × ℝ := fun q ↦ lltree_mark ξ (F q.1) q.2 with hW
  have hWm : AEMeasurable W (P₁.prod Z) :=
    ((lltree_continuous_mark ξ).comp_aestronglyMeasurable
      ((AEMeasurable.of_eval fun j ↦ gnsplit_aemeasurable_edgeProduct T
        (fun E hE ↦ (hΞ.law E hE).aemeasurable_fst) (T.mark j)).aestronglyMeasurable.comp_fst.prodMk
        measurable_snd.aestronglyMeasurable)).aemeasurable
  have : IsProbabilityMeasure ((P₁.prod Z).map W) :=
    (Measure.isProbabilityMeasure_map_iff hWm).2 inferInstance
  -- the products of tests
  have hprod : ∀ Φ : Fin r → Mat d → ℝ → ℝ, (∀ j, Continuous (Function.uncurry (Φ j))) →
      (∀ j B a, |Φ j B a| ≤ 1) → (∀ j B a b, |Φ j B a - Φ j B b| ≤ |a - b|) →
      Tendsto (fun N ↦ ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂ρ N) atTop
        (𝓝 (∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂(P₁.prod Z).map W)) := by
    intro Φ hΦc hΦ1 hΦL
    have hΦm : ∀ j, Measurable (Function.uncurry (Φ j)) := fun j ↦ (hΦc j).measurable
    have hPc : Continuous fun y : Fin r → Mat d × ℝ ↦ ∏ j, Φ j (y j).1 (y j).2 :=
      continuous_finsetProd _ fun j _ ↦ (hΦc j).comp (continuous_apply j)
    have hPb : ∀ y : Fin r → Mat d × ℝ, |∏ j, Φ j (y j).1 (y j).2| ≤ 1 := fun y ↦
      lltree2_abs_prod_le_one _ fun j ↦ hΦ1 _ _ _
    let g : (Fin r → Mat d × Mat d × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun c ↦ ∏ j, Φ j (c j).1 (c j).2.2)
      (continuous_finsetProd _ fun j _ ↦ (hΦc j).comp
        ((continuous_fst.comp (continuous_apply j)).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_apply j))))) 1
      fun c ↦ lltree2_abs_prod_le_one _ fun j ↦ hΦ1 _ _ _
    have hG := ((tendsto_tree_gauss d hd cstar hcstar R γ (fun N ↦ (hγ N).1) hγ0 M hM hRot m n
      hnm hϱ lam hlim ξ r (by omega) αm αp hα.1 s α hαN hsn hms θ hθlim).2 Ω₀ P₀ G₀ hG₀ T hT
      hTb Ω₁ P₁ Ξ hΞ g).2.2
    have e : ∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂(P₁.prod Z).map W =
        ∫ ω₁, ∫ z, g (treeMark ξ
          (fun j ↦ (F ω₁ j, Real.exp (-lam) • ((F ω₁ j).transpose * F ω₁ j))) z) ∂Z ∂P₁ := by
      have hi : Integrable (fun q ↦ ∏ j, Φ j (W q j).1 (W q j).2) (P₁.prod Z) :=
        Integrable.of_bound (hPc.comp_aestronglyMeasurable hWm.aestronglyMeasurable) 1
          (ae_of_all _ fun q ↦ hPb _)
      rw [integral_map hWm hPc.aestronglyMeasurable, integral_prod _ hi]
      rfl
    have h3 := lltree3_tendsto_reduction d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam
      hlam hlim ξ hξ r αm αp hα s hs α hαN hsn hms Φ hΦm hΦ1 hΦL (by omega) k hk
    have h4 : Tendsto (fun N ↦ ∫ p, treeG (M N) (m N) (n N) ξ Φ (s N) (α N) ⟨0, by omega⟩ p.1 p.2
        ∂treeStart (M N) (m N)) atTop
        (𝓝 (∫ y, ∏ j, Φ j (y j).1 (y j).2 ∂(P₁.prod Z).map W)) := by
      rw [e]
      refine hG.congr fun N ↦ ?_
      exact lltree2_integral_treeTest_eq (M N) (hnm N) ξ hΦm hΦ1 g (fun _ ↦ rfl) (s N) (hα0 N)
        (by omega)
    have h5 := h3.add h4
    rw [zero_add] at h5
    refine h5.congr fun N ↦ ?_
    rw [hρB N (fun y ↦ ∏ j, Φ j (y j).1 (y j).2) hPc.measurable 1 hPb]
    exact sub_add_cancel _ _
  have h := lltree_tendsto_of_products hprod f
  have hf : Measurable fun y : Fin r → Mat d × ℝ ↦ (f y : ℝ≥0∞) :=
    f.continuous.measurable.coe_nnreal_ennreal
  have e : ∫⁻ y, f y ∂(P₁.prod Z).map W = ∫⁻ ω₁, ∫⁻ z, f (lltree_mark ξ (F ω₁) z) ∂Z ∂P₁ := by
    rw [lintegral_map' hf.aemeasurable hWm,
      lintegral_prod _ (show AEMeasurable (fun q ↦ (f (W q) : ℝ≥0∞)) (P₁.prod Z) from
        hf.comp_aemeasurable hWm)]
  rw [e] at h
  refine h.congr fun N ↦ ?_
  exact (hρL N _ hf).symm

end

end LagrangianIntermittency.Tree
