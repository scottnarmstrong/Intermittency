module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Tree.Bind.Law
import IntermittentField.Genealogy.Split.Main.Pi0
import LagrangianIntermittency.Brownian.Gauss.Moment
import LagrangianIntermittency.Laws.MartLimit.Limit
import LagrangianIntermittency.PathLaw.Moments.Main
import LagrangianIntermittency.Tree.Bind.Edges
import LagrangianIntermittency.Tree.Bind.Moment
import LagrangianIntermittency.Tree.Reduction.Increments
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi

/-! # Theorem 3.21(b): `e.L.mixed`

`sections/13-tree.tex:83`. The moments of `Δ°_j` are bounded, so `∏_j |Δ°_j|^{p_j}` is uniformly
integrable and its expectation converges to that of the limit (`lltree_tendsto_mixed`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Tree

noncomputable section

/-- `∏_j a_j^{2 p_j} ≤ ∑_j (1 + a_j^q)` for `q ≥ 2 ∑ p_j` (weighted arithmetic and geometric
means, in place of Hölder's inequality). -/
private theorem lltree_prod_sq_le {r : ℕ} (hr : 0 < r) {a p : Fin r → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hp : ∀ j, 0 ≤ p j) {q : ℝ} (hq : 2 * ∑ j, p j ≤ q) :
    (∏ j, a j ^ p j) ^ 2 ≤ ∑ j, (1 + a j ^ q) := by
  have hF : ∀ j, 1 ≤ 1 + a j ^ q := fun j ↦ le_add_of_nonneg_right (Real.rpow_nonneg (ha j) _)
  set P := ∑ j, p j with hP
  rcases (Finset.sum_nonneg fun j _ ↦ hp j : 0 ≤ P).eq_or_lt with h0 | h0
  · have h : ∀ j, p j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp j).1 h0.symm j (Finset.mem_univ j)
    simp only [h, Real.rpow_zero, Finset.prod_const_one, one_pow]
    exact (hF ⟨0, hr⟩).trans (Finset.single_le_sum (f := fun j ↦ 1 + a j ^ q)
      (fun j _ ↦ zero_le_one.trans (hF j)) (Finset.mem_univ _))
  have hw : ∑ j, p j / P = 1 := by rw [← Finset.sum_div, ← hP, div_self h0.ne']
  have e : (∏ j, a j ^ p j) ^ 2 = ∏ j, (a j ^ (2 * P)) ^ (p j / P) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j), ← Real.rpow_mul (ha j)]
    congr 1
    have hP0 : P ≠ 0 := h0.ne'
    rw [Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ hP0, mul_comm]
  rw [e]
  refine (Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j ↦ p j / P)
    (fun j ↦ a j ^ (2 * P)) (fun j _ ↦ div_nonneg (hp j) h0.le) hw
    fun j _ ↦ Real.rpow_nonneg (ha j) _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h1 : p j / P ≤ 1 := (div_le_one h0).2
    (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ j))
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (ha j) _) h1).trans ?_
  rcases le_total (a j) 1 with h | h
  · exact (Real.rpow_le_one (ha j) h (by positivity)).trans (hF j)
  · exact (Real.rpow_le_rpow_of_exponent_le h hq).trans (le_add_of_nonneg_left zero_le_one)

/-- **`e.L.mixed`** (Theorem 3.21(b)), for all real `p_j ≥ 0`. -/
theorem lltree_tendsto_mixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
    (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun ω w ↦ ENNReal.ofReal
        (∏ j, |treeInc (M N) (m N) (n N) ξ (m N - 2) ω (treeTime (M N) (n N) (s N) (α N) j) w|
          ^ p j)) atTop
      (𝓝 (ENNReal.ofReal ((∏ j, gaussAbsMoment (p j) * Real.exp (growthExponent d (p j) * lam)) *
        Real.exp (1 / ((d : ℝ) + 2) *
          ∑ i, ∑ j, if i < j then p i * p j * treeLam lam θ i j else 0)))) := by
  have : NeZero d := ⟨by omega⟩
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hnm : ∀ N, n N ≤ m N - 2 := fun N ↦ by
    have := hs N ⟨0, by omega⟩
    omega
  have hα0 : ∀ N l, 0 ≤ α N l := fun N l ↦ hα.1.le.trans (hαN N l).1
  choose ρ hρp hρL _ using fun N ↦ lltree_exists_law (M N) hd (hγ N) (hnm N) ξ (m N - 2)
    (treeTime (M N) (n N) (s N) (α N))
  set F : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j) with hF
  set Z := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 with hZ
  set W : Ω₁ × (Fin r → ℝ) → Fin r → Mat d × ℝ := fun q ↦ lltree_mark ξ (F q.1) q.2 with hW
  have hWm : AEMeasurable W (P₁.prod Z) :=
    ((lltree_continuous_mark ξ).comp_aestronglyMeasurable
      ((AEMeasurable.of_eval fun j ↦ gnsplit_aemeasurable_edgeProduct T
        (fun E hE ↦ (hΞ.law E hE).aemeasurable_fst) (T.mark j)).aestronglyMeasurable.comp_fst.prodMk
        measurable_snd.aestronglyMeasurable)).aemeasurable
  set ν := (P₁.prod Z).map W with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hWm).2 inferInstance
  -- weak convergence of the laws
  have hweak : ∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ y, f y ∂ρ N) atTop (𝓝 (∫⁻ y, f y ∂ν)) := by
    intro f
    have hf : Measurable fun y : Fin r → Mat d × ℝ ↦ (f y : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal
    have h := lltree_tendsto_law d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim
      ξ hξ r hr αm αp hα s hs α hαN hsn hms θ hθlim hG₀ T hT hTb hΞ (fun N ↦ m N - 2)
      (fun _ ↦ le_rfl) f
    have e : ∫⁻ y, f y ∂ν = ∫⁻ ω₁, ∫⁻ z, f (lltree_mark ξ (F ω₁) z) ∂Z ∂P₁ := by
      rw [hν, lintegral_map' hf.aemeasurable hWm,
        lintegral_prod _ (show AEMeasurable (fun q ↦ (f (W q) : ℝ≥0∞)) (P₁.prod Z) from
          hf.comp_aemeasurable hWm)]
    rw [e]
    exact h.congr fun N ↦ hρL N _ hf
  -- the moment bound
  set q : ℝ := max 2 (2 * ∑ j, p j) with hq
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq0 : 0 ≤ q := le_trans zero_le_two hq2
  set Fq : (Fin r → Mat d × ℝ) → ℝ := fun y ↦ ∑ j, (1 + |(y j).2| ^ q) with hFq
  have hcoord : ∀ j : Fin r, Continuous fun y : Fin r → Mat d × ℝ ↦ |(y j).2| := fun j ↦
    ((continuous_apply j).snd).abs
  have hFc : Continuous Fq := continuous_finsetSum _ fun j _ ↦
    continuous_const.add ((hcoord j).rpow_const fun _ ↦ Or.inr hq0)
  have hF0 : ∀ y, 0 ≤ Fq y := fun y ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨C₀, hC₀⟩ := PathLaw.lllaw1_normalized_le d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn
    hϱ lam hlam hlim q hq2
  set C : ℝ≥0 := ∑ _j : Fin r, (1 + C₀.toNNReal) with hC
  have hbound : ∀ᶠ N in atTop, ∫⁻ y, ENNReal.ofReal (Fq y) ∂ρ N ≤ C := by
    filter_upwards [hC₀] with N hN
    have hterm : ∀ j : Fin r, ∫⁻ y, ENNReal.ofReal (1 + |(y j).2| ^ q) ∂ρ N ≤
        ((1 + C₀.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      intro j
      have hm : Measurable fun y : Fin r → Mat d × ℝ ↦ ENNReal.ofReal (|(y j).2| ^ q) :=
        ((hcoord j).rpow_const fun _ ↦ Or.inr hq0).measurable.ennreal_ofReal
      have e : ∀ y : Fin r → Mat d × ℝ, ENNReal.ofReal (1 + |(y j).2| ^ q) =
          1 + ENNReal.ofReal (|(y j).2| ^ q) := fun y ↦ by
        rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_one]
      have := hρp N
      simp only [e]
      rw [lintegral_add_right _ hm, lintegral_const, measure_univ, mul_one, ENNReal.coe_add,
        ENNReal.coe_one, ← hρL N _ hm]
      exact add_le_add le_rfl ((lltree_lagExpect_treeInc_le (M N) (hM N) hcstar.1 hd (hγ N) (m N)
        (n N) ξ (lltree2_treeTime_mem (M N) (n N) (s N) (hα0 N) j).1
        (zero_lt_two.trans_le hq2)).trans (hN ξ hξ).1)
    have hm : ∀ j : Fin r, Measurable fun y : Fin r → Mat d × ℝ ↦
        ENNReal.ofReal (1 + |(y j).2| ^ q) := fun j ↦
      (continuous_const.add ((hcoord j).rpow_const fun _ ↦ Or.inr hq0)).measurable.ennreal_ofReal
    have e : ∀ y, ENNReal.ofReal (Fq y) = ∑ j, ENNReal.ofReal (1 + |(y j).2| ^ q) := fun y ↦
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
    simp only [e]
    rw [lintegral_finsetSum _ fun j _ ↦ hm j, hC, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  -- uniform integrability
  set H : (Fin r → Mat d × ℝ) → ℝ := fun y ↦ ∏ j, |(y j).2| ^ p j with hH
  have hHc : Continuous H := continuous_finsetProd _ fun j _ ↦
    (hcoord j).rpow_const fun _ ↦ Or.inr (hp j)
  have hH0 : ∀ y, 0 ≤ H y := fun y ↦ Finset.prod_nonneg fun j _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hHF : ∀ y, H y ^ 2 ≤ 1 * Fq y := fun y ↦ by
    rw [one_mul]
    exact lltree_prod_sq_le (by omega) (fun j ↦ abs_nonneg _) hp (le_max_right _ _)
  obtain ⟨hHν, hconv⟩ := Laws.tendsto_integral_of_sq_le (l := atTop) (μ := ρ) (ν := ν) hweak hFc
    hF0 hbound hHc zero_le_one hHF
  -- the expectations are the integrals of `H`
  have hE : ∀ᶠ N in atTop, lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦ ENNReal.ofReal
        (∏ j, |treeInc (M N) (m N) (n N) ξ (m N - 2) ω (treeTime (M N) (n N) (s N) (α N) j) w|
          ^ p j)) = ENNReal.ofReal (∫ y, H y ∂ρ N) := by
    filter_upwards [hbound] with N hN
    have := hρp N
    have hFi : Integrable Fq (ρ N) :=
      (lintegral_ofReal_ne_top_iff_integrable hFc.aestronglyMeasurable
        (ae_of_all _ hF0)).1 (hN.trans_lt ENNReal.coe_lt_top).ne
    have hHi : Integrable H (ρ N) := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hFi) hHc.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have h := hHF y
      rw [Real.norm_of_nonneg (hH0 y), Pi.add_apply]
      nlinarith [sq_nonneg (H y - 1), hF0 y]
    rw [ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)]
    exact hρL N _ hHc.measurable.ennreal_ofReal
  -- the limit
  have hlimit : ∫ y, H y ∂ν = (∏ j, gaussAbsMoment (p j) *
      Real.exp (growthExponent d (p j) * lam)) * Real.exp (1 / ((d : ℝ) + 2) *
        ∑ i, ∑ j, if i < j then p i * p j * treeLam lam θ i j else 0) := by
    have hi : Integrable (fun q ↦ H (W q)) (P₁.prod Z) := by
      rw [hν] at hHν
      exact hHν.comp_aemeasurable hWm
    have hz : ∀ ω₁, ∫ z, H (W (ω₁, z)) ∂Z =
        (∏ j, Book.Ch02.vecNorm (matVecMul (F ω₁ j) ξ) ^ p j) * ∏ j, gaussAbsMoment (p j) := by
      intro ω₁
      have e : ∀ z : Fin r → ℝ, H (W (ω₁, z)) =
          (∏ j, Book.Ch02.vecNorm (matVecMul (F ω₁ j) ξ) ^ p j) *
            ∏ j, |Real.sqrt 2 * z j| ^ p j := by
        intro z
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hv := Book.Ch02.vecNorm_nonneg (matVecMul (F ω₁ j) ξ)
        change |Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (F ω₁ j) ξ) * z j| ^ p j = _
        rw [mul_right_comm, abs_mul, abs_of_nonneg hv, mul_comm,
          Real.mul_rpow hv (abs_nonneg _)]
      simp only [e]
      rw [integral_const_mul, hZ, integral_fintype_prod_eq_prod (𝕜 := ℝ)
        (fun (j : Fin r) (t : ℝ) ↦ |Real.sqrt 2 * t| ^ p j)]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦
        (Brownian.llgauss_abs_moment (p j) (by linarith [hp j])).2
    rw [hν, integral_map hWm hHc.aestronglyMeasurable, integral_prod _ hi]
    simp only [hz]
    rw [integral_mul_const, (lltree_integral_prod_vecNorm_rpow hd hG₀ T hT hTb hΞ hξ p).2,
      Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
    ring
  rw [← hlimit]
  exact (ENNReal.tendsto_ofReal hconv).congr' (hE.mono fun N h ↦ h.symm)

end

end LagrangianIntermittency.Tree
