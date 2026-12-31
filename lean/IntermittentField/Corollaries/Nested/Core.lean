module

public import IntermittentField.Corollaries.Nested.Path
public import IntermittentField.Corollaries.Nested.Cells
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Split.Step4.Main.Helpers
import IntermittentField.Corollaries.Wedge.CellAvg
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Genealogy.Config.Glue
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import IntermittentField.Genealogy.Descent.Strip
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The nested cells from the translated cells (Corollary 3.7(a), (b); `06:123`, `06:125`)

`nested_core`: with the translated cells of `tendsto_cells_translated` (`k = r`, the point `U` uniform in `□_{m-2}`,
`r_i = 0`), the cell of scale `n_j` containing `U` is `cube (latticePt n_r (soCentre n_r (n_j + 2) y)) n_j` for
`y = cellOf n_r U`, and the pair scale `l_ij` is `n_{min i j}`: the tree is the path tree of `lam`
(`pathTree`), the edge family is the independent family `Xl`, and the edge product at the mark `j` is `X_j ⋯ X_1`.
The slices over the cells in `cellIndex d n_r (m - 2)` follow from the product by the lemmas of `Cells`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Corollaries.Nested

variable {d : ℕ}

/-- **The nested cells from the translated cells** (the statements of Corollary 3.7(a), (b) without the last clause,
for the cells of `cellIndex`). -/
theorem nested_core [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N ⟨r - 1, by omega⟩ + 2) ≤ R)
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j)))
    (X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin r → Mat d × Mat d)
    (hX : ∀ N y ω j, X N y ω j =
      (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω,
        energyTensor (M N) (m N) (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (Xl : Fin r → Ω₁ → Mat d) (hind : iIndepFun Xl P₁)
    (hlaw : ∀ j : Fin r, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀
        (lam j - if (j : ℕ) = 0 then 0 else lam ⟨j - 1, by omega⟩).toNNReal) P₁ P₀)
    (Y : Ω₁ → Fin r → Mat d × Mat d)
    (hY : ∀ ω j, Y ω j =
      ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
        Real.exp (-lam j) •
          ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
            (((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))) :
    (∀ N, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2),
      AEMeasurable (X N y) (M N).P.toMeasure) ∧
    (∀ g : (Fin r → Mat d × Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
        (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
      (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2),
        Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
      Integrable (fun ω ↦ g (Y ω)) P₁ ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
        (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
    (∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
        fun y ↦ Book.Ch02.matrixOperatorNorm ((X N y ω i).1 - (X N y ω j).1) ^ p)
        ∂(M N).P.toMeasure) atTop (𝓝 0)) := by
  have hnr : ∀ N j, n N ⟨r - 1, by omega⟩ ≤ n N j := fun N j ↦
    hanti N (Fin.le_def.2 (by simp; omega))
  have hn' : ∀ N j, n N j ≤ m N - 2 := fun N j ↦ (hanti N (Fin.le_def.2 (by simp))).trans (hn N)
  have hϱ' : ∀ N j, molecularRatio (M N).nu (γ N) cstar (n N j + 2) ≤ R := fun N j ↦
    (LLN.molecularRatio_anti (hγ N) hcstar.1 (by linarith [hnr N j])).trans (hϱ N)
  have hlim' : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (0 : Vec d) 0 (n N i) (n N j))) atTop (𝓝 (lam (min i j))) := by
    intro i j
    refine (hlim (min i j)).congr fun N ↦ ?_
    rw [show pairScale (m N) (0 : Vec d) 0 (n N i) (n N j) = max (n N i) (n N j) from
      le_antisymm (gnsplit_pairScale_le (le_max_left _ _) (le_max_right _ _)
        (by rw [sub_self, norm_zero]; positivity)) (gndesc_le_pairScale _ _ _ (hn' N i) (hn' N j))]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_left (hanti N h)]
    · rw [min_eq_right h, max_eq_right (hanti N h)]
  have hdens : ∀ N, crsepnUnif d (m N - 2) ≤ ENNReal.ofReal (1 * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m N - 2)) := fun N ↦ by rw [one_mul, crsepnUnif]
  have hae : ∀ N, ∀ᵐ u ∂crsepnUnif d (m N - 2), u ∈ cube (0 : Vec d) (m N - 2) := fun N ↦
    gndesc_ae_mem_cube aemeasurable_id (by rw [Measure.map_id]; exact hdens N)
  have h := tendsto_cells_translated d hd cstar hcstar r hr 1 R γ hγ hγ0 M hM hRot m n hn' hϱ' (fun N ↦ crsepnUnif d (m N - 2))
    (fun N ↦ inferInstance) hdens (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun N i ↦ by simpa using hae N)
    (fun i j ↦ lam (min i j)) hlim'
  dsimp only at h
  obtain ⟨hTD, hmain⟩ := h
  have hmono : Monotone lam := fun i j hij ↦ by
    have := (hTD i j i).2.2.2.1
    simpa [min_eq_left hij] using this
  have key := hmain Ω₀ P₀ G₀ hG₀ (pathTree lam hlam hmono)
    (by rw [pathTree_height]; funext i; simp) (by funext i j; exact pathTree_branchHeight i j) Ω₁ P₁
    (fun E ω ↦ pathXi Xl ⟨0, by omega⟩ E ω)
    (pathTree_isEdgeFamily hG₀ Xl ⟨0, by omega⟩ hind hlaw)
  dsimp only at key
  obtain ⟨hA, hB, hC, -⟩ := key
  have hXp : ∀ N (p : Vec d × (ℤ → ShellField d)) i,
      (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N i) (cellOf (n N i) (p.1 + 0))) (n N i)) p.2,
        energyTensor (M N) (m N) (cube (latticePt (n N i) (cellOf (n N i) (p.1 + 0))) (n N i)) p.2) =
      X N (cellOf (n N ⟨r - 1, by omega⟩) p.1) p.2 i := by
    intro N p i
    rw [hX, latticePt_soCentre_cellOf (hnr N i) (u := p.1) rfl, add_zero]
  have hYp : ∀ ω i,
      ((pathTree lam hlam hmono).edgeProduct (fun E ↦ pathXi Xl ⟨0, by omega⟩ E ω) (some i),
        Real.exp (-lam (min i i)) •
          (((pathTree lam hlam hmono).edgeProduct (fun E ↦ pathXi Xl ⟨0, by omega⟩ E ω) (some i)).transpose *
            (pathTree lam hlam hmono).edgeProduct (fun E ↦ pathXi Xl ⟨0, by omega⟩ E ω) (some i))) =
      Y ω i := by
    intro ω i
    rw [hY, pathTree_edgeProduct, min_self]
  simp only [hXp, hYp] at hA hB hC
  have : TopologicalSpace.PseudoMetrizableSpace (Fin r → Mat d × Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
      (Fin r → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))
  have : OpensMeasurableSpace (Fin r → Mat d × Mat d) :=
    inferInstanceAs (OpensMeasurableSpace
      (Fin r → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))
  have : SecondCountableTopology (Fin r → Mat d × Mat d) :=
    inferInstanceAs (SecondCountableTopology
      (Fin r → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))
  have hle : ∀ N, n N ⟨r - 1, by omega⟩ ≤ m N - 2 := fun N ↦ hn' N _
  have hC' : ∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
      (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2),
        Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
      Integrable (fun ω ↦ g (Y ω)) P₁ ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
        (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)) := by
    intro g hg hpoly
    obtain ⟨hi, hY', ht⟩ := hC g hg hpoly
    refine ⟨hi.mono fun N h y hy ↦ integrable_slice (hle N) (G := fun y ω ↦ g (X N y ω)) h hy, hY',
      ht.congr' (hi.mono fun N h ↦ ?_)⟩
    exact integral_prod_cellOf (hle N) (G := fun y ω ↦ g (X N y ω)) h
  refine ⟨fun N y hy ↦ aemeasurable_slice (hle N) (F := X N) (hA N) hy, fun g ↦ ?_, hC', ?_⟩
  · refine (hB g).congr fun N ↦ ?_
    have hint : Integrable (fun p : Vec d × (ℤ → ShellField d) ↦
        g (X N (cellOf (n N ⟨r - 1, by omega⟩) p.1) p.2)) ((crsepnUnif d (m N - 2)).prod (M N).P.toMeasure) :=
      Integrable.of_bound (g.continuous.comp_aestronglyMeasurable (hA N).aestronglyMeasurable) ‖g‖
        (Filter.Eventually.of_forall fun p ↦ g.norm_coe_le_norm _)
    exact integral_prod_cellOf (hle N) (G := fun y ω ↦ g (X N y ω)) hint
  · intro i j hij p hp
    have hz : ∀ k : Fin r, stepLen lam k = 0 → ∀ᵐ ω ∂P₁, Xl k ω = 1 := fun k hk ↦ by
      have h := hlaw k
      have e : (lam k - if (k : ℕ) = 0 then 0 else lam ⟨k - 1, by omega⟩) = 0 := hk
      rw [e, Real.toNNReal_zero] at h
      have h1 := h.measure_mem_eq (measurableSet_singleton (1 : Mat d)).compl
      have h0 : ∀ᵐ ω ∂P₀, MatrixChaos.brownianSL hG₀ 0 ω = 1 := gnsplit_brownianSL_zero hG₀
      rw [ae_iff] at h0 ⊢
      exact h1.trans h0
    have key : ∀ a b : Fin r, a ≤ b → lam a = lam b → ∀ᵐ ω ∂P₁, (Y ω a).1 = (Y ω b).1 := by
      intro a b hab hlab
      have hall : ∀ᵐ ω ∂P₁, ∀ k, stepLen lam k = 0 → Xl k ω = 1 := by
        rw [ae_all_iff]
        intro k
        by_cases hk : stepLen lam k = 0
        · exact (hz k hk).mono fun ω h _ ↦ h
        · exact Filter.Eventually.of_forall fun ω h ↦ absurd h hk
      filter_upwards [hall] with ω hω
      have : ∀ t : ℕ, ∀ b : Fin r, (b : ℕ) = a + t → lam a = lam b → (Y ω b).1 = (Y ω a).1 := by
        intro t
        induction t with
        | zero =>
          intro b hb _
          rw [show b = a from Fin.ext (by simpa using hb)]
        | succ t ih =>
          intro b hb hl
          have hb0 : (b : ℕ) ≠ 0 := by omega
          have hb' : ((⟨b - 1, by omega⟩ : Fin r) : ℕ) = a + t := by simp; omega
          have hmid : lam a = lam ⟨b - 1, by omega⟩ :=
            le_antisymm (hmono (Fin.le_def.2 (by simp; omega)))
              (hl ▸ hmono (Fin.le_def.2 (by simp)))
          have hs : stepLen lam b = 0 := by
            unfold stepLen
            simp only [hb0, ite_false]
            rw [← hmid, ← hl, sub_self]
          have := ih ⟨b - 1, by omega⟩ hb' hmid
          rw [hY, hY] at this ⊢
          simp only at this ⊢
          rw [pathListProd_succ Xl ω b ⟨b - 1, by omega⟩ (by simp; omega), hω b hs, one_mul]
          exact this
      exact (this (b - a) b (by have := Fin.le_def.1 hab; omega) hlab).symm
    have hae : ∀ᵐ ω ∂P₁, (Y ω i).1 = (Y ω j).1 := by
      rcases le_total i j with h | h
      · exact key i j h hij
      · exact (key j i h hij.symm).mono fun ω h ↦ h.symm
    set g : (Fin r → Mat d × Mat d) → ℝ := fun x ↦
      Book.Ch02.matrixOperatorNorm ((x i).1 - (x j).1) ^ p with hg
    have hgc : Continuous g := by
      refine (ShellField.continuous_matrixOperatorNorm.comp ?_).rpow_const (fun _ ↦ Or.inr hp.le)
      exact ((continuous_apply i).fst).sub ((continuous_apply j).fst)
    set C : ℝ := (d : ℝ) * d with hC
    have hC0 : 0 ≤ C := by positivity
    have hCb : ∀ A : Mat d, Book.Ch02.matrixOperatorNorm A ≤ C * ‖A‖ := fun A ↦
      (Book.Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm A).trans <|
        (Book.Ch02.matrixFrobeniusNorm_le_sum_abs_entries A).trans <|
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Matrix.norm_entry_le_entrywise_sup_norm A).trans_eq (by simp [hC, mul_assoc])
    have hgp : ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q) := by
      refine ⟨(2 * C) ^ p, p, fun x ↦ ?_⟩
      have hx : ‖(x i).1 - (x j).1‖ ≤ 2 * ‖x‖ := by
        calc _ ≤ ‖(x i).1‖ + ‖(x j).1‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖x‖ := add_le_add ((norm_fst_le _).trans (norm_le_pi_norm x i))
              ((norm_fst_le _).trans (norm_le_pi_norm x j))
          _ = 2 * ‖x‖ := by ring
      have h1 : Book.Ch02.matrixOperatorNorm ((x i).1 - (x j).1) ≤ 2 * C * ‖x‖ :=
        (hCb _).trans (by nlinarith)
      have h2 : 0 ≤ Book.Ch02.matrixOperatorNorm ((x i).1 - (x j).1) := norm_nonneg _
      rw [hg, abs_of_nonneg (Real.rpow_nonneg h2 _)]
      calc _ ≤ (2 * C * ‖x‖) ^ p := Real.rpow_le_rpow h2 h1 hp.le
        _ = (2 * C) ^ p * ‖x‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg _)
        _ ≤ (2 * C) ^ p * (1 + ‖x‖ ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)
    obtain ⟨hi, -, ht⟩ := hC' g hgc hgp
    have h0 : ∫ ω, g (Y ω) ∂P₁ = 0 := by
      refine integral_eq_zero_of_ae (hae.mono fun ω h ↦ ?_)
      have : Book.Ch02.matrixOperatorNorm (0 : Mat d) = 0 := by simp [Book.Ch02.matrixOperatorNorm]
      simp only [hg, h, sub_self, this, Pi.zero_apply]
      exact Real.zero_rpow hp.ne'
    rw [h0] at ht
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at ht'
    refine ht'.congr' (hi.mono fun N hN ↦ ?_)
    have hint := Wedge.wedge_integrable_cellAvg (finite_cellIndex d _ _) (F := fun y ω ↦ g (X N y ω)) hN
    exact ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω ↦
      Wedge.wedge_cellAvg_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)

end IntermittentField.Corollaries.Nested
