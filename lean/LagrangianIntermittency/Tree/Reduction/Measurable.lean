module

public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Genealogy.Translated.Cell
import LagrangianIntermittency.Brownian.Gauss.Project
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Lemma 16.2, Step 2: measurability of the functions

`sections/13-tree.tex:55` ("these functions of the shells and of `x` are measurable"). The cell
matrices are only a.e. measurable in the shells, so each function `h(ω, x)` is shown to agree, for
`ℙ`-almost every `ω` and every `x`, with a jointly Borel function. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- For `ℙ`-a.e. `ω` and all `x`, `𝔹(x)` agrees with a jointly Borel function of `(ω, x)`. -/
theorem lltree2_exists_measurable_treeB [NeZero d] (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2) :
    ∃ B : (ℤ → ShellField d) × Vec d → Mat d, Measurable B ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treeB M m n ω x = B (ω, x) := by
  classical
  set G : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun z ω ↦
    if z ∈ cellIndex d n (m - 2) then cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω else 0
    with hG
  have hmeas : ∀ z, AEMeasurable (G z) M.P.toMeasure := fun z ↦ by
    by_cases hz : z ∈ cellIndex d n (m - 2)
    · have hQ : cube (latticePt n z) n ⊆ cube (0 : Vec d) m :=
        (gncells_cube_sub hn hz).trans (gnsplit_cube_mono (by omega))
      simp only [hG, hz, ite_true]
      exact gndesc_aemeasurable_cubeMatrix M m 0 (measurableSet_cube _ _) hQ
    · simp only [hG, hz, ite_false]; exact aemeasurable_const
  obtain ⟨H, hH, hall⟩ := lltree_exists_borel_cellOf (d := d) M.P.toMeasure n hmeas
    (measurable_id : Measurable (id : Vec d → Vec d))
  refine ⟨(Prod.snd ⁻¹' treeCellSet d n m).indicator H,
    hH.indicator (measurable_snd (measurableSet_treeCellSet n m)), ?_⟩
  filter_upwards [hall] with ω hω x
  by_cases hx : x ∈ treeCellSet d n m
  · rw [Set.indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' treeCellSet d n m from hx),
      lltree2_treeB_of_mem M ω hx.2 hx.1, ← hω x]
    simp only [hG, id, hx.2, ite_true]
  · rw [Set.indicator_of_notMem (show (ω, x) ∉ Prod.snd ⁻¹' treeCellSet d n m from hx)]
    exact Set.indicator_of_notMem hx _

/-- `(ω, x) ↦ u_m[ξ](x)` is Borel. -/
theorem lltree2_measurable_solution [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m ξ q.1 q.2 :=
  by
  have h : Measurable fun q : (ℤ → ShellField d) × Vec d ↦
      ((q.1, ξ, q.2) : (ℤ → ShellField d) × Vec d × Vec d) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h2 := (Paths.measurable_continuousSolution M m).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- `x ↦ u_m[ξ](x)` is Borel, for every sample. -/
theorem lltree2_measurable_solution_apply [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : Measurable (continuousSolution M m ξ ω) := by
  have h : Measurable fun x : Vec d ↦ ((ω, x) : (ℤ → ShellField d) × Vec d) :=
    measurable_prodMk_left
  have h2 := (lltree2_measurable_solution M m ξ).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- `D_t` is jointly Borel in the shells and the path. -/
theorem lltree2_measurable_treeInc [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d) (k : ℤ)
    (t : ℝ) :
    Measurable fun q : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      treeInc M m n ξ k q.1 t q.2 :=
  ((Paths.measurable_pathIncrement (cube_isDomain (0 : Vec d) k).1
      (lltree2_measurable_solution M m ξ) _).sub
    (Paths.measurable_pathIncrement (cube_isDomain (0 : Vec d) k).1
      (lltree2_measurable_solution M m ξ) _)).const_mul _

/-- `(ω, x) ↦ ∫ H(ω, x, X) d𝖯^x_ω` is Borel for Borel `H`. -/
theorem lltree2_measurable_integral_law (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ)
    {H : (ℤ → ShellField d) × Vec d → ContinuousPath (Vec d) → ℝ}
    (hH : Measurable (Function.uncurry H)) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      ∫ w, H p w ∂(cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure := by
  let κ : Kernel ((ℤ → ShellField d) × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p ↦ (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure,
      Paths.measurable_cutoffDiffusion_omegaReg hd hγ ν m⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ (cutoffDiffusion hd hγ ν m p.1 p.2).2⟩
  exact (hH.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- Restricting a Borel function of `(p, X)` to the event `{c < T(□_k)}` keeps it Borel. -/
theorem lltree2_measurable_alive {α : Type*} [MeasurableSpace α] (k : ℤ) (c : ℝ)
    {f : α → ContinuousPath (Vec d) → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun a ↦
      {w | ENNReal.ofReal c < ContinuousPath.exitTime (cube 0 k) w}.indicator (f a)) :=
  hf.indicator (measurable_snd
    (Process.llmarkov_measurableSet_alive (cube_isDomain (0 : Vec d) k).1 c.toNNReal))

/-- A Borel test of `(𝔹(X_σ), D_t)`, with `𝔹` replaced by a Borel function of `(ω, x)`, is Borel in
`((ω, x), X)`. -/
private theorem lltree2_measurable_test [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    {B : (ℤ → ShellField d) × Vec d → Mat d} (hB : Measurable B)
    {Φ : Mat d → ℝ → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    {y : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → Vec d} (hy : Measurable y)
    (t : ℝ) :
    Measurable fun q : ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) ↦
      Φ (B (q.1.1, y q)) (treeInc M m n ξ m q.1.1 t q.2) :=
  hΦ.comp ((hB.comp ((measurable_fst.comp measurable_fst).prodMk hy)).prodMk
    ((lltree2_measurable_treeInc M m n ξ m t).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

variable [NeZero d] (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) {m n : ℤ}
  (hn : n ≤ m - 2) (ξ : Vec d)

include hn in
/-- `f_j` is measurable in `(ω, x)`. -/
theorem lltree2_exists_measurable_treeF {Φ : Fin r → Mat d → ℝ → ℝ}
    (hΦ : ∀ j, Measurable (Function.uncurry (Φ j))) (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ)
    (j : Fin r) :
    ∃ F : (ℤ → ShellField d) × Vec d → ℝ, Measurable F ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treeF M hd hγ m n ξ Φ s α j ω x = F (ω, x) := by
  obtain ⟨B, hB, hBe⟩ := lltree2_exists_measurable_treeB M hn
  refine ⟨(Prod.snd ⁻¹' cube (0 : Vec d) (m - 2)).indicator fun p ↦
    ∫ w, {w | ENNReal.ofReal (treeEnd M n s α - treeTime M n s α j + diffusiveTime M n) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ ∏ l ∈ Finset.Ici j,
          Φ l (B (p.1, w (treeTime M n s α l - treeTime M n s α j).toNNReal))
            (treeInc M m n ξ m p.1 (treeTime M n s α l - treeTime M n s α j) w)) w
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure, ?_, ?_⟩
  · refine Measurable.indicator ?_ (measurable_snd (measurableSet_cube _ _))
    refine lltree2_measurable_integral_law hd hγ _ m (lltree2_measurable_alive _ _ ?_)
    exact Finset.measurable_prod _ fun l _ ↦ lltree2_measurable_test M m n ξ hB (hΦ l)
      ((ContinuousPath.measurable_coordinateProcess _).comp measurable_snd) _
  · filter_upwards [hBe] with ω hω x
    simp only [treeF, hω]
    rfl

include hn in
/-- `φ` is measurable in `(ω, x)`. -/
theorem lltree2_exists_measurable_treePhi {Φ : Mat d → ℝ → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∃ F : (ℤ → ShellField d) × Vec d → ℝ, Measurable F ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treePhi M hd hγ m n ξ Φ ω x = F (ω, x) := by
  obtain ⟨B, hB, hBe⟩ := lltree2_exists_measurable_treeB M hn
  refine ⟨(Prod.snd ⁻¹' cube (0 : Vec d) (m - 2)).indicator fun p ↦
    ∫ w, {w | ENNReal.ofReal (diffusiveTime M n) <
          ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ Φ (B (p.1, p.2)) (treeInc M m n ξ m p.1 0 w)) w
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m p.1 p.2).toMeasure, ?_, ?_⟩
  · refine Measurable.indicator ?_ (measurable_snd (measurableSet_cube _ _))
    exact lltree2_measurable_integral_law hd hγ _ m (lltree2_measurable_alive _ _
      (lltree2_measurable_test M m n ξ hB hΦ (measurable_snd.comp measurable_fst) _))
  · filter_upwards [hBe] with ω hω x
    simp only [treePhi, hω]
    rfl

include hn in
/-- `ψ` is measurable in `(ω, x)`. -/
theorem lltree2_exists_measurable_treePsi {Φ : Mat d → ℝ → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∃ F : (ℤ → ShellField d) × Vec d → ℝ, Measurable F ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treePsi M m n ξ Φ ω x = F (ω, x) := by
  obtain ⟨B, hB, hBe⟩ := lltree2_exists_measurable_treeB M hn
  refine ⟨(Prod.snd ⁻¹' treeCellSet d n m).indicator fun p ↦
    ∫ z, Φ (B p) (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (B p) ξ) * z) ∂gaussianReal 0 1,
    ?_, ?_⟩
  · refine Measurable.indicator ?_ (measurable_snd (measurableSet_treeCellSet n m))
    have hv : Measurable fun A : Mat d ↦ Book.Ch02.vecNorm (matVecMul A ξ) := by
      refine Brownian.llgauss_continuous_vecNorm.measurable.comp (Measurable.of_eval fun i ↦ ?_)
      unfold matVecMul
      exact Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul_const _
    have h2 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × ℝ ↦
        Φ (B q.1) (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (B q.1) ξ) * q.2) :=
      hΦ.comp ((hB.comp measurable_fst).prodMk
        ((((hv.comp hB).comp measurable_fst).const_mul _).mul measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right'.measurable
  · filter_upwards [hBe] with ω hω x
    simp only [treePsi, hω]
    rfl

omit [NeZero d] in
/-- `𝖦 f(x) = 𝔼 f(x + √v N')` with the centred Gaussian vector of covariance `v`. -/
theorem lltree2_treeAvg_eq (v : ℝ≥0) (f : Vec d → ℝ) (x : Vec d) :
    treeAvg v f x = ∫ y, f (x + y) ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 v := by
  have hmap : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (MeasurableEquiv.addLeft x) =
      Measure.pi fun i ↦ gaussianReal (x i) v := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 v)
      (f := fun i t ↦ x i + t) fun i ↦ (measurable_const_add (x i)).aemeasurable
    simp only [gaussianReal_map_const_add, zero_add] at h
    exact h
  rw [treeAvg, ← hmap, integral_map_equiv]
  rfl

include hn in
/-- `g_j` is measurable in `(ω, x)`. -/
theorem lltree2_exists_measurable_treeG {Φ : Fin r → Mat d → ℝ → ℝ}
    (hΦ : ∀ j, Measurable (Function.uncurry (Φ j))) (s : Fin (r - 1) → ℤ) (α : Fin (r - 1) → ℝ)
    (j : Fin r) :
    ∃ F : (ℤ → ShellField d) × Vec d → ℝ, Measurable F ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treeG M m n ξ Φ s α j ω x = F (ω, x) := by
  have key : ∀ (k : ℕ) (j : Fin r), r - j.val = k →
      ∃ F : (ℤ → ShellField d) × Vec d → ℝ, Measurable F ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ x, treeG M m n ξ Φ s α j ω x = F (ω, x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      obtain ⟨P, hP, hPe⟩ := lltree2_exists_measurable_treePsi M hn ξ (hΦ j)
      by_cases h : j.val + 1 < r
      swap
      · refine ⟨P, hP, hPe.mono fun ω hω x ↦ ?_⟩
        rw [treeG, dite_eq_right h, hω]
      obtain ⟨F, hF, hFe⟩ := ih (r - (j.val + 1)) (by omega) ⟨j.val + 1, h⟩ rfl
      set v := treeVar (α ⟨j.val, by omega⟩) (s ⟨j.val, by omega⟩) with hv
      refine ⟨fun p ↦ P p * ∫ y, F (p.1, p.2 + y)
        ∂Measure.pi fun _ : Fin d ↦ gaussianReal 0 v, hP.mul ?_, ?_⟩
      · have h2 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦
            F (q.1.1, q.1.2 + q.2) :=
          hF.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).add measurable_snd))
        exact h2.stronglyMeasurable.integral_prod_right'.measurable
      · filter_upwards [hPe, hFe] with ω hω hω' x
        rw [treeG, dite_eq_left h, hω, lltree2_treeAvg_eq]
        simp only [hω', hv]
  exact key _ j rfl


end

end LagrangianIntermittency.Tree
