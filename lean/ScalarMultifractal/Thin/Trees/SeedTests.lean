module

public import ScalarMultifractal.Thin.Block.CellTests
public import ScalarMultifractal.Thin.Trees.SeedCells
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Maximal.Sigma
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Thin.Block.ErrorTransfer
import ScalarMultifractal.Thin.Trees.Chain

/-! # The tests of the chosen seeds (Lemma 9.9, Step 1)

Source: `sections/09-thin.tex:104-106`. A seed `R = x + □_{l-b-4}` in a cell `A` of scale `l` passes
if an event `S` of the shells of the scales at most `l - b - 2` near `R` holds and `R` passes the tests
(iii) of Lemma 9.6 with the cutoff `l + 2`, together with the error of `R` itself. The event depends on
the shells of the scales at most `l + 2` on the window of scale `l - 2`; if `A` passes its tests, then
`R` passes the tests `(b, t)` and `e(R; 0) ≤ 1`. The chosen seeds of the cells of the scales
`l_i = -(k + 2) + (i + 1) Δ` around one point fail independently of each other. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The seed `x + □_{l-b-4}` in a cell of scale `l` passes its tests. The source also
tests the error at the scale `l - b - 4` of the seed itself; here this test is one of the cell tests at the
scale `l - b - 6`, which are all imposed. -/
@[expose] def SeedGood (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ)
    (S : ℤ → Vec d → Set (ℤ → ShellField d)) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d) : Prop :=
  ω ∈ S (l - b - 4) x ∧ CellTests γ M b t x (l - b - 4) (l + 2) ω ∧
    CellTests γ M b t x (l - b - 6) (l + 2) ω

/-- The centre of the chosen seed of the cell of scale `l` around `z`. -/
@[expose] noncomputable def seedCentre [NeZero d] (b : ℕ) (l : ℤ) (z : Vec d) : Vec d :=
  latticePt (l - b - 4) (seedIndex b (cellOf l z) (seedSign l (cellOf l z) z))

/-- The scale `l_i = -(k + 2) + (i + 1) Δ`. -/
@[expose] def level (k Δ i : ℕ) : ℤ := -((k : ℤ) + 2) + (i + 1) * Δ

/-- **Locality of the tests of a seed.** -/
theorem measurableSet_seedGood (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ)
    {S : ℤ → Vec d → Set (ℤ → ShellField d)} {l : ℤ} {x : Vec d}
    (hS : ∀ U : Set (Vec d), closure (cube x (l - b - 4 + 2)) ⊆ U →
      MeasurableSet[sigmaLE M (l - b - 4 + 2) U] (S (l - b - 4) x)) :
    MeasurableSet[sigmaLE M (l + 2) (closure (cube x (l - 2)))] {ω | SeedGood γ M b t S l x ω} := by
  have h1 := Weighted.wtSigmaLE_mono M (show l - b - 4 + 2 ≤ l + 2 by lia) subset_rfl _
    (hS (closure (cube x (l - 2))) (closure_mono (TwoLevel.chainA_cube_subset x (by lia))))
  have h2 := measurableSet_cellTests γ M b t x (s := l - b - 4) (m := l + 2) (by lia)
    (closure_mono (TwoLevel.chainA_cube_subset x (by lia : l - b - 4 + 2 + b ≤ l - 2)))
  have h3 := measurableSet_cellTests γ M b t x (s := l - b - 6) (m := l + 2) (by lia)
    (closure_mono (TwoLevel.chainA_cube_subset x (by lia : l - b - 6 + 2 + b ≤ l - 2)))
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (l + 2) (closure (cube x (l - 2)))
  exact h1.inter (h2.inter h3)

/-- **A passing seed in a cell which passes its tests.** -/
theorem exists_passesTests_of_seedGood (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (b b' : ℕ) (t' : ℝ) (S : ℤ → Vec d → Set (ℤ → ShellField d)) (x y : Vec d) (l : ℤ)
        (ω : ℤ → ShellField d), PassesTests γ M b' t' x l ω → cube y (l - 2) ⊆ cube x l →
        SeedGood γ M b t S l y ω → PassesTests γ M b t y (l - b - 4) ω ∧
          cubeError M 0 y (l - b - 4) (1 / 32) ω ≤ 1 := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_passesTests_of_cellTests d hd cstar hc ht
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_cubeError_zero_le d hd cstar hc ht
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ M hM hγ b b' t' S x y l ω hA hy hR ↦ ?_⟩
  have hl : l + 2 ≤ 0 := by have := hA.2.1; lia
  have hx : cube x l ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset x (by lia)).trans hA.1
  refine ⟨H₁ γ M hM (hγ.trans (min_le_left _ _)) b x y l (l - b - 4) ω hl (by lia) hx
    ((TwoLevel.chainA_cube_subset y (by lia)).trans hy) hA.2.2.2.2 hR.2.1, ?_⟩
  refine (H₂ γ M hM (hγ.trans (min_le_right _ _)) x y l (l - b - 4) ω hl (by lia)
    (((TwoLevel.chainA_cube_subset y (by lia)).trans hy).trans
      (TwoLevel.chainA_cube_subset x (by lia))) hA.2.2.2.2
    (hR.2.2.1 _ (Finset.mem_Icc.2 ⟨by lia, by lia⟩))).trans ht.2

/-- The cells of small scale around a point of `closure □_{-2}` lie in `□_0`. -/
theorem cube_subset_zero {z x : Vec d} (hz : z ∈ closure (cube (0 : Vec d) (-2))) {l j : ℤ}
    (hx : z ∈ closure (cube x l)) (hlj : l ≤ j) (hj : j ≤ -2) : cube x j ⊆ cube 0 0 := by
  have h := Cells.closure_cube_subset_closedBall (closure_mono (TwoLevel.chainA_cube_subset x hlj) hx)
  intro p hp
  have h1 := Metric.mem_closedBall.1 (h (subset_closure hp))
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_zero_right] at hz
  have h2 : (3 : ℝ) ^ j ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj
  rw [mem_cube_iff_norm_sub_lt, sub_zero]
  have h3 := norm_le_norm_add_norm_sub' p z
  rw [dist_eq_norm] at h1
  norm_num at h2 hz ⊢
  linarith

theorem closure_seedCentre_window_subset [NeZero d] (b : ℕ) (l : ℤ) (z : Vec d) :
    closure (cube (seedCentre b l z) (l - 2)) ⊆ cube (latticePt l (cellOf l z)) l :=
  closure_seed_window_subset b l _ (by unfold seedSign; split_ifs <;> simp)

theorem level_add {k Δ i j : ℕ} (h : i < j) : level k Δ i + Δ ≤ level k Δ j := by
  have : ((i : ℤ) + 1 + 1) * Δ ≤ (j + 1) * Δ := mul_le_mul_of_nonneg_right (by lia) (by lia)
  unfold level
  linarith only [this]

theorem level_le {k Δ i T : ℕ} (hi : i < T) (hT : 4 * (T * Δ) ≤ k) :
    level k Δ i ≤ -(k + 2) + k / 4 := by
  have : ((i : ℤ) + 1) * Δ ≤ T * Δ := mul_le_mul_of_nonneg_right (by lia) (by lia)
  unfold level
  have h : 4 * ((T : ℤ) * Δ) ≤ k := by exact_mod_cast hT
  lia

theorem le_level (k Δ i : ℕ) : -((k : ℤ) + 2) ≤ level k Δ i := by
  unfold level
  have : (0 : ℤ) ≤ (i + 1) * Δ := by positivity
  linarith only [this]

open Classical in
/-- **The number of failing seeds around a point.** -/
theorem exists_measure_card_seed_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (b : ℕ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) {Δ : ℕ} (hΔ : 1 + 9 * √d ≤ 5 / 18 * 3 ^ Δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (S : ℤ → Vec d → Set (ℤ → ShellField d)) (k T : ℕ), 4 * (T * Δ) ≤ k →
      (∀ (r : ℤ) (x : Vec d), -((k : ℤ) + 2) - b - 4 ≤ r → r ≤ -2 → cube x r ⊆ cube 0 0 →
        (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
          MeasurableSet[sigmaLE M (r + 2) U] (S r x)) ∧
        M.P.toMeasure (S r x)ᶜ ≤ ENNReal.ofReal (p / 3)) →
      ∀ z ∈ closure (cube (0 : Vec d) (-2)), ∀ n : ℕ,
        M.P.toMeasure {ω | n ≤ (Finset.univ.filter fun i : Fin T ↦
          ¬SeedGood γ M b t S (level k Δ i) (seedCentre b (level k Δ i) z) ω).card} ≤
          2 ^ T * ENNReal.ofReal p ^ n := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_measure_not_cellTests_le d hd cstar hc b ht (by positivity : 0 < p / 3)
  refine ⟨γ₀, hγ₀, fun γ M hM hR hγ S k T hT hS z hz n ↦ ?_⟩
  have hl (i : Fin T) : level k Δ i ≤ -2 := by have := level_le i.2 hT; lia
  have hsub (i : Fin T) := closure_seedCentre_window_subset b (level k Δ i) z
  have hcell (i : Fin T) : cube (latticePt (level k Δ i) (cellOf (level k Δ i) z)) (level k Δ i) ⊆
      cube 0 0 := cube_subset_zero hz (Cells.mem_closure_cube_cellOf _ z) le_rfl (hl i)
  have hS' (i : Fin T) := hS (level k Δ i - b - 4) (seedCentre b (level k Δ i) z)
    (by have := le_level k Δ i; lia) (by have := hl i; lia)
    (((TwoLevel.chainA_cube_subset _ (by lia)).trans (subset_closure.trans (hsub i))).trans (hcell i))
  have hmeas (i : Fin T) : MeasurableSet[sigmaLE M (level k Δ i + 2)
      (closure (cube (seedCentre b (level k Δ i) z) (level k Δ i - 2)))]
      {ω | ¬SeedGood γ M b t S (level k Δ i) (seedCentre b (level k Δ i) z) ω} := by
    have h := measurableSet_seedGood γ M b t (hS' i).1
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (level k Δ i + 2)
      (closure (cube (seedCentre b (level k Δ i) z) (level k Δ i - 2)))
    exact h.compl
  refine measure_card_chain_le M hM (m := fun i ↦ level k Δ i + 2) (n := fun i ↦ level k Δ i - Δ + 2)
    (U := fun i ↦ closure (cube (seedCentre b (level k Δ i) z) (level k Δ i - 2)))
    (W := fun i ↦ Metric.closedBall z ((3 : ℝ) ^ (level k Δ i - Δ)))
    (E := fun i ↦ {ω | ¬SeedGood γ M b t S (level k Δ i) (seedCentre b (level k Δ i) z) ω})
    (fun _ ↦ isClosed_closure.measurableSet) (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun i ↦ by lia) (fun i j hij ↦ by have := level_add (k := k) (Δ := Δ) (Fin.lt_def.1 hij); lia)
    (fun i j hij ↦ ?_) (fun i x hx x' hx' ↦ seed_window_separated hΔ hx hx') hmeas (fun i ↦ ?_) n
  · refine (hsub i).trans ((subset_closure.trans (Cells.closure_cube_subset_closedBall
      (Cells.mem_closure_cube_cellOf _ z))).trans (Metric.closedBall_subset_closedBall ?_))
    exact zpow_le_zpow_right₀ (by norm_num)
      (by have := level_add (k := k) (Δ := Δ) (Fin.lt_def.1 hij); lia)
  · set l := level k Δ i
    set x := seedCentre b l z
    have h : {ω | ¬SeedGood γ M b t S l x ω} ⊆ (S (l - b - 4) x)ᶜ ∪
        ({ω | ¬CellTests γ M b t x (l - b - 4) (l + 2) ω} ∪
          {ω | ¬CellTests γ M b t x (l - b - 6) (l + 2) ω}) := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hcon
      exact hω hcon
    refine (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add (hS' i).2
      ((measure_union_le _ _).trans (add_le_add (H γ M hM hR hγ x _ _ (by lia))
        (H γ M hM hR hγ x _ _ (by lia))))).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end ScalarMultifractal.Thin.Trees
