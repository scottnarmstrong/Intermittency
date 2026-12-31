module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# The equally split measure on the limit points of a tree of sets

Source: `sections/07-levels.tex:158-160` (proof of Theorem 3.7, "A Frostman measure"). Every good node of
generation `j` has `N j` good children, whose sets `B` are pairwise disjoint and lie in the set `C ⊆ B` of the
node. The product of the uniform measures on `Fin (N j)` is carried to the limit points of the paths. A ball
of radius `r j` about a limit point has at most the mass of one node of generation `j`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def node {N : ℕ → ℕ} {P : ℕ → ι → Prop} (z₀ : {z // P 0 z})
    (f : ∀ j, {z // P j z} → Fin (N j) → {z // P (j + 1) z}) (w : ∀ j, Fin (N j)) :
    ∀ j, {z // P j z}
  | 0 => z₀
  | j + 1 => f j (node z₀ f w j) (w j)

private theorem node_congr {N : ℕ → ℕ} {P : ℕ → ι → Prop} (z₀ : {z // P 0 z})
    (f : ∀ j, {z // P j z} → Fin (N j) → {z // P (j + 1) z}) {w w' : ∀ j, Fin (N j)} :
    ∀ j, (∀ i < j, w i = w' i) → node z₀ f w j = node z₀ f w' j
  | 0, _ => rfl
  | j + 1, h => by
    rw [node, node, node_congr z₀ f j fun i hi ↦ h i (by omega), h j (by omega)]

/-- **The measure of a homogeneous tree.** The good nodes of generation `j` are the `z` with `P j z`;
`B j z` and `C j z` are its two sets. If every good node of generation `j` has `N j` good children with
pairwise disjoint sets `B` contained in `C j z`, there is a measure `ϖ` with `ϖ Λ = 1` for a compact
set `Λ` of limit points of paths, and a ball of radius `r j` about a point of `Λ` has mass at most
`(N 0 ⋯ N (j-1))⁻¹`. -/
theorem exists_tree_measure (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (P : ℕ → ι → Prop)
    (B C : ℕ → ι → Set X) (r D : ℕ → ℝ) (hD : Tendsto D atTop (𝓝 0))
    (hr : ∀ j, 0 < r j) (hB : ∀ j z, IsClosed (B j z)) (hBn : ∀ j z, (B j z).Nonempty)
    (hBd : ∀ j z, ∀ x ∈ B j z, ∀ y ∈ B j z, dist x y ≤ D j)
    (hCB : ∀ j z, ∀ x ∈ C j z, Metric.ball x (r j) ⊆ B j z)
    {z₀ : ι} (h₀ : P 0 z₀)
    (step : ∀ j z, P j z → ∃ f : Fin (N j) → ι,
      (∀ i, P (j + 1) (f i) ∧ B (j + 1) (f i) ⊆ C j z) ∧
      ∀ i i', i ≠ i' → Disjoint (B (j + 1) (f i)) (B (j + 1) (f i'))) :
    ∃ (ϖ : Measure X) (Λ : Set X), IsCompact Λ ∧ ϖ Λ = 1 ∧
      (∀ x ∈ Λ, ∃ z : ℕ → ι, z 0 = z₀ ∧ ∀ j, P j (z j) ∧ x ∈ C j (z j)) ∧
      ∀ x ∈ Λ, ∀ j, ϖ (Metric.ball x (r j)) ≤ ∏ i ∈ Finset.range j, ((N i : ℝ≥0∞))⁻¹ := by
  have hCB' (j z) : C j z ⊆ B j z := fun x hx ↦ hCB j z x hx (Metric.mem_ball_self (hr j))
  choose! f hf hfd using step
  let g (j : ℕ) (z : {z // P j z}) (i : Fin (N j)) : {z // P (j + 1) z} :=
    ⟨f j z.1 i, (hf j z.1 z.2 i).1⟩
  let W := ∀ j, Fin (N j)
  let n (w : W) (j : ℕ) : ι := (node ⟨z₀, h₀⟩ g w j).1
  have hns (w : W) (j : ℕ) : B (j + 1) (n w (j + 1)) ⊆ C j (n w j) :=
    (hf j _ (node ⟨z₀, h₀⟩ g w j).2 (w j)).2
  have hanti (w : W) : Antitone fun j ↦ B j (n w j) :=
    antitone_nat_of_succ_le fun j ↦ (hns w j).trans (hCB' _ _)
  -- the limit points
  have hlim (w : W) : ∃ x, ∀ j, x ∈ B j (n w j) := by
    choose y hy using fun j ↦ hBn j (n w j)
    have hc : CauchySeq y := cauchySeq_of_le_tendsto_0 D (fun a b J ha hb ↦
      hBd J _ _ (hanti w ha (hy a)) _ (hanti w hb (hy b))) hD
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, fun j ↦ (hB j _).mem_of_tendsto hx
      (eventually_atTop.2 ⟨j, fun k hk ↦ hanti w hk (hy k)⟩)⟩
  choose x hx using hlim
  have hxC (w : W) (j : ℕ) : x w ∈ C j (n w j) := hns w j (hx w (j + 1))
  have hcont : Continuous x := by
    refine continuous_iff_continuousAt.2 fun w ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := (hD.eventually_lt_const hε).exists
    have h1 : ∀ᶠ w' in 𝓝 w, ∀ i ∈ Finset.range j, w' i = w i :=
      (Finset.eventually_all _).2 fun i _ ↦
        (continuous_apply i).continuousAt.eventually ((isOpen_discrete {w i}).mem_nhds rfl)
    filter_upwards [h1] with w' hw'
    have h2 : n w' j = n w j := congrArg Subtype.val
      (node_congr _ g j fun i hi ↦ hw' i (Finset.mem_range.2 hi))
    exact (hBd j _ _ (h2 ▸ hx w' j) _ (hx w j)).trans_lt hj
  -- different paths have disjoint sets
  have hdisj (w w' : W) (j : ℕ) (h : ∃ i < j, w i ≠ w' i) :
      Disjoint (B j (n w j)) (B j (n w' j)) := by
    induction j with
    | zero => exact absurd h (by simp)
    | succ j ih =>
      by_cases h1 : ∃ i < j, w i ≠ w' i
      · exact (ih h1).mono ((hns w j).trans (hCB' _ _)) ((hns w' j).trans (hCB' _ _))
      · push Not at h1
        have h2 : node ⟨z₀, h₀⟩ g w j = node ⟨z₀, h₀⟩ g w' j := node_congr _ g j h1
        obtain ⟨i, hi, hne⟩ := h
        have hij : i = j := by
          by_contra hij
          exact hne (h1 i (by omega))
        subst hij
        have e : n w' (i + 1) = f i (node ⟨z₀, h₀⟩ g w i).1 (w' i) := by
          rw [h2]
          rfl
        rw [e]
        exact hfd i _ (node ⟨z₀, h₀⟩ g w i).2 _ _ hne
  have (j : ℕ) : Nonempty (Fin (N j)) := ⟨⟨0, hN j⟩⟩
  let ν (j : ℕ) : Measure (Fin (N j)) := (PMF.uniformOfFintype (Fin (N j))).toMeasure
  let lam : Measure W := Measure.infinitePi ν
  have hx' : Measurable x := hcont.measurable
  refine ⟨lam.map x, Set.range x, isCompact_range hcont, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hx' (isCompact_range hcont).measurableSet, Set.preimage_range, measure_univ]
  · rintro _ ⟨w, rfl⟩
    exact ⟨n w, rfl, fun j ↦ ⟨(node ⟨z₀, h₀⟩ g w j).2, hxC w j⟩⟩
  · rintro _ ⟨w, rfl⟩ j
    rw [Measure.map_apply hx' Metric.isOpen_ball.measurableSet]
    have hsub : x ⁻¹' Metric.ball (x w) (r j) ⊆
        Set.pi (Finset.range j) fun i ↦ ({w i} : Set (Fin (N i))) := by
      intro w' hw' i hi
      by_contra hne
      exact Set.disjoint_left.1 (hdisj w' w j ⟨i, Finset.mem_range.1 hi, hne⟩) (hx w' j)
        (hCB j _ _ (hxC w j) hw')
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
      Fintype.card_fin]

end ScalarMultifractal.Levels.Sets
