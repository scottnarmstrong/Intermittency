module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Ultrafilter
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Block.Geometry

/-! # Infinite trees from finite trees (Lemma 9.9, Step 5)

Source: `sections/09-thin.tex:112`. A tree of height `J` in the array `f` of the densities of the cells
satisfies closed conditions on finitely many values of `f`. If the arrays `f_i` converge and carry trees
of heights tending to infinity with one root, the finitely many choices for each generation become
constant along an ultrafilter, and the limits form an infinite tree for the limit of the arrays. -/

public section

open Filter Topology Homogenization AnomalousScaling ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The sets `Tr g`, `g ≤ J`, form a tree with the root `zR` of scale `r`, with `B` children of each node,
blocks of length `N`, densities `C^{±1} 3^{s g N} f_R` and the balance `K` at the enlargement `b + 2`. -/
@[expose] def IsCellTree (f : ℤ → (Fin d → ℤ) → ℝ) (N B b : ℕ) (K C s : ℝ) (r : ℤ) (zR : Fin d → ℤ)
    (J : ℕ) (Tr : ℕ → Finset (Fin d → ℤ)) : Prop :=
  Tr 0 = {zR} ∧
  (∀ g < J, ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
    cube (latticePt (r - (g + 1) * N) y') (r - (g + 1) * N) ⊆
      cube (latticePt (r - g * N) y) (r - g * N)}.ncard = B) ∧
  (∀ g < J, ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
    cube (latticePt (r - (g + 1) * N) y') (r - (g + 1) * N) ⊆
      cube (latticePt (r - g * N) y) (r - g * N)) ∧
  ∀ g ≤ J, ∀ y ∈ Tr g,
    C⁻¹ * (3 : ℝ) ^ (s * g * N) * f r zR ≤ f (r - g * N) y ∧
    f (r - g * N) y ≤ C * (3 : ℝ) ^ (s * g * N) * f r zR ∧
    ∑ c ∈ cellFin d (r - g * N) (r - g * N + b + 2), f (r - g * N) (y + c) ≤
      3 ^ (d * (b + 2)) * K * f (r - g * N) y

/-- The nodes of a tree lie in the root. -/
theorem IsCellTree.subset {f : ℤ → (Fin d → ℤ) → ℝ} {N B b : ℕ} {K C s : ℝ} {r : ℤ}
    {zR : Fin d → ℤ} {J : ℕ} {Tr : ℕ → Finset (Fin d → ℤ)} (h : IsCellTree f N B b K C s r zR J Tr) :
    ∀ g ≤ J, ∀ y ∈ Tr g, cube (latticePt (r - g * N) y) (r - g * N) ⊆ cube (latticePt r zR) r := by
  intro g
  induction g with
  | zero =>
    intro _ y hy
    rw [h.1, Finset.mem_singleton] at hy
    simp [hy]
  | succ g ih =>
    intro hg y hy
    obtain ⟨y', hy', hsub⟩ := h.2.2.1 g (by omega) y hy
    push_cast
    exact hsub.trans (ih (by omega) y' hy')

/-- The nodes of one generation range over a finite set. -/
private theorem finite_nodes {n r : ℤ} (h : n ≤ r) (zR : Fin d → ℤ) :
    {y : Fin d → ℤ | cube (latticePt n y) n ⊆ cube (latticePt r zR) r}.Finite := by
  have h1 : ((fun y ↦ y - fun i ↦ (3 : ℤ) ^ (r - n).toNat * zR i) ''
      {y : Fin d → ℤ | cube (latticePt n y) n ⊆ cube (latticePt r zR) r}).Finite := by
    refine (cellFin d n r).finite_toSet.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    refine Finset.mem_coe.2 (mem_cellFin.2 ((TwoLevel.two_window_grid_centre_mem_iff
      (z := latticePt r zR)).1 ?_))
    change latticePt r zR + latticePt n (y - _) ∈ _
    rw [Cells.latticePt_add_latticePt h, add_sub_cancel]
    exact hy (Cells.latticePt_mem_cube n y)
  exact h1.of_finite_image fun _ _ _ _ h ↦ sub_left_injective h

/-- **The compactness of the trees.** -/
theorem exists_infinite_tree {f : ℕ → ℤ → (Fin d → ℤ) → ℝ} {f₀ : ℤ → (Fin d → ℤ) → ℝ}
    {U : Ultrafilter ℕ} {N B b : ℕ} {K C s : ℝ} {r : ℤ} {zR : Fin d → ℤ} {J : ℕ → ℕ}
    (hJ : Tendsto J U atTop)
    (hf : ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
      Tendsto (fun i ↦ f i n y) U (𝓝 (f₀ n y)))
    (hV : ∀ (g : ℕ) (y : Fin d → ℤ), cube (latticePt (r - g * N) y) (r - g * N) ⊆ cube (latticePt r zR) r →
      cube (latticePt (r - g * N) y) (r - g * N + b + 2) ⊆ cube 0 0)
    (h : ∀ᶠ i in U, ∃ Tr, IsCellTree (f i) N B b K C s r zR (J i) Tr) :
    ∃ Tr, ∀ J, IsCellTree f₀ N B b K C s r zR J Tr := by
  classical
  have hsub (g : ℕ) (y c : Fin d → ℤ)
      (hy : cube (latticePt (r - g * N) y) (r - g * N) ⊆ cube (latticePt r zR) r)
      (hc : c ∈ cellFin d (r - g * N) (r - g * N + b + 2)) :
      cube (latticePt (r - g * N) (y + c)) (r - g * N) ⊆ cube 0 0 := by
    have h1 := cube_cell_subset (latticePt (r - g * N) y) (by lia) (mem_cellFin.1 hc)
    rw [show latticePt (r - g * N) y + latticePt (r - g * N) c = latticePt (r - g * N) (y + c) by
      ext i; simp [latticePt, mul_add]] at h1
    exact h1.trans (hV g y hy)
  choose! T hT using fun i (hi : ∃ Tr, IsCellTree (f i) N B b K C s r zR (J i) Tr) ↦ hi
  let F (g : ℕ) : Finset (Fin d → ℤ) := (finite_nodes (show r - g * N ≤ r from
    sub_le_self _ (by positivity)) zR).toFinset
  have hgJ (g : ℕ) : ∀ᶠ i in U, g + 1 ≤ J i := hJ.eventually_ge_atTop (g + 1)
  -- each generation is constant along the ultrafilter
  have hconst (g : ℕ) : ∃ S : Finset (Fin d → ℤ), ∀ᶠ i in U, T i g = S := by
    have h1 : ∀ᶠ i in U, T i g ∈ (F g).powerset := by
      filter_upwards [h, hgJ g] with i hi hg
      refine Finset.mem_powerset.2 fun y hy ↦ ?_
      exact (Set.Finite.mem_toFinset _).2 ((hT i hi).subset g (by omega) y hy)
    obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet (F g).powerset)
      (P := fun S i ↦ T i g = S)).1 (h1.mono fun i hi ↦ ⟨T i g, hi, rfl⟩)
    exact ⟨S, hS⟩
  choose Tr hTr using hconst
  refine ⟨Tr, fun J' ↦ ⟨?_, fun g _ ↦ ?_, fun g _ ↦ ?_, fun g _ y hy ↦ ?_⟩⟩
  · obtain ⟨i, hi, h0⟩ := (h.and (hTr 0)).exists
    rw [← h0, (hT i hi).1]
  · obtain ⟨i, hi, h1, h2, h3⟩ := (h.and ((hTr g).and ((hTr (g + 1)).and (hgJ g)))).exists
    rw [← h1, ← h2]
    exact (hT i hi).2.1 g h3
  · obtain ⟨i, hi, h1, h2, h3⟩ := (h.and ((hTr g).and ((hTr (g + 1)).and (hgJ g)))).exists
    rw [← h1, ← h2]
    exact (hT i hi).2.2.1 g h3
  · have hy' : cube (latticePt (r - g * N) y) (r - g * N) ⊆ cube (latticePt r zR) r := by
      obtain ⟨i, hi, h1, h3⟩ := (h.and ((hTr g).and (hgJ g))).exists
      exact (hT i hi).subset g (by omega) y (h1 ▸ hy)
    have hy0 := hf (r - g * N) y (by
      have h1 := hsub g y 0 hy' (mem_cellFin.2 (SecondOrder.so_zero_mem_cellIndex _ _))
      rwa [add_zero] at h1)
    have hz0 : Tendsto (fun i ↦ f i r zR) U (𝓝 (f₀ r zR)) := by
      refine hf r zR ?_
      have h1 := hsub 0 zR 0 (by simp) (mem_cellFin.2 (SecondOrder.so_zero_mem_cellIndex _ _))
      simpa using h1
    have hev : ∀ᶠ i in U, C⁻¹ * (3 : ℝ) ^ (s * g * N) * f i r zR ≤ f i (r - g * N) y ∧
        f i (r - g * N) y ≤ C * (3 : ℝ) ^ (s * g * N) * f i r zR ∧
        ∑ c ∈ cellFin d (r - g * N) (r - g * N + b + 2), f i (r - g * N) (y + c) ≤
          3 ^ (d * (b + 2)) * K * f i (r - g * N) y := by
      filter_upwards [h, hTr g, hgJ g] with i hi h1 h3
      exact (hT i hi).2.2.2 g (by omega) y (h1 ▸ hy)
    refine ⟨le_of_tendsto_of_tendsto (hz0.const_mul _) hy0 (hev.mono fun i hi ↦ hi.1),
      le_of_tendsto_of_tendsto hy0 (hz0.const_mul _) (hev.mono fun i hi ↦ hi.2.1),
      le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun c hc ↦ hf _ _ (hsub g y c hy' hc))
        (hy0.const_mul _) (hev.mono fun i hi ↦ hi.2.2)⟩

end ScalarMultifractal.Thin.Trees
