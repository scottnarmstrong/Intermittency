module

public import ScalarMultifractal.Thin.Trees.Infinite
import IntermittentField.Zero.Dissipation.Sandwich
import ScalarMultifractal.Cells.Family

/-! # The trees of Lemma 9.9 for a measure (Lemma 9.9)

Source: `sections/09-thin.tex:88-104`. An infinite tree in the array of the densities `f` of a measure
`ν` on the lattice cells is a tree of the statement of Lemma 9.9 for `ν`, if the faces of the cells are
`ν`-null: `ν(P) = |P| f(P)`, and an enlarged cube has at most the mass of its cells. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The conclusion of Lemma 9.9 for the measure `ν`, the exponent `x` and the rate `Jx`. -/
@[expose] def HasTree (d : ℕ) [NeZero d] (γ v0 : ℝ) (ν : Measure (Vec d)) (x Jx : ℝ) : Prop :=
  ∃ (Mb B b : ℕ) (K Ctr : ℝ), 1 ≤ Mb ∧ 1 ≤ B ∧ 1 ≤ K ∧ 1 ≤ Ctr ∧
    (d : ℝ) - γ * (Jx + 2 * v0) ≤ Real.log B / (Mb * Real.log 3) ∧
    ∃ (r : ℤ) (zR : Fin d → ℤ) (Tr : ℕ → Finset (Fin d → ℤ)),
      closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧ 0 < ν (cube (latticePt r zR) r) ∧
      Tr 0 = {zR} ∧
      (∀ (g : ℕ), ∀ y ∈ Tr g, cube (latticePt (r - g * Mb) y) (r - g * Mb) ⊆
        cube (latticePt r zR) r) ∧
      (∀ (g : ℕ), ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
        cube (latticePt (r - (g + 1) * Mb) y') (r - (g + 1) * Mb) ⊆
          cube (latticePt (r - g * Mb) y) (r - g * Mb)}.ncard = B) ∧
      (∀ (g : ℕ), ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
        cube (latticePt (r - (g + 1) * Mb) y') (r - (g + 1) * Mb) ⊆
          cube (latticePt (r - g * Mb) y) (r - g * Mb)) ∧
      ∀ (g : ℕ), ∀ y ∈ Tr g,
        ENNReal.ofReal (Ctr⁻¹ * (3 : ℝ) ^ (-(((d : ℝ) - γ * x) * g * Mb))) *
            ν (cube (latticePt r zR) r) ≤ ν (cube (latticePt (r - g * Mb) y) (r - g * Mb)) ∧
        ν (cube (latticePt (r - g * Mb) y) (r - g * Mb)) ≤
          ENNReal.ofReal (Ctr * (3 : ℝ) ^ (-(((d : ℝ) - γ * x) * g * Mb))) *
            ν (cube (latticePt r zR) r) ∧
        ν (cube (latticePt (r - g * Mb) y) (r - g * Mb + b + 2)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (d * (b + 2)) * K) *
            ν (cube (latticePt (r - g * Mb) y) (r - g * Mb))

/-- An enlarged cube has at most the mass of its cells. -/
private theorem measure_enlarged_le {ν : Measure (Vec d)}
    (hν : ∀ (n : ℤ) (y : Fin d → ℤ), ν (frontier (cube (latticePt n y) n)) = 0) {n m : ℤ} (h : n ≤ m)
    (y : Fin d → ℤ) :
    ν (cube (latticePt n y) m) ≤ ∑ c ∈ cellFin d n m, ν (cube (latticePt n (y + c)) n) := by
  have e (c : Fin d → ℤ) : latticePt n y + latticePt n c = latticePt n (y + c) := by
    ext i; simp [latticePt, mul_add]
  have h1 : cube (latticePt n y) m ⊆ (⋃ c ∈ dpairIdx d m n, dpairQ (latticePt n y) n c) ∪
      ⋃ c ∈ dpairIdx d m n, frontier (dpairQ (latticePt n y) n c) := fun p hp ↦ by
    by_cases hU : p ∈ ⋃ c ∈ dpairIdx d m n, dpairQ (latticePt n y) n c
    · exact Or.inl hU
    · exact Or.inr (zdiss_sdiff_subset_frontier (latticePt n y) h ⟨hp, hU⟩)
  have h2 : ν (⋃ c ∈ dpairIdx d m n, frontier (dpairQ (latticePt n y) n c)) = 0 :=
    (measure_biUnion_null_iff (dpairIdx d m n).countable_toSet).2 fun c _ ↦ by
      change ν (frontier (cube (latticePt n y + latticePt n c) n)) = 0
      rw [e]
      exact hν n _
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [h2, add_zero]
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr (Finset.ext fun c ↦ by rw [mem_dpairIdx, mem_cellFin]) fun c _ ↦ ?_
  change ν (cube (latticePt n y + latticePt n c) n) = _
  rw [e]

/-- **From the array to the measure.** -/
theorem hasTree_of_isCellTree [NeZero d] {ν : Measure (Vec d)} {f : ℤ → (Fin d → ℤ) → ℝ}
    (hf : ∀ n y, ν (cube (latticePt n y) n) = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d * f n y))
    (hf0 : ∀ n y, 0 ≤ f n y)
    (hν : ∀ (n : ℤ) (y : Fin d → ℤ), ν (frontier (cube (latticePt n y) n)) = 0)
    {γ v0 x Jx K C : ℝ} {N B b : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hdim : (d : ℝ) - γ * (Jx + 2 * v0) ≤ Real.log B / (N * Real.log 3)) {r : ℤ} {zR : Fin d → ℤ}
    (hR : closure (cube (latticePt r zR) r) ⊆ cube 0 (-2)) (hpos : 0 < f r zR)
    (h : ∃ Tr, ∀ J, IsCellTree f N B b K C (γ * x) r zR J Tr) : HasTree d γ v0 ν x Jx := by
  obtain ⟨Tr, h⟩ := h
  refine ⟨N, B, b, K, C, hN, hB, hK, hC, hdim, r, zR, Tr, hR, ?_, (h 0).1,
    fun g y hy ↦ (h g).subset g le_rfl y hy, fun g ↦ (h (g + 1)).2.1 g g.lt_succ_self,
    fun g ↦ (h (g + 1)).2.2.1 g g.lt_succ_self, fun g y hy ↦ ?_⟩
  · rw [hf]
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨h1, h2, h3⟩ := (h g).2.2.2 g le_rfl y hy
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set n : ℤ := r - g * N with hn
  set ρ : ℝ := (3 : ℝ) ^ (-((d : ℝ) * g * N)) with hρ
  have hvol : ((3 : ℝ) ^ n) ^ d = ((3 : ℝ) ^ r) ^ d * ρ := by
    rw [hρ, ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_intCast,
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hn]
    push_cast
    ring
  have hexp : (3 : ℝ) ^ (-(((d : ℝ) - γ * x) * g * N)) = ρ * (3 : ℝ) ^ (γ * x * g * N) := by
    rw [hρ, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have ha : 0 < ((3 : ℝ) ^ r) ^ d * ρ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hf, hf, ← ENNReal.ofReal_mul (by positivity), hvol, hexp]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left h1 ha.le
    linarith only [this]
  · rw [hf, hf, ← ENNReal.ofReal_mul (by positivity), hvol, hexp]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left h2 ha.le
    linarith only [this]
  · refine (measure_enlarged_le hν (by lia) y).trans ?_
    simp only [hf]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ mul_nonneg (by positivity) (hf0 _ _),
      ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((3 : ℝ) ^ n) ^ d)
    linarith only [this]

end ScalarMultifractal.Thin.Trees
