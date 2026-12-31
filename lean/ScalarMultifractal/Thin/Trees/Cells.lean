module

public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Thin.Trees.Dimension
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Trees.Local

/-! # The cells of a tree at an arbitrary scale (Lemma 9.11, (b) and (c))

Source: `sections/09-thin.tex:130`. For `N` large let `g` be the generation with
`r - gM ≥ -N > r - (g+1)M`. Between each cell of `𝒯_g` and one of its children there is a cell of scale
`-N`. These are `B^g ≥ a 3^{sN}` distinct cells of `A_*`, `s = log B/(M log 3)`, and their masses are
comparable to `3^{-αN}`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The generation `g` has `B^g` cells. -/
theorem card_tree {r : ℤ} {M B : ℕ} {zR : Fin d → ℤ} {Tr : ℕ → Finset (Fin d → ℤ)} (h0 : Tr 0 = {zR})
    (hchild : ∀ g : ℕ, ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
        cube (latticePt (r - g * M) y) (r - g * M)}.ncard = B)
    (hpar : ∀ g : ℕ, ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆ cube (latticePt (r - g * M) y) (r - g * M))
    (g : ℕ) : (Tr g).card = B ^ g := by
  induction g with
  | zero => simp [h0]
  | succ g ih =>
    obtain ⟨e, -⟩ := exists_children g (hchild g) (hpar g)
    have h := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, ih] at h
    rw [← h, pow_succ]

/-- **The cells of scale `-N` selected by a tree.** -/
theorem exists_selected_cells {μ : Measure (Vec d)} {r : ℤ} {M B b : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B)
    {zR : Fin d → ℤ} {Tr : ℕ → Finset (Fin d → ℤ)} (h0 : Tr 0 = {zR})
    (hR : closure (cube (latticePt r zR) r) ⊆ cube 0 (-2))
    (hnode : ∀ g : ℕ, ∀ y ∈ Tr g, cube (latticePt (r - g * M) y) (r - g * M) ⊆ cube (latticePt r zR) r)
    (hchild : ∀ g : ℕ, ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
        cube (latticePt (r - g * M) y) (r - g * M)}.ncard = B)
    (hpar : ∀ g : ℕ, ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆ cube (latticePt (r - g * M) y) (r - g * M))
    {α c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ g : ℕ, ∀ y ∈ Tr g, ENNReal.ofReal (c * ((3 : ℝ) ^ (r - g * M)) ^ α) ≤
      μ (cube (latticePt (r - g * M) y) (r - g * M)))
    (hup : ∀ g : ℕ, ∀ y ∈ Tr g, μ (cube (latticePt (r - g * M) y) (r - g * M + b + 2)) ≤
      ENNReal.ofReal (C * ((3 : ℝ) ^ (r - g * M)) ^ α)) :
    ∃ a c₁ C₁ : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∃ F ⊆ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
        a * (3 : ℝ) ^ (Real.log B / (M * Real.log 3) * ((N : ℝ) + 2)) ≤ F.card ∧
        ∀ Q ∈ F, ENNReal.ofReal (c₁ * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) ≤ μ Q ∧
          μ Q ≤ ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-(α * ((N : ℝ) + 2)))) := by
  classical
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨hs0, hBs⟩ := branching_exponent hM hB
  set s := Real.log B / (M * Real.log 3) with hs
  refine ⟨3 ^ ((r - M : ℝ) * s), c * (3 ^ (M * |α|))⁻¹, C * 3 ^ (M * |α|), by positivity, by positivity,
    by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (-r).toNat] with N hN
  have hρ (β : ℝ) : ((3 : ℝ) ^ (-((N : ℤ) + 2))) ^ β = 3 ^ (-(β * ((N : ℝ) + 2))) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hρ0 : (0 : ℝ) < 3 ^ (-((N : ℤ) + 2)) := by positivity
  obtain ⟨g, h1, h2⟩ := exists_generation r hM hρ0 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have h1' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h1
  have h2' := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h2
  have h3 := zpow_generation r M g
  have hM1 : (1 : ℝ) ≤ 3 ^ M := one_le_pow₀ (by norm_num)
  have hcast : r - ((g + 1 : ℕ) : ℤ) * M = r - ((g : ℤ) + 1) * M := by push_cast; rfl
  rw [hcast] at h1 h1' h3
  have key : ∀ y : {y // y ∈ Tr g}, ∃ w : Fin d → ℤ,
      cube (latticePt (-((N : ℤ) + 2)) w) (-((N : ℤ) + 2)) ⊆ cube (latticePt (r - g * M) y.1) (r - g * M) ∧
      ENNReal.ofReal (c * ((3 : ℝ) ^ (r - (g + 1 : ℤ) * M)) ^ α) ≤
        μ (cube (latticePt (-((N : ℤ) + 2)) w) (-((N : ℤ) + 2))) := by
    rintro ⟨y, hy⟩
    obtain ⟨y', hy', hsub⟩ : {y' | y' ∈ Tr (g + 1) ∧
        cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
          cube (latticePt (r - g * M) y) (r - g * M)}.Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      rw [hchild g y hy]
      omega
    obtain ⟨w, hw, hw'⟩ := Cells.exists_parent_of_mem_cubeCells h2' h1'.le
      (Cells.mem_cubeCells_iff_subset (h := h1'.le.trans h2').2 ⟨y', rfl, hsub⟩)
    refine ⟨w, Cells.subset_of_mem_cubeCells hw, ?_⟩
    have h4 := hlow (g + 1) y' hy'
    rw [hcast] at h4
    exact h4.trans (measure_mono (Cells.subset_of_mem_cubeCells hw'))
  choose w hw hw' using key
  refine ⟨Finset.univ.image fun y ↦ cube (latticePt (-((N : ℤ) + 2)) (w y)) (-((N : ℤ) + 2)), ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
    refine Cells.mem_cubeCells_iff_subset.2 ⟨w y, rfl, ?_⟩
    rw [show latticePt (-2) (0 : Fin d → ℤ) = 0 by ext; simp [latticePt]]
    exact (hw y).trans ((hnode g y.1 y.2).trans (subset_closure.trans hR))
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe, card_tree h0 hchild hpar]
    · have h4 : (3 : ℝ) ^ (s * ((N : ℝ) + 2)) ≤ ((3 : ℝ) ^ (r - (g + 1 : ℤ) * M)) ^ (-s) := by
        have h5 := Real.rpow_le_rpow_of_nonpos (by positivity) h1.le (neg_nonpos.2 hs0)
        rwa [hρ, neg_mul, neg_neg] at h5
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      push_cast
      rw [← hBs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    · intro y y' hyy
      have h4 : cube (latticePt (-((N : ℤ) + 2)) (w y)) (-((N : ℤ) + 2)) =
        cube (latticePt (-((N : ℤ) + 2)) (w y')) (-((N : ℤ) + 2)) := hyy
      exact Subtype.ext (parent_unique (hw y) (h4 ▸ hw y'))
  · intro Q hQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
    constructor
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hw' y)
      rw [mul_assoc, ← hρ]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [inv_mul_le_iff₀ (by positivity)]
      exact rpow_le_of_ratio hρ0 (by positivity) (h2.trans_eq h3) (h1.le.trans (le_mul_of_one_le_left hρ0.le hM1))
    · refine (measure_mono ((hw y).trans ?_)).trans ((hup g y.1 y.2).trans (ENNReal.ofReal_le_ofReal ?_))
      · exact TwoLevel.chainA_cube_subset _ (by omega)
      · rw [mul_assoc, ← hρ]
        refine mul_le_mul_of_nonneg_left (rpow_le_of_ratio (by positivity) hρ0 (h3.trans_le ?_) ?_) hC.le
        · gcongr
        · exact h2.trans (le_mul_of_one_le_left (by positivity) hM1)

end ScalarMultifractal.Thin.Trees
