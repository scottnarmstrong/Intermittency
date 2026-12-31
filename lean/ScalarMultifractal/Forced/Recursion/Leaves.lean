module

public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Basic
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Forced.Recursion.Step
import ScalarMultifractal.WeightedRecursion.Averages
import ScalarMultifractal.WeightedRecursion.Recursion

/-! # The recursion over the blocks with a source (Proposition 13.6(c))

Source: `sections/14-forced.tex:245-253`. The scales, the ancestors and the condition (i) are those
of Section 5.4. On a cell `I'` of scale `l'_j` with the property `G j` the energies contract by the
factor `ρ' (1 + u_j)`, up to a source `a_j`. For `u = a = 0` the first theorem is
`WeightedRecursion.average_leaves_le`, with the additional hypothesis `3^d ρ' ≤ 1`. The second
theorem is the sum over the shifts, for any nonnegative function of the leaves. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.WeightedRecursion

namespace ScalarMultifractal.Forced

variable {d : ℕ}

open Classical in
/-- The weight `R^g` of a cell with centre `x`, `g` the number of the levels `i ∈ S` with `G i` for
the ancestor. -/
private noncomputable def levelWeight (G : ℕ → (Fin d → ℤ) → Prop) (s : ℕ → ℤ) (R : ℝ)
    (S : Finset ℕ) (x : Vec d) : ℝ :=
  R ^ {i ∈ S | G i (cellOf (s i) x)}.card

private theorem levelWeight_eq (G : ℕ → (Fin d → ℤ) → Prop) {s : ℕ → ℤ} (R : ℝ) {S : Finset ℕ}
    {x x' : Vec d}
    (h : ∀ i ∈ S, cellOf (s i) x' = cellOf (s i) x) : levelWeight G s R S x' =
      levelWeight G s R S x := by
  classical
  exact congrArg (R ^ ·) (congrArg Finset.card (Finset.filter_congr fun i hi ↦ by rw [h i hi]))

/-- The weight at the next level. -/
private theorem levelWeight_succ (G : ℕ → (Fin d → ℤ) → Prop) (s : ℕ → ℤ) (R : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (x : Vec d) :
    (G j (cellOf (s j) x) →
      levelWeight G s R (Finset.Ico 1 (j + 1)) x = R * levelWeight G s R (Finset.Ico 1 j) x) ∧
    (¬ G j (cellOf (s j) x) → levelWeight G s R (Finset.Ico 1 (j + 1)) x =
      levelWeight G s R (Finset.Ico 1 j) x) := by
  classical
  constructor <;> intro h <;>
    rw [levelWeight, levelWeight, ← Finset.insert_Ico_right_eq_Ico_add_one hj, Finset.filter_insert]
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), pow_succ']
  · rw [ite_eq_right h]

private theorem levelWeight_le (G : ℕ → (Fin d → ℤ) → Prop) (s : ℕ → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (S : Finset ℕ)
    (x : Vec d) : levelWeight G s R S x ≤ R ^ S.card := by
  classical
  exact pow_le_pow_right₀ hR (Finset.card_filter_le _ _)

/-- The recursion for the averages `W_j`: from `W_{j+1} ≤ 2(1 + u_j) W_j + e_j` with a small
source. -/
private theorem iterate_le {W u e : ℕ → ℝ} {Y A : ℝ} {n : ℕ} (hu : ∀ j, 0 ≤ u j) (hA : 0 ≤ A)
    (h1 : W 1 ≤ Y) (hY : 0 ≤ Y) (he : ∀ j ∈ Finset.Icc 1 n, e j ≤ A * (1 / 2) ^ j)
    (hW : ∀ j ∈ Finset.Icc 1 n, W (j + 1) ≤ 2 * (1 + u j) * W j + e j) :
    W (n + 1) ≤ 2 ^ n * Real.exp (∑ j ∈ Finset.Icc 1 n, u j) * (Y + A) := by
  have key (j : ℕ) (hj : j ≤ n) :
      W (j + 1) ≤ 2 ^ j * Real.exp (∑ i ∈ Finset.Icc 1 j, u i) * (Y + A * (1 - (1 / 2) ^ j)) := by
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      have hmem : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by lia, hj⟩
      have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      set E := Real.exp (∑ i ∈ Finset.Icc 1 j, u i)
      have hE : 1 ≤ E := Real.one_le_exp (Finset.sum_nonneg fun i _ ↦ hu i)
      have hB : 0 ≤ Y + A * (1 - (1 / 2) ^ j) := add_nonneg hY (mul_nonneg hA (sub_nonneg.2 hp))
      have hx := Real.add_one_le_exp (u (j + 1))
      have hx1 := Real.one_le_exp (hu (j + 1))
      have h₁ := (hW _ hmem).trans (add_le_add (mul_le_mul_of_nonneg_left (ih (by lia))
        (mul_nonneg zero_le_two (add_nonneg zero_le_one (hu _)))) (he _ hmem))
      have h₂ : 2 * (1 + u (j + 1)) * (2 ^ j * E * (Y + A * (1 - (1 / 2) ^ j))) ≤
          2 * Real.exp (u (j + 1)) * (2 ^ j * E * (Y + A * (1 - (1 / 2) ^ j))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
      have h₃ : A * (1 / 2) ^ (j + 1) ≤
          2 ^ (j + 1) * (E * Real.exp (u (j + 1))) * (A * (1 / 2) ^ (j + 1)) :=
        le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
          (one_le_mul_of_one_le_of_one_le hE hx1))
      rw [Finset.sum_Icc_succ_top (by lia), Real.exp_add]
      refine h₁.trans ((add_le_add h₂ h₃).trans_eq ?_)
      rw [pow_succ (1 / 2 : ℝ), pow_succ (2 : ℝ)]
      ring
  refine (key n le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add le_rfl (mul_le_of_le_one_right hA (sub_le_self _ (by positivity)))

/-- The points of a cell of a scale `l ≤ r` with centre `x` have the ancestor of scale `r` of
`x`. -/
private theorem cellOf_eq_centre {l r : ℤ} (hl : l ≤ r) {w : Fin d → ℤ} {x p : Vec d}
    (hx : latticePt l w = x)
    (hp : p ∈ cube x l) : cellOf r p = cellOf r x := by
  subst hx
  exact cellOf_eq_of_mem_cell hl hp

/-- Condition (i) for a cell `I'` with ancestor `x + □_{l_j}`: the cube `x + □_{l_j + 1}` lies in
the root cell, and its points have the ancestors of `x` of the scales `l'_i`, `i < j`. -/
private theorem isInterior_ancestors {n0 : ℤ} {z : Fin d → ℤ} {b Mb ι j : ℕ} {t w : Fin d → ℤ}
    {x : Vec d}
    (h : IsInterior n0 z b Mb ι j t) (hw : latticePt (outerScale n0 Mb ι j) w = x)
    (ht : latticePt (innerScale n0 b Mb ι j) t ∈ cube x (outerScale n0 Mb ι j))
    (hroot : latticePt (innerScale n0 b Mb ι j) t ∈ cube (latticePt (-n0) z) (-n0)) :
    cube x (outerScale n0 Mb ι j + 1) ⊆ cube (latticePt (-n0) z) (-n0) ∧
      ∀ p ∈ cube x (outerScale n0 Mb ι j + 1), ∀ i ∈ Finset.Ico 1 j,
        cellOf (innerScale n0 b Mb ι i) p = cellOf (innerScale n0 b Mb ι i) x := by
  have h₀ := h.subset_root hroot
  have hwt : cellOf (outerScale n0 Mb ι j) (latticePt (innerScale n0 b Mb ι j) t) = w :=
    cellOf_eq_of_mem (hw ▸ ht)
  rw [IsInterior, enclosingCell, hwt, hw] at h
  rw [hwt, hw] at h₀
  refine ⟨h₀, fun p hp i hi ↦ ?_⟩
  obtain ⟨hi1, hij⟩ := Finset.mem_Ico.1 hi
  rw [ite_eq_right (by lia)] at h
  have hx : x ∈ cube x (outerScale n0 Mb ι j + 1) := by
    have hx₀ := Cells.latticePt_mem_cube (outerScale n0 Mb ι j) w
    rw [hw] at hx₀
    exact TwoLevel.chainA_cube_subset x (by lia) hx₀
  have hle : innerScale n0 b Mb ι (j - 1) ≤ innerScale n0 b Mb ι i := by
    have := outerScale_anti n0 Mb ι (show i ≤ j - 1 by lia)
    rw [innerScale, innerScale]
    lia
  rw [cellOf_eq_centre hle rfl (h hp), cellOf_eq_centre hle rfl (h hx)]

/-- The step from the level `j` to the level `j + 1`, for scales `s_j ≤ o_j` with
`o_{j+1} ≤ s_j`. -/
private theorem average_levelWeight_le {G : ℕ → (Fin d → ℤ) → Prop} {o s : ℕ → ℤ} {k : ℤ}
    {z : Fin d → ℤ}
    (hlow : ∀ i j, i < j → o j ≤ s i) (hso : ∀ j, s j ≤ o j) (htop : ∀ j, o j ≤ k) {f : Vec d → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hint : IntegrableOn f (cube (latticePt k z) k)) {q μ a R : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hR : 1 ≤ R) {j : ℕ} (hj : 1 ≤ j)
    (hG : ∀ t w x, latticePt (o j) w = x → latticePt (s j) t ∈ cube x (o j) →
      latticePt (s j) t ∈ cube (latticePt k z) k → G j t →
      cube x (o j + 1) ⊆ cube (latticePt k z) k ∧
      (∀ p ∈ cube x (o j + 1), ∀ i ∈ Finset.Ico 1 j, cellOf (s i) p = cellOf (s i) x) ∧
      (cellAvg (cellIndex d (o (j + 1)) (s j)) fun y ↦
        volumeAverage (cube (latticePt (s j) t + latticePt (o (j + 1)) y) (o (j + 1))) f ^ q) ≤
          μ * volumeAverage (cube (latticePt (s j) t) (o j)) f ^ q + a) :
    (cellAvg (cellIndex d (o (j + 1)) k) fun y ↦
      levelWeight G s R (Finset.Ico 1 (j + 1)) (latticePt k z + latticePt (o (j + 1)) y) *
        volumeAverage (cube (latticePt k z + latticePt (o (j + 1)) y) (o (j + 1))) f ^ q) ≤
      (1 + 3 ^ d * (R * μ)) * (cellAvg (cellIndex d (o j) k) fun y ↦
        levelWeight G s R (Finset.Ico 1 j) (latticePt k z + latticePt (o j) y) *
          volumeAverage (cube (latticePt k z + latticePt (o j) y) (o j)) f ^ q) + R ^ j * a := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine average_weight_step_le (hlow j (j + 1) j.lt_succ_self) (hso j)
    (htop j) hf hint hq hμ ha hR0
    (pow_nonneg hR0 _) (fun _ ↦ pow_nonneg hR0 _) ?_
  intro x x' hx hxr ⟨i, hi⟩ ⟨v, hv, hx'⟩
  obtain ⟨w, hw⟩ : ∃ w, latticePt (o j) w = x := ⟨_, hi ▸ latticePt_cellOf_centre (htop j) z i⟩
  obtain ⟨t, ht⟩ : ∃ t, latticePt (s j) t = x' := ⟨_, by
    rw [hx', ← hw]
    exact latticePt_cellOf_centre (hso j) w v⟩
  have hx'x : x' ∈ cube x (o j) := hx' ▸ TwoLevel.two_window_grid_centre_mem_iff.2 hv
  have hsub : cube x' (s j) ⊆ cube x (o j) := by
    rw [hx']
    exact (cube_cellPartition (hso j) x).2.1 v hv
  have hchild (y : Fin d → ℤ) (hy : y ∈ cellIndex d (o (j + 1)) (s j)) :
      levelWeight G s R (Finset.Ico 1 (j + 1)) (x' + latticePt (o (j + 1)) y) =
        levelWeight G s R (Finset.Ico 1 (j + 1)) x' ∧
      levelWeight G s R (Finset.Ico 1 j) (x' + latticePt (o (j + 1)) y) =
        levelWeight G s R (Finset.Ico 1 j) x := by
    have hmem : x' + latticePt (o (j + 1)) y ∈ cube x' (s j) :=
      TwoLevel.two_window_grid_centre_mem_iff.2 hy
    have h (i : ℕ) (hi : i < j) {p : Vec d} (hp : p ∈ cube x' (s j)) :=
      cellOf_eq_centre (hlow i j hi) hw (hsub hp)
    refine ⟨levelWeight_eq G R fun i hi ↦ ?_, levelWeight_eq G R fun i hi ↦
      h i (Finset.mem_Ico.1 hi).2 hmem⟩
    rcases (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2).eq_or_lt with rfl | hij
    · exact cellOf_eq_centre le_rfl ht hmem
    · have hself := Cells.latticePt_mem_cube (s j) t
      rw [ht] at hself
      rw [h i hij hmem, h i hij hself]
  have hx's : levelWeight G s R (Finset.Ico 1 j) x' = levelWeight G s R (Finset.Ico 1 j) x :=
    levelWeight_eq G R fun i hi ↦ cellOf_eq_centre (hlow i j (Finset.mem_Ico.1 hi).2) hw hx'x
  have ht' : cellOf (s j) x' = t := by rw [← ht, gnsplit_cellOf_latticePt]
  have hsucc := levelWeight_succ G s R hj x'
  rw [ht', hx's] at hsucc
  by_cases hg : G j t
  · obtain ⟨h₁, h₂, h₃⟩ := hG t w x hw (ht ▸ hx'x) (ht ▸ hxr hx'x) hg
    rw [ht] at h₃
    refine .inr ⟨h₁, fun p hp ↦ levelWeight_eq G R fun i hi ↦ ?_, fun y hy ↦ ?_, ?_, h₃⟩
    · have hmem : x + latticePt (o j) p ∈ cube x (o j + 1) :=
        TwoLevel.two_window_grid_centre_mem_iff.2 hp
      exact h₂ _ hmem i hi
    · rw [(hchild y hy).1, hsucc.1 hg]
    · have h₄ := levelWeight_le G s hR (Finset.Ico 1 j) x
      rw [Nat.card_Ico] at h₄
      refine (mul_le_mul_of_nonneg_left h₄ hR0).trans_eq ?_
      rw [← pow_succ', Nat.sub_add_cancel hj]
  · exact .inl fun y hy ↦ by rw [(hchild y hy).1, hsucc.2 hg]

open Classical in
/-- From the cells of the last level to the leaves. -/
private theorem average_levelWeight_leaves_le {G : ℕ → (Fin d → ℤ) → Prop} {o s : ℕ → ℤ} {k n : ℤ}
    {z : Fin d → ℤ}
    (hlow : ∀ i j, i < j → o j ≤ s i) (htop : ∀ j, o j ≤ k) {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt k z) k)) {q R : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 0 ≤ R) {j : ℕ}
    (hn : n ≤ o j) {S : Finset ℕ} (hS : S = Finset.Ico 1 j) :
    (cellAvg (cellIndex d n k) fun y ↦
      R ^ {i ∈ S | G i (cellOf (s i) (latticePt k z + latticePt n y))}.card *
        volumeAverage (cube (latticePt k z + latticePt n y) n) f ^ q) ≤
      cellAvg (cellIndex d (o j) k) fun y ↦ levelWeight G s R (Finset.Ico 1 j)
        (latticePt k z + latticePt (o j) y) *
        volumeAverage (cube (latticePt k z + latticePt (o j) y) (o j)) f ^ q := by
  subst hS
  rw [cellAvg_nested hn (htop j) fun x ↦ R ^ {i ∈ Finset.Ico 1 j | G i (cellOf (s i) x)}.card *
    volumeAverage (cube x n) f ^ q]
  refine dpair_cellAvg_mono (finite_cellIndex d _ _) fun i ↦ ?_
  have h (y : cellIndex d n (o j)) :
      levelWeight G s R (Finset.Ico 1 j) (latticePt k z + latticePt (o j) i + latticePt n y) =
        levelWeight G s R (Finset.Ico 1 j) (latticePt k z + latticePt (o j) i) := by
    have hmem : latticePt k z + latticePt (o j) i + latticePt n y ∈ cube (latticePt k z +
      latticePt (o j) i) (o j) :=
      TwoLevel.two_window_grid_centre_mem_iff.2 y.2
    exact levelWeight_eq G R fun i' hi' ↦
      cellOf_eq_centre (hlow i' j (Finset.mem_Ico.1 hi').2)
        (latticePt_cellOf_centre (htop j) z i) hmem
  refine (congrArg (cellAvg _) (funext fun y ↦ congrArg (· * _) (h y))).trans_le ?_
  rw [dpair_cellAvg_const_mul (finite_cellIndex d _ _)]
  exact mul_le_mul_of_nonneg_left (cellAvg_volumeAverage_rpow_le hn hq hf _
    (hint.mono_set ((cube_cellPartition (htop j) (latticePt k z)).2.1 i.1 i.2))) (pow_nonneg hR _)

open Classical in
/-- **The recursion with a source, for one shift** (the proof of (e.fo.rec)). Let `f ≥ 0` be
integrable on the root cell `I₀`, `y_Q = ⨍_Q f`, and suppose that every cell `I'` of scale `l'_j` of
`I₀`, `1 ≤ j ≤ K - 2`, with the property `G j` satisfies the condition (i) and
`⨍_{Q ⊆ I'} y_Q^q ≤ ρ' (1 + u_j) y_{V'}^q + a_j`, where `V'` is the cube of scale `l_j` with the
centre of `I'`. Let `ρ = 3^d ρ' ≤ 1` and `a_j ρ^{-j} ≤ A 2^{-j}`. Then the average over the cells
`P` of `I₀` of a scale `n ≤ l_{K-1}` of `ρ^{-g(P)} y_P^q` is at most
`2^{K-2} e^{∑ u_j} (y_{I₀}^q + A)`. -/
theorem average_leaves_source_le {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι K : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop}
    {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y) (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0)))
    {q ρ' A : ℝ}
    {u a : ℕ → ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') (hρ1 : 3 ^ d * ρ' ≤ 1) (hK : 2 ≤ K)
    (hu : ∀ j, 0 ≤ u j) (ha : ∀ j, 0 ≤ a j) (hA : 0 ≤ A)
    (haA : ∀ j ∈ Finset.Icc 1 (K - 2), (3 ^ d * ρ')⁻¹ ^ j * a j ≤ A * (1 / 2) ^ j)
    (hG : ∀ j ∈ Finset.Icc 1 (K - 2), ∀ v,
      latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      G j v → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * (1 + u j) * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q + a j)
    {n : ℤ} (hn : n ≤ outerScale n0 (Mdep + b + 2) ι (K - 1)) :
    (cellAvg (cellIndex d n (-n0)) fun y ↦
      (3 ^ d * ρ')⁻¹ ^ {j ∈ Finset.Icc 1 (K - 2) | G j (cellOf (innerScale n0 b (Mdep + b + 2) ι j)
          (latticePt (-n0) z + latticePt n y))}.card *
        volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q) ≤
      2 ^ (K - 2) * Real.exp (∑ j ∈ Finset.Icc 1 (K - 2), u j) *
        (volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q + A) := by
  have hR1 : 1 ≤ (3 ^ d * ρ')⁻¹ := (one_le_inv₀ (by positivity)).2 hρ1
  have hRe (t : ℝ) : 3 ^ d * ((3 ^ d * ρ')⁻¹ * (ρ' * t)) = t := by field_simp
  have hlow (i j : ℕ) (h : i < j) := outerScale_le_innerScale n0 b Mdep ι h
  have hso (j : ℕ) : innerScale n0 b (Mdep + b + 2) ι j ≤ outerScale n0 (Mdep + b + 2) ι j := by
    rw [innerScale]; lia
  have htop := outerScale_le n0 (Mdep + b + 2) ι
  have hint' (j : ℕ) (t w : Fin d → ℤ) (x : Vec d)
    (hw : latticePt (outerScale n0 (Mdep + b + 2) ι j) w = x)
      (ht : latticePt (innerScale n0 b (Mdep + b + 2) ι j) t ∈ cube x
        (outerScale n0 (Mdep + b + 2) ι j))
      (hr : latticePt (innerScale n0 b (Mdep + b + 2) ι j) t ∈ cube (latticePt (-n0) z) (-n0))
      (h : IsInterior n0 z b (Mdep + b + 2) ι j t) := isInterior_ancestors h hw ht hr
  generalize (3 ^ d * ρ')⁻¹ = R at *
  generalize outerScale n0 (Mdep + b + 2) ι = o at *
  generalize innerScale n0 b (Mdep + b + 2) ι = s at *
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hy (x : Vec d) (r : ℤ) : 0 ≤ volumeAverage (cube x r) f ^ q :=
    Real.rpow_nonneg (compare_average_nonneg hf) q
  let W (j : ℕ) : ℝ := cellAvg (cellIndex d (o j) (-n0)) fun y ↦
    levelWeight G s R (Finset.Ico 1 j) (latticePt (-n0) z + latticePt (o j) y) *
      volumeAverage (cube (latticePt (-n0) z + latticePt (o j) y) (o j)) f ^ q
  have hW1 : W 1 ≤ volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q := by
    have h (x : Vec d) : levelWeight G s R (Finset.Ico 1 1) x = 1 := by
      rw [levelWeight, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, pow_zero]
    simp only [W, h, one_mul]
    exact cellAvg_volumeAverage_rpow_le (htop 1) hq hf _ hint
  have hstep (j : ℕ) (hj : j ∈ Finset.Icc 1 (K - 2)) : W (j + 1) ≤ 2 * (1 + u j) * W j +
    R ^ j * a j := by
    have h := average_levelWeight_le (G := G) hlow hso htop hf hint hq
      (mul_nonneg hρ'.le (add_nonneg zero_le_one (hu j))) (ha j) hR1 (Finset.mem_Icc.1 hj).1
      fun t w x hw ht hr hg ↦ by
        obtain ⟨h₁, h₂⟩ := hG j hj t hr hg
        obtain ⟨h₃, h₄⟩ := hint' j t w x hw ht hr h₁
        exact ⟨h₃, h₄, h₂⟩
    rw [hRe] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hu j])
      (dpair_cellAvg_nonneg (finite_cellIndex d _ _) fun y ↦
        mul_nonneg (pow_nonneg hR0 _) (hy _ _))) le_rfl)
  have hlast := iterate_le hu hA hW1 (hy _ _) haA hstep
  rw [show K - 2 + 1 = K - 1 by lia] at hlast
  refine le_trans ?_ hlast
  exact average_levelWeight_leaves_le hlow htop hf hint hq hR0 hn (by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; lia)

open Classical in
/-- **The sum over the shifts.** If for every shift `ι < M_b` the average over the leaves of
`ρ^{-g^ι(P)} Y(P)` is at most `B`, then the average of `1_{E_good}(P) Y(P)` is at most
`2 (ρ^{1-δ})^{K-2} B`. -/
theorem average_goodLeaf_source_le {M : ABKModel d} {γ q Λ ε₂ δ ρ B : ℝ} {b Mdep : ℕ} {n0 : ℤ}
    {z : Fin d → ℤ} {K : ℕ}
    {ω : ℤ → ShellField d} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 2 ≤ K) {n : ℤ} {Y : Vec d → ℝ}
    (hY : ∀ x, 0 ≤ Y x)
    (h : ∀ ι < Mdep + b + 2, (cellAvg (cellIndex d n (-n0)) fun y ↦
      ρ⁻¹ ^ goodCount M γ q Λ ε₂ b Mdep n0 z K ι (latticePt (-n0) z + latticePt n y) ω *
        Y (latticePt (-n0) z + latticePt n y)) ≤ B) :
    (cellAvg (cellIndex d n (-n0)) fun y ↦
      if IsGoodLeaf M γ q Λ ε₂ δ b Mdep n0 z K (latticePt (-n0) z + latticePt n y) ω then
        Y (latticePt (-n0) z + latticePt n y) else 0) ≤ 2 * (ρ ^ (1 - δ)) ^ (K - 2) * B := by
  have hfin := finite_cellIndex d n (-n0)
  have hm : (0 : ℝ) < (Mdep + b + 2 : ℕ) := by positivity
  set t := (ρ ^ (1 - δ)) ^ (K - 2) with ht
  have ht0 : 0 ≤ t := by positivity
  let g (ι : ℕ) (x : Vec d) : ℝ := ρ⁻¹ ^ goodCount M γ q Λ ε₂ b Mdep n0 z K ι x ω * Y x
  have hg (ι : ℕ) (x : Vec d) : 0 ≤ g ι x := mul_nonneg (by positivity) (hY x)
  -- a leaf of `E^ι_good` has a weight at least `t⁻¹`
  have hw (ι : ℕ) (x : Vec d) (hx : IsGoodForShift M γ q Λ ε₂ δ b Mdep n0 z K ι x ω)
    : Y x ≤ t * g ι x := by
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (hY x) ?_
    rw [IsGoodForShift] at hx
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, inv_pow, ← Real.rpow_natCast ρ,
      ← Real.rpow_neg hρ.le,
      ← Real.rpow_add hρ, Nat.cast_sub hK, Nat.cast_two]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith only [hx])
  have hle (x : Vec d) : (if IsGoodLeaf M γ q Λ ε₂ δ b Mdep n0 z K x ω then Y x else 0) ≤
      (∑ ι ∈ Finset.range (Mdep + b + 2), 2 * t * g ι x) / (Mdep + b + 2 : ℕ) := by
    rw [le_div_iff₀ hm]
    split_ifs with hx
    · have h₁ : ({ι ∈ Finset.range (Mdep + b + 2) | IsGoodForShift M γ q Λ ε₂ δ b Mdep n0 z K ι x
        ω}.card : ℝ) * Y x ≤
          ∑ ι ∈ Finset.range (Mdep + b + 2), t * g ι x := by
        rw [← nsmul_eq_mul]
        exact (Finset.card_nsmul_le_sum _ _ _ fun ι hι ↦ hw ι x (Finset.mem_filter.1 hι).2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ι _ _ ↦
            mul_nonneg ht0 (hg ι x))
      have h₂ := mul_le_mul_of_nonneg_right hx (hY x)
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      linarith only [h₁, h₂]
    · rw [zero_mul]
      exact Finset.sum_nonneg fun ι _ ↦ mul_nonneg (by positivity) (hg ι x)
  refine (dpair_cellAvg_mono hfin fun y ↦ hle _).trans ?_
  rw [dpair_cellAvg_finset_sum hfin, div_le_iff₀ hm]
  refine (Finset.sum_le_card_nsmul _ _ (2 * t * B) fun ι hι ↦ ?_).trans_eq ?_
  · rw [dpair_cellAvg_const_mul hfin]
    exact mul_le_mul_of_nonneg_left (h ι (Finset.mem_range.1 hι)) (by positivity)
  · rw [Finset.card_range, nsmul_eq_mul, mul_comm]

end ScalarMultifractal.Forced
