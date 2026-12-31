module

public import ScalarMultifractal.Thin.Block.Main
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Nest
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Thin.Block.Geometry
import ScalarMultifractal.Thin.Block.Selection

/-! # A good cell with enough energy (Lemma 9.9, Step 4)

Source: `sections/09-thin.tex:110`. If the exceptional leaves carry at most a quarter of the energy of
`A_* = □_{-2}` and more than half of the ancestors of each other leaf are good, then a good ancestor `A`
has the energy density `y_A ≥ y_{A_*}/16` and its enlargement `V'_A` has `y_{V'_A} ≤ 32 y_A`: the
ancestors with `y_A < y_{A_*}/16` carry less than `1/16` of the energy, and those with
`y_{V'_A} > 32 y_A` less than `1/32`, as the cubes `V'_A ⊆ A_*` of one scale overlap boundedly. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-! ### The energy density of the cells -/

section Energy

variable {ι : Type} [Fintype ι]

theorem cellEnergy_nonneg (M : ABKModel d) (S₀ : ι → Vec d) {T : Set (Vec d)} (hT : T ⊆ cube 0 0)
    (ω : ℤ → ShellField d) : 0 ≤ cellEnergy M S₀ T ω := by
  rw [cellEnergy, ← windowEnergyTensor_zero]
  exact quadForm_windowEnergyTensor_nonneg M 0 0 hT ω S₀

/-- The energy density of a cube is the average of those of its cells. -/
theorem sum_cellEnergy [NeZero d] (M : ABKModel d) (S₀ : ι → Vec d) (ω : ℤ → ShellField d) {x : Vec d}
    {n k : ℤ} (hnk : n ≤ k) (hx : cube x k ⊆ cube 0 0) :
    ∑ y ∈ cellFin d n k, cellEnergy M S₀ (cube (x + latticePt n y) n) ω =
      (cellFin d n k).card * cellEnergy M S₀ (cube x k) ω := by
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  set V : ι → Vec d → Vec d := fun a ↦ solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (S₀ a) 0 with hV
  have hE {T : Set (Vec d)} (hT : T ⊆ cube 0 0) :
      energyOn M.nu T V = sigmaBar M 0 * cellEnergy M S₀ T ω := by
    rw [hV, energyOn_solutionGrad M 0 0 hT ω S₀, windowEnergyTensor_zero, cellEnergy]
  have h := sum_energyOn_cells hnk x M.nu (G := V) fun a ↦
    (TwoLevel.memLp_slope_add_grad 0 0 (S₀ a) _).mono_measure (Measure.restrict_mono hx le_rfl)
  rw [hE hx, Finset.sum_congr rfl fun y hy ↦
    hE ((cube_cell_subset x hnk (mem_cellFin.1 hy)).trans hx), ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ hσ.ne' h

end Energy

/-! ### The ancestors of the leaves -/

/-- A lattice cube of `□_k` is a cell of `□_k`. -/
theorem mem_cellFin_of_subset {n k : ℤ} {a : Fin d → ℤ} (h : cube (latticePt n a) n ⊆ cube 0 k) :
    a ∈ cellFin d n k := by
  have h1 := h (Cells.latticePt_mem_cube n a)
  rw [← zero_add (latticePt n a)] at h1
  exact mem_cellFin.2 (TwoLevel.two_window_grid_centre_mem_iff.1 h1)

theorem cube_subset_of_mem_cellFin {n k : ℤ} (hnk : n ≤ k) {a : Fin d → ℤ} (ha : a ∈ cellFin d n k) :
    cube (latticePt n a) n ⊆ cube 0 k := by
  have := cube_cell_subset 0 hnk (mem_cellFin.1 ha)
  rwa [zero_add] at this

/-- The ancestor of scale `l` of a leaf. -/
theorem ancestor_mem {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k) {y : Fin d → ℤ}
    (hy : y ∈ cellFin d n k) : cellOf l (latticePt n y) ∈ cellFin d l k ∧
      cube (latticePt n y) n ⊆ cube (latticePt l (cellOf l (latticePt n y))) l := by
  have h1 := cube_subset_of_mem_cellFin (hnl.trans hlk) hy
  rw [← dpair_latticePt_zero (d := d) k] at h1
  obtain ⟨w, hw, hw'⟩ := Cells.exists_parent_of_mem_cubeCells hlk hnl
    (Cells.mem_cubeCells_iff_subset (h := hnl.trans hlk).2 ⟨y, rfl, h1⟩)
  have h2 := Cells.subset_of_mem_cubeCells hw'
  have h3 : cellOf l (latticePt n y) = w := cellOf_eq_of_mem (h2 (Cells.latticePt_mem_cube n y))
  have h4 := Cells.subset_of_mem_cubeCells hw
  rw [dpair_latticePt_zero] at h4
  rw [h3]
  exact ⟨mem_cellFin_of_subset h4, h2⟩

section Select

variable {Y : Vec d → ℤ → ℝ}

open Classical in
/-- The energy of the leaves whose ancestor of scale `l` has a property. -/
private theorem sum_leaves_le (h0 : ∀ x l, cube x l ⊆ cube 0 0 → 0 ≤ Y x l)
    (hs : ∀ x n k, n ≤ k → cube x k ⊆ cube 0 0 →
      ∑ y ∈ cellFin d n k, Y (x + latticePt n y) n = (cellFin d n k).card * Y x k)
    {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k) (hk : cube (0 : Vec d) k ⊆ cube 0 0)
    (p : (Fin d → ℤ) → Prop) :
    ∑ y ∈ (cellFin d n k).filter fun y ↦ p (cellOf l (latticePt n y)), Y (latticePt n y) n ≤
      (cellFin d n l).card * ∑ a ∈ (cellFin d l k).filter p, Y (latticePt l a) l := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (cellFin d l k).filter p)
    (g := fun y ↦ cellOf l (latticePt n y)) fun y hy ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha' := cube_subset_of_mem_cellFin hlk (Finset.mem_filter.1 ha).1
    rw [← hs _ n l hnl (ha'.trans hk)]
    let v : Fin d → ℤ := fun i ↦ (3 : ℤ) ^ (l - n).toNat * a i
    have hv (c : Fin d → ℤ) : latticePt l a + latticePt n c = latticePt n (v + c) :=
      Cells.latticePt_add_latticePt hnl a c
    have hinj : Set.InjOn (fun y ↦ y - v) (((cellFin d n k).filter fun y ↦
        p (cellOf l (latticePt n y))).filter fun y ↦ cellOf l (latticePt n y) = a : Finset _) :=
      fun _ _ _ _ h ↦ sub_left_injective h
    rw [show ∑ y ∈ ((cellFin d n k).filter fun y ↦ p (cellOf l (latticePt n y))).filter
        (fun y ↦ cellOf l (latticePt n y) = a), Y (latticePt n y) n =
        ∑ c ∈ (((cellFin d n k).filter fun y ↦ p (cellOf l (latticePt n y))).filter fun y ↦
          cellOf l (latticePt n y) = a).image fun y ↦ y - v, Y (latticePt l a + latticePt n c) n by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hv, add_sub_cancel]]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c hc _ ↦
      h0 _ _ ((cube_cell_subset _ hnl (mem_cellFin.1 hc)).trans (ha'.trans hk))
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hy, hya⟩ := Finset.mem_filter.1 hy
    have h1 := (ancestor_mem hnl hlk (Finset.mem_filter.1 hy).1).2 (Cells.latticePt_mem_cube n y)
    rw [hya] at h1
    refine mem_cellFin.2 (TwoLevel.two_window_grid_centre_mem_iff (z := latticePt l a).1 ?_)
    change latticePt l a + latticePt n (y - v) ∈ _
    rwa [hv, add_sub_cancel]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨(ancestor_mem hnl hlk h1).1, h2⟩

open Classical in
/-- The mean energy density of the enlarged cells in `□_k`. -/
private theorem sum_enlarged_le (h0 : ∀ x l, cube x l ⊆ cube 0 0 → 0 ≤ Y x l)
    (hs : ∀ x n k, n ≤ k → cube x k ⊆ cube 0 0 →
      ∑ y ∈ cellFin d n k, Y (x + latticePt n y) n = (cellFin d n k).card * Y x k)
    {l k : ℤ} (j : ℕ) (hlk : l ≤ k) (hk : cube (0 : Vec d) k ⊆ cube 0 0) :
    ∑ a ∈ (cellFin d l k).filter fun a ↦ cube (latticePt l a) (l + j) ⊆ cube 0 k,
      Y (latticePt l a) (l + j) ≤ (cellFin d l k).card * Y 0 k := by
  have hc : (0 : ℝ) < (cellFin d l (l + j)).card := Nat.cast_pos.2 (card_cellFin_pos d (by lia))
  refine le_of_mul_le_mul_left ?_ hc
  rw [Finset.mul_sum]
  calc _ = ∑ a ∈ (cellFin d l k).filter fun a ↦ cube (latticePt l a) (l + j) ⊆ cube 0 k,
        ∑ c ∈ cellFin d l (l + j), Y (latticePt l (a + c)) l := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← hs _ l (l + j) (by lia) ((Finset.mem_filter.1 ha).2.trans hk)]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [show latticePt l a + latticePt l c =
          latticePt l (a + c) by ext i; simp [latticePt, mul_add]]
    _ = ∑ c ∈ cellFin d l (l + j), ∑ a ∈ (cellFin d l k).filter fun a ↦
        cube (latticePt l a) (l + j) ⊆ cube 0 k, Y (latticePt l (a + c)) l := Finset.sum_comm
    _ ≤ ∑ _c ∈ cellFin d l (l + j), (cellFin d l k).card * Y 0 k := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        rw [← hs 0 l k hlk hk, ← Finset.sum_image (f := fun a ↦ Y (latticePt l a) l)
          (g := fun a ↦ a + c) fun _ _ _ _ h ↦ add_left_injective c h]
        simp only [zero_add]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a ha _ ↦
          h0 _ _ ((cube_subset_of_mem_cellFin hlk ha).trans hk)
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        refine mem_cellFin_of_subset (Set.Subset.trans ?_ (Finset.mem_filter.1 ha').2)
        have h1 := cube_cell_subset (latticePt l a) (by lia : l ≤ l + j) (mem_cellFin.1 hc)
        rwa [show latticePt l a + latticePt l c = latticePt l (a + c) by
          ext i; simp [latticePt, mul_add]] at h1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- **The selection of a good cell.** -/
theorem exists_good_cell (h0 : ∀ x l, cube x l ⊆ cube 0 0 → 0 ≤ Y x l)
    (hs : ∀ x n k, n ≤ k → cube x k ⊆ cube 0 0 →
      ∑ y ∈ cellFin d n k, Y (x + latticePt n y) n = (cellFin d n k).card * Y x k)
    {n k : ℤ} (hk : cube (0 : Vec d) k ⊆ cube 0 0) (hY : 0 < Y 0 k) {T : ℕ} (hT : 0 < T)
    {L : Fin T → ℤ} (hnL : ∀ i, n ≤ L i) (hLk : ∀ i, L i ≤ k) (j : ℕ)
    (Good : Fin T → (Fin d → ℤ) → Prop) (Bad : (Fin d → ℤ) → Prop)
    (hBad : ∑ y ∈ (cellFin d n k).filter Bad, Y (latticePt n y) n ≤ (cellFin d n k).card * Y 0 k / 4)
    (hV : ∀ y ∈ cellFin d n k, ¬Bad y → ∀ i,
      cube (latticePt (L i) (cellOf (L i) (latticePt n y))) (L i + j) ⊆ cube 0 k)
    (hG : ∀ y ∈ cellFin d n k, ¬Bad y → 2 * (Finset.univ.filter fun i ↦ ¬Good i y).card < T) :
    ∃ i, ∃ y ∈ cellFin d n k, ¬Bad y ∧ Good i y ∧
      Y 0 k / 16 ≤ Y (latticePt (L i) (cellOf (L i) (latticePt n y))) (L i) ∧
      Y (latticePt (L i) (cellOf (L i) (latticePt n y))) (L i + j) ≤
        32 * Y (latticePt (L i) (cellOf (L i) (latticePt n y))) (L i) := by
  by_contra! hcon
  have hnk : n ≤ k := (hnL ⟨0, hT⟩).trans (hLk _)
  have hN : (0 : ℝ) < (cellFin d n k).card := Nat.cast_pos.2 (card_cellFin_pos d hnk)
  set N : ℝ := ((cellFin d n k).card : ℝ) with hNdef
  let g (y : Fin d → ℤ) : ℝ := Y (latticePt n y) n
  have hg (y) (hy : y ∈ cellFin d n k) : 0 ≤ g y := h0 _ _ ((cube_subset_of_mem_cellFin hnk hy).trans hk)
  let S := (cellFin d n k).filter fun y ↦ ¬Bad y
  have hS : 3 / 4 * (N * Y 0 k) ≤ ∑ y ∈ S, g y := by
    have h1 := Finset.sum_filter_add_sum_filter_not (cellFin d n k) Bad g
    have h2 := hs 0 n k hnk hk
    simp only [zero_add] at h2
    change _ + ∑ y ∈ S, g y = _ at h1
    change ∑ y ∈ cellFin d n k, g y = _ at h2
    linarith only [h1, h2, hBad]
  -- one scale
  have hi (i : Fin T) : ∑ y ∈ S.filter (Good i), g y ≤ 3 / 32 * (N * Y 0 k) := by
    set l := L i
    let p₁ (a : Fin d → ℤ) : Prop := Y (latticePt l a) l < Y 0 k / 16
    obtain ⟨p₂, hp₂⟩ : ∃ p : (Fin d → ℤ) → Prop, ∀ a, p a ↔
        (cube (latticePt l a) (l + j) ⊆ cube 0 k ∧
          32 * Y (latticePt l a) l < Y (latticePt l a) (l + j)) := ⟨_, fun _ ↦ Iff.rfl⟩
    have hsub : S.filter (Good i) ⊆ ((cellFin d n k).filter fun y ↦ p₁ (cellOf l (latticePt n y))) ∪
        (cellFin d n k).filter fun y ↦ p₂ (cellOf l (latticePt n y)) := by
      intro y hy
      obtain ⟨hy, hyG⟩ := Finset.mem_filter.1 hy
      obtain ⟨hy, hyB⟩ := Finset.mem_filter.1 hy
      by_cases h1 : p₁ (cellOf l (latticePt n y))
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, (hp₂ _).2 ⟨hV y hy hyB i,
          hcon i y hy hyB hyG (not_lt.1 h1)⟩⟩)
    have hm : (0 : ℝ) < (cellFin d l k).card := Nat.cast_pos.2 (card_cellFin_pos d (hLk i))
    have hn : (0 : ℝ) < (cellFin d n l).card := Nat.cast_pos.2 (card_cellFin_pos d (hnL i))
    have hNm : N = (cellFin d n l).card * (cellFin d l k).card := by
      rw [hNdef, card_cellFin d hnk, card_cellFin d (hnL i), card_cellFin d (hLk i), ← Nat.cast_mul,
        ← pow_add, ← mul_add]
      congr 3
      have := hnL i; have := hLk i; lia
    have h₁ : ∑ a ∈ (cellFin d l k).filter p₁, Y (latticePt l a) l ≤
        (cellFin d l k).card * (Y 0 k / 16) := by
      refine (Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.1 ha).2.le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) (by positivity)
    have h₂ : ∑ a ∈ (cellFin d l k).filter p₂, Y (latticePt l a) l ≤
        (cellFin d l k).card * Y 0 k / 32 := by
      rw [le_div_iff₀ (by norm_num), Finset.sum_mul]
      refine (Finset.sum_le_sum fun a ha ↦ (mul_comm _ _).trans_le
        ((hp₂ a).1 (Finset.mem_filter.1 ha).2).2.le).trans (le_trans ?_ (sum_enlarged_le h0 hs j (hLk i) hk))
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a ha _ ↦
        h0 _ _ ((Finset.mem_filter.1 ha).2.trans hk)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨h1, ((hp₂ a).1 h2).1⟩
    have h₃ : ∑ y ∈ S.filter (Good i), g y ≤
        ∑ y ∈ (cellFin d n k).filter (fun y ↦ p₁ (cellOf l (latticePt n y))), g y +
          ∑ y ∈ (cellFin d n k).filter (fun y ↦ p₂ (cellOf l (latticePt n y))), g y := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ ↦ ?_).trans ?_
      · exact (Finset.mem_union.1 hy).elim (fun h ↦ hg y (Finset.mem_filter.1 h).1)
          fun h ↦ hg y (Finset.mem_filter.1 h).1
      · rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy ↦
          hg y (Finset.mem_filter.1 (Finset.mem_inter.1 hy).1).1)
    have h₄ := (sum_leaves_le h0 hs (hnL i) (hLk i) hk p₁).trans (mul_le_mul_of_nonneg_left h₁ hn.le)
    have h₅ := (sum_leaves_le h0 hs (hnL i) (hLk i) hk p₂).trans (mul_le_mul_of_nonneg_left h₂ hn.le)
    rw [hNm]
    linarith only [h₃, h₄, h₅]
  -- the sum over the scales
  have h1 : ∑ i, ∑ y ∈ S.filter (Good i), g y =
      ∑ y ∈ S, ((Finset.univ.filter fun i ↦ Good i y).card : ℝ) * g y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (T : ℝ) / 2 * ∑ y ∈ S, g y ≤
      ∑ y ∈ S, ((Finset.univ.filter fun i ↦ Good i y).card : ℝ) * g y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    obtain ⟨hy, hyB⟩ := Finset.mem_filter.1 hy
    refine mul_le_mul_of_nonneg_right ?_ (hg y hy)
    have h3 := hG y hy hyB
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      fun i ↦ Good i y
    rw [Finset.card_univ, Fintype.card_fin] at h4
    have h5 : (T : ℝ) ≤ 2 * (Finset.univ.filter fun i ↦ Good i y).card := by exact_mod_cast (by omega)
    linarith only [h5]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin T))) ↦ hi i
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h4 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ T / 2)
  have h5 : 0 < T * (N * Y 0 k) := by positivity
  linarith only [h2, h3, h4, h5]

end Select

end ScalarMultifractal.Thin.Trees
