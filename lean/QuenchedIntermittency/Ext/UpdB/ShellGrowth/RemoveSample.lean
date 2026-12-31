module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
public import QuenchedIntermittency.Separation.Background.Errors.Read
public import AnomalousScaling.Exports.CutoffP3
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Separation.Background.Errors.Meas
import QuenchedIntermittency.Separation.General.Locality

/-! # The sample without the noise near the active cubes

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
The shell `k` is `3^{γk} 𝐣(3^{-k}·)`, where `𝐣 = bumpShell A amp (η k)` is made of its own noise `η k`. For a
finite set `I` of scales, `removedSample γ A amp I η` is made of the same noise without the points in the
boxes `[-2,2)^d` (in the units of the scale) at the scales `k ∈ I`.

* It does not read the noise in these boxes (`removedSample_congr`).
* The shell `k` changes only at points `x` with `|x|_∞ < 3·3^k`, and does not change if its box holds
  no points.
* So the variable `Y_i` of Lemma 10.1 sees the removal only through the shell `i - D_*`, and `Y_i` is the
  same for both samples when the box at this scale is empty (`qibY_removedSample`). -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel QuenchedIntermittency.Separation

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The noises without the points in the boxes `[-2,2)^d` at the scales `k ∈ I`. -/
@[expose] noncomputable def removeBoxes (I : Finset ℤ) (η : ℤ → ShotConfig d) : ℤ → ShotConfig d :=
  fun k ↦ if k ∈ I then removeBox (η k) else η k

/-- The sequence of the shells `3^{γk} 𝐣_k(3^{-k}·)` made of the noises `η k`. -/
@[expose] noncomputable def noiseSample (γ A amp : ℝ) (η : ℤ → ShotConfig d) : ℤ → ShellField d :=
  fun k ↦ ShellField.triadicScale γ k (bumpShell A amp (η k))

/-- The sample without the noise in the boxes `3^k [-2,2)^d`, `k ∈ I`. -/
@[expose] noncomputable def removedSample (γ A amp : ℝ) (I : Finset ℤ) (η : ℤ → ShotConfig d) :
    ℤ → ShellField d :=
  noiseSample γ A amp (removeBoxes I η)

theorem removedSample_of_notMem (γ A amp : ℝ) {I : Finset ℤ} {k : ℤ} (hk : k ∉ I)
    (η : ℤ → ShotConfig d) : removedSample γ A amp I η k = noiseSample γ A amp η k := by
  simp only [removedSample, noiseSample, removeBoxes, ite_eq_right hk]

/-! ## What the removed sample reads -/

/-- The shot field after a removal does not depend on the noise in the removed cells. -/
theorem shotField_removeCells_congr {S : Set (Fin 2 × (Fin d → ℤ))} {η η' : ShotConfig d}
    (h : ∀ c ∉ S, η c = η' c) : shotField (removeCells S η) = shotField (removeCells S η') := by
  refine Subtype.ext (funext fun y ↦ funext fun s ↦ funext fun a ↦ funext fun b ↦ ?_)
  refine finsum_congr fun c ↦ ?_
  by_cases hc : c ∈ S
  · simp only [removeCells_fst_of_mem hc, Finset.range_zero, Finset.sum_empty]
  · simp only [removeCells_of_notMem hc, h c hc]

/-- The removed sample does not depend on the noise in the boxes. -/
theorem removedSample_congr (γ A amp : ℝ) (I : Finset ℤ) {η η' : ℤ → ShotConfig d}
    (h : ∀ k c, (k ∈ I → c ∉ boxCells d) → η k c = η' k c) :
    removedSample γ A amp I η = removedSample γ A amp I η' := by
  funext k
  by_cases hk : k ∈ I
  · simp only [removedSample, noiseSample, removeBoxes, ite_eq_left hk, bumpShell, removeBox]
    rw [shotField_removeCells_congr fun c hc ↦ h k c fun _ ↦ hc]
  · have : η k = η' k := funext fun c ↦ h k c fun hk' ↦ absurd hk' hk
    simp only [removedSample_of_notMem _ _ _ hk, noiseSample, this]

/-- Nothing is removed from an empty box. -/
theorem removeBox_eq_self {η : ShotConfig d} (h : ∀ c ∈ boxCells d, (η c).1 = 0) :
    removeBox η = η := by
  funext c
  by_cases hc : c ∈ boxCells d
  · simp only [removeBox, removeCells, Finset.mem_coe, hc, ite_true]
    exact Prod.ext (h c hc).symm rfl
  · exact removeCells_of_notMem hc η

/-! ## Where the removal is seen -/

/-- A marked point in a cell of the box has `|x|_∞ ≤ 2`. -/
private theorem norm_cellPoint_le {c : Fin 2 × (Fin d → ℤ)} (hc : c ∈ boxCells d)
    (y : (Fin d → ℝ) × Mat d) : ‖(cellPoint c y).2.1‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i ↦ ?_
  have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hc).2 i)
  rw [← floor_cellPoint c y i] at h
  have h1 : (-2 : ℝ) ≤ (cellPoint c y).2.1 i := by exact_mod_cast Int.le_floor.1 h.1
  have h2 : (cellPoint c y).2.1 i < 2 := by exact_mod_cast Int.floor_lt.1 h.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨h1, h2.le⟩

/-- The removal of the box does not change the shell at the points with `|x|_∞ ≥ 3`. -/
theorem bumpShell_removeBox (A amp : ℝ) (η : ShotConfig d) {x : Vec d} (hx : 3 ≤ ‖x‖) :
    bumpShell A amp (removeBox η) x = bumpShell A amp η x := by
  refine clipShell_congr A amp fun y hy ↦ funext fun s ↦ funext fun a ↦ funext fun b ↦ ?_
  refine finsum_congr fun c ↦ ?_
  by_cases hc : c ∈ boxCells d
  · have h0 (u : (Fin d → ℝ) × Mat d) : shotEntry (y, s, a, b) (cellPoint c u) = 0 := by
      refine shotEntry_eq_zero ?_
      have h1 := norm_cellPoint_le hc u
      have h2 := ShellField.norm_vec_le_vecNorm (x - y)
      have h3 := ShellField.norm_vec_le_vecNorm (y - (cellPoint c u).2.1)
      have h4 := norm_sub_norm_le x y
      have h5 := norm_sub_norm_le y (cellPoint c u).2.1
      change 1 / 10 ≤ vecNorm (y - (cellPoint c u).2.1)
      linarith only [h1, h2, h3, h4, h5, hx, hy]
    simp only [h0, Finset.sum_const_zero]
  · have h : removeCells (boxCells d : Set (Fin 2 × (Fin d → ℤ))) η c = η c :=
      removeCells_of_notMem hc η
    rw [removeBox, h]

/-- The removed sample is the full one at the shell `k` and the points with `|x|_∞ ≥ 3·3^k`. -/
theorem removedSample_apply (γ A amp : ℝ) (I : Finset ℤ) (η : ℤ → ShotConfig d) {k : ℤ} {x : Vec d}
    (hx : 3 * (3 : ℝ) ^ k ≤ ‖x‖) :
    removedSample γ A amp I η k x = noiseSample γ A amp η k x := by
  by_cases hk : k ∈ I
  · simp only [removedSample, noiseSample, removeBoxes, ite_eq_left hk, ShellField.triadicScale_apply]
    rw [bumpShell_removeBox]
    have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos k
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_eq_div, le_div_iff₀ h3]
  · rw [removedSample_of_notMem γ A amp hk]

/-- The removal is not seen at a scale whose box is empty. -/
theorem removedSample_of_empty (γ A amp : ℝ) (I : Finset ℤ) {η : ℤ → ShotConfig d} {k : ℤ}
    (h : ∀ c ∈ boxCells d, (η k c).1 = 0) :
    removedSample γ A amp I η k = noiseSample γ A amp η k := by
  simp only [removedSample, noiseSample, removeBoxes, removeBox_eq_self h, ite_self]

/-! ## The convergence event and the variables `Y_i` -/

theorem lowerTailGood_removedSample {γ A amp : ℝ} (I : Finset ℤ) {η : ℤ → ShotConfig d}
    (h : Cutoff.LowerTailGood (noiseSample γ A amp η)) :
    Cutoff.LowerTailGood (removedSample γ A amp I η) :=
  lowerTailGood_of_eqOn_compl I h fun _ hk ↦ removedSample_of_notMem γ A amp hk η

variable [NeZero d]

/-- Two samples in the convergence event which agree on all sets read by `Y_i` have the same `Y_i`. -/
theorem qibY_congr_read (M : ABKModel d) {ω ω' : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (hω' : Cutoff.LowerTailGood ω') {i : ℤ} (h : ∀ k, ∀ x ∈ qibRead d i k, ω k x = ω' k x) :
    qibY M ω i = qibY M ω' i := by
  have hD : qibDs d = qibN d + 2 := rfl
  have ha : ∀ k ≤ i - qibN d, ∀ x ∈ qibAnn d i, ω k x = ω' k x := fun k hk x hx ↦
    h k x (Or.inl ⟨hk, hx⟩)
  have hc := qib_countShellSup_congr M.gamma (i - qibDs d) (cube_isDomain (0 : Vec d) i).1
    fun x hx ↦ h (i - qibDs d) x (Or.inr ⟨rfl, hx⟩)
  have ht (n : ℕ) := qib_countShellSup_congr M.gamma (i - qibDs d - n) (qibAnn_isOpen i)
    (ha (i - qibDs d - n) (by omega))
  simp only [qibY, qib_countZS_congr M hω hω' ha, hc, ht]

/-- The annulus `R_i` is far from the boxes at the scales `k ≤ i - N`. -/
private theorem le_norm_of_mem_qibAnn {i k : ℤ} (hk : k ≤ i - qibN d) {x : Vec d}
    (hx : x ∈ qibAnn d i) : 3 * (3 : ℝ) ^ k ≤ ‖x‖ := by
  have h1 : qibCd d * (3 : ℝ) ^ k ≤ 3 ^ i := by
    rw [qibCd, ← zpow_natCast, ← zpow_add₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ i = 3 * 3 ^ (i - 1) := by
    rw [zpow_sub_one₀ three_ne_zero]
    ring
  have h3 := mul_le_mul_of_nonneg_right (qibCd_ge_hundred (d := d)) (zpow_pos three_pos k).le
  linarith only [h1, h2, h3, hx.1, zpow_pos (three_pos : (0 : ℝ) < 3) k]

/-- `Y_i` is the same for the removed and for the full sample if nothing is removed at the scale
`i - D_*`, or if the box at this scale is empty. The boxes at the other scales are not seen. -/
theorem qibY_removedSample (M : ABKModel d) {γ A amp : ℝ} (I : Finset ℤ) {η : ℤ → ShotConfig d}
    (hη : Cutoff.LowerTailGood (noiseSample γ A amp η)) {i : ℤ}
    (h : i - qibDs d ∈ I → ∀ c ∈ boxCells d, (η (i - qibDs d) c).1 = 0) :
    qibY M (removedSample γ A amp I η) i = qibY M (noiseSample γ A amp η) i := by
  refine qibY_congr_read M (lowerTailGood_removedSample I hη) hη fun k x hx ↦ ?_
  rcases hx with ⟨hk, hx⟩ | ⟨rfl, -⟩
  · exact removedSample_apply γ A amp I η (le_norm_of_mem_qibAnn hk hx)
  · by_cases hI : i - qibDs d ∈ I
    · rw [removedSample_of_empty γ A amp I (h hI)]
    · rw [removedSample_of_notMem γ A amp hI]

end QuenchedIntermittency.ShellGrowth
