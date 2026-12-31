module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import ScalarMultifractal.One.Diff.Core.GeomFail
public import ScalarMultifractal.One.Diff.Limit.TruncatedMoment
public import ScalarMultifractal.One.Diff.Moments.Observable
public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.Light
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.One.Diff.Core.Weight
import ScalarMultifractal.One.Diff.Limit.Density
import ScalarMultifractal.One.Diff.Limit.Passage
import ScalarMultifractal.One.Pair.Partition

/-! # The bad cells of one level (Section 14.2, Step 8)

Source: `sections/14b-one.tex:558-573`. For one realization and one `T`: the mass of the cells which miss `F_S` on
more than `α T / 2` super-blocks is at most the mass of the density event, `e^{-2T} τ(A_*)`, and the lower limit
of the marked masses. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.One.Pair ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- All the normalized measures of the super-block `t` miss `F`. -/
@[expose] def Misses (τ : Measure (Vec d)) (F : Set (Measure (Vec d))) (G : BlockGrid) (t : ℕ) (x : Vec d) : Prop :=
  ∀ j ∈ Finset.Ico (t * G.M) ((t + 1) * G.M), cellLaw τ (G.test j) (cellOf (G.test j) x) ∉ F

open Classical in
/-- The density drops on more than `α T / 14` super-blocks. -/
@[expose] def manyLight (τ : Measure (Vec d)) (G : BlockGrid) (T : ℕ) (α : ℝ) : Set (Vec d) :=
  {x | α * T / 14 < ((Finset.range T).filter fun t ↦ ((G.blocks t).card : ℝ) / 4 <
    ((G.blocks t).filter fun j ↦ IsLight (2 ^ 32) τ (G.outer j) (G.test j) x).card).card}

/-- The scales of the blocks below the level `T`. -/
theorem top_sub_le_test {G : BlockGrid} {T j : ℕ} (hj : j < T * G.M) : G.top T - 2 ≤ G.test j := by
  have h3 := Nat.mul_le_mul_right G.H (show j + 1 ≤ T * G.M from hj)
  zify at h3
  have h4 : (G.H : ℤ) = G.b + G.g + 3 := by simp [BlockGrid.H]
  rw [BlockGrid.top, BlockGrid.test]
  linarith

private theorem lt_of_mem {G : BlockGrid} {T t j : ℕ} (ht : t < T) (hj : j ∈ Finset.Ico (t * G.M) ((t + 1) * G.M)) :
    j < T * G.M :=
  (Finset.mem_Ico.1 hj).2.trans_le (Nat.mul_le_mul_right _ ht)

private theorem mem_Ico_of_mem_blocks {G : BlockGrid} {t j : ℕ} (hj : j ∈ G.blocks t) :
    j ∈ Finset.Ico (t * G.M) ((t + 1) * G.M) := by
  have := Finset.mem_Ico.1 hj
  exact Finset.mem_Ico.2 ⟨by lia, by lia⟩

theorem misses_congr {τ : Measure (Vec d)} {F : Set (Measure (Vec d))} {G : BlockGrid} {T t : ℕ} (ht : t < T)
    {x y : Vec d} (h : cellOf (G.top T - 2) x = cellOf (G.top T - 2) y) :
    Misses τ F G t x ↔ Misses τ F G t y := by
  refine forall₂_congr fun j hj ↦ ?_
  rw [ivbal_cellOf_mono (top_sub_le_test (lt_of_mem ht hj)) h]

open Classical in
/-- The failed fraction in terms of the super-blocks of the grid. -/
private theorem failedFraction_eq (τ : Measure (Vec d)) (F : Set (Measure (Vec d))) (G : BlockGrid) (T : ℕ)
    (x : Vec d) : failedFraction (fun m z ↦ cellLaw τ m z ∉ F) G.H (G.b + G.g + 2) G.M G.r T x =
      ((Finset.range T).filter fun t ↦ Misses τ F G t x).card / T := by
  have h (j : ℕ) : -2 - ((G.r + j * G.H + (G.b + G.g + 2) : ℕ) : ℤ) = G.test j := by
    rw [BlockGrid.test]; push_cast; ring
  refine congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / T) (Finset.ext fun t ↦ ?_)
  refine (@Finset.mem_filter _ _ (_) _ _).trans (Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm)
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [← h j]

private theorem mem_manyLight_congr {τ : Measure (Vec d)} {G : BlockGrid} {T : ℕ} {α : ℝ} {x y : Vec d}
    (h : cellOf (G.top T - 2) x = cellOf (G.top T - 2) y) (hx : x ∈ manyLight τ G T α) : y ∈ manyLight τ G T α := by
  classical
  have h1 : ∀ t ∈ Finset.range T, ((G.blocks t).filter fun j ↦ IsLight (2 ^ 32) τ (G.outer j) (G.test j) x) =
      (G.blocks t).filter fun j ↦ IsLight (2 ^ 32) τ (G.outer j) (G.test j) y := fun t ht ↦
    Finset.filter_congr fun j hj ↦ by
      have h2 := top_sub_le_test (lt_of_mem (Finset.mem_range.1 ht) (mem_Ico_of_mem_blocks hj))
      have h3 := G.test_eq_outer j
      rw [IsLight, IsLight, ivbal_cellOf_mono h2 h, ivbal_cellOf_mono (show G.top T - 2 ≤ G.outer j by lia) h]
  refine lt_of_lt_of_eq hx (congrArg (fun s : Finset ℕ ↦ (s.card : ℝ)) (Finset.filter_congr fun t ht ↦ ?_))
  rw [h1 t ht]

/-- The mass of the density event. -/
private theorem measure_manyLight_le {τ : Measure (Vec d)}
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {G : BlockGrid} {α : ℝ}
    (hα : 8 ≤ α * (G.M - 3 * G.s₁ : ℕ)) (T : ℕ) :
    τ (cube 0 (-2) ∩ manyLight τ G T α) ≤ ENNReal.ofReal (Real.exp (-(2 * T))) * τ (cube 0 (-2)) := by
  have h0 : (latticePt (-2) (0 : Fin d → ℤ) : Vec d) = 0 := TwoLevel.latticePt_zero _
  have h := measure_density_le (τ := τ) (a := G.outer) (b := G.test) (s := -2) (fun j ↦ ?_) (fun j ↦ ?_) ?_
    (0 : Fin d → ℤ) G.blocks (G.card_blocks) (fun t t' htt ↦ ?_) hα T
  · rw [measure_halfCell_inter hτ, measure_halfCell hτ, h0] at h
    refine le_trans (measure_mono (inter_subset_inter_right _ fun x hx ↦ ?_)) h
    simp only [manyLight, G.card_blocks] at hx
    exact hx
  · have := G.test_eq_outer j; lia
  · rw [BlockGrid.outer, BlockGrid.test]
    have : (G.H : ℤ) = G.b + G.g + 3 := by simp [BlockGrid.H]
    push_cast; linarith
  · rw [BlockGrid.outer]; push_cast; lia
  · refine Finset.disjoint_left.2 fun j hj hj' ↦ htt ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (mem_Ico_of_mem_blocks hj)
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 (mem_Ico_of_mem_blocks hj')
    have h5 := Nat.lt_of_mul_lt_mul_right (h1.trans_lt h4)
    have h6 := Nat.lt_of_mul_lt_mul_right (h3.trans_lt h2)
    lia

open Classical in
/-- **The bad cells of the level `T`.** -/
theorem measure_failed_le {τ : Measure (Vec d)}
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {G : BlockGrid} {k T : ℕ}
    (hT : 1 ≤ T) (hα : 8 ≤ 2 / (k + 1 : ℝ) * (G.M - 3 * G.s₁ : ℕ)) {F : Set (Measure (Vec d))}
    {ρ : ℕ → Measure (Vec d)} (hlim : ∀ p ∈ cellIndex d (G.top T - 2) (-2),
      Tendsto (fun m ↦ ρ m (cube (latticePt (G.top T - 2) p) (G.top T - 2))) atTop
        (𝓝 (τ (cube (latticePt (G.top T - 2) p) (G.top T - 2)))))
    {w : ℕ → (Fin d → ℤ) → ℝ≥0∞}
    (h : ∀ p ∈ cellIndex d (G.top T - 2) (-2), τ (cube (latticePt (G.top T - 2) p) (G.top T - 2)) ≠ 0 →
      2 / (k + 1 : ℝ) * T / 2 < ((Finset.range T).filter fun t ↦ Misses τ F G t (latticePt (G.top T - 2) p)).card →
      latticePt (G.top T - 2) p ∉ manyLight τ G T (2 / (k + 1)) → ∀ᶠ m in atTop, 1 ≤ w m p) :
    τ (cube 0 (-2) ∩ {x | (k + 1 : ℝ)⁻¹ <
        failedFraction (fun m z ↦ cellLaw τ m z ∉ F) G.H (G.b + G.g + 2) G.M G.r T x}) ≤
      ENNReal.ofReal (Real.exp (-(2 * T))) * τ (cube 0 (-2)) + liminf (fun m ↦
        ∑ p ∈ (finite_cellIndex d (G.top T - 2) (-2)).toFinset,
          ρ m (cube (latticePt (G.top T - 2) p) (G.top T - 2)) * w m p) atTop := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hL : G.top T - 2 ≤ -2 := by have := G.top_le T; lia
  refine (measure_bad_le hτ hlim (Dens := manyLight τ G T (2 / (k + 1))) (fun x y hxy hx ↦ ?_)
    (fun x y ↦ mem_manyLight_congr) (fun p hp h0 hbad ↦ h p hp h0 ?_) hL).trans
    (add_le_add (measure_manyLight_le hτ hα T) le_rfl)
  · rw [mem_ofPred_eq, failedFraction_eq] at hx ⊢
    rwa [← Finset.filter_congr fun t ht ↦ misses_congr (Finset.mem_range.1 ht) hxy]
  · rw [mem_ofPred_eq, failedFraction_eq, lt_div_iff₀ hT0] at hbad
    refine lt_of_eq_of_lt ?_ hbad
    field_simp

open Classical in
/-- **The marks.** The alternatives of the seven events at a cell without the density event. -/
theorem eventually_one_le_truncMark [NeZero d] {M : ℕ → ABKModel d} {γ v α : ℝ} {G : BlockGrid} {d₁ T : ℕ}
    {F : ℕ → ℕ → Vec d → Set (ℤ → ShellField d)} {A : ℕ → Set (ℤ → ShellField d)} {x : Vec d} {ω : ℤ → ShellField d}
    (hA : ∀ᶠ m in atTop, rareEvent (M m) γ v α G T x ⊆ A m)
    (h : α * T / 14 < ((Finset.range T).filter fun t ↦ ¬ deepMask G d₁ t x).card ∨
        α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω).card ∨
        α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω).card ∨
        ∀ᶠ m in atTop, α * T / 14 < ((Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁ (F m) t x).card ∨
          α * T / 14 < ((Finset.range T).filter fun t ↦
            ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine (M m) G t k x ω).card) :
    ∀ᶠ m in atTop, 1 ≤ truncMark G d₁ T α (F m) (A m) x ω := by
  rcases h with h | h | h | h
  · exact .of_forall fun m ↦ one_le_truncMark (.inl h)
  · exact hA.mono fun m hA ↦ one_le_truncMark (.inr (.inr (hA (.inl (.inr h)))))
  · exact hA.mono fun m hA ↦ one_le_truncMark (.inr (.inr (hA (.inr h))))
  · filter_upwards [h, hA] with m hm hA
    exact one_le_truncMark (.inr (hm.imp id fun h ↦ hA (.inl (.inl h))))

end ScalarMultifractal.One.Diff.Limit
