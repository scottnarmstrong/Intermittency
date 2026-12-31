module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import ScalarMultifractal.One.Diff.Core.Grid
public import ScalarMultifractal.One.Diff.Core.Ladder
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Maximal.Sigma
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Inviscid.Balance.Rigid.Avg
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.One.Blocks.Scales

/-! # The weights of the core induction (Section 14.2, Steps 5 and 6)

Source: `sections/14b-one.tex:473-476, 483, 492-502, 511-521`. For events `F t x` (the super-block `t` fails
along the address of `x`) the weight is `∏_{t<n} e^{λ Ỹ_t}`, where `Ỹ_t = G^deep_{t-1} 1_{F t}`, and is written
with the factors `1 + a Ỹ_t`, `a = e^λ - 1`. The mask `G^deep_{t-1}` asks that the cell `Q^{(t-1)}` has a large
neighbourhood in the buffer cell `Q^{(t-1)}_buf`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The mask `G^deep_{t-1}` of the super-block `t`: the cube of scale `ℓ_t + d₁ + 6` around the centre of
`Q^{(t-1)}` lies in `Q^{(t-1)}_buf`. It holds if the distance of `Q^{(t-1)}` from the boundary of `Q^{(t-1)}_buf`
is at least `3^{d₁+8}` times the side of `Q^{(t-1)}`. -/
@[expose] def deepMask (G : BlockGrid) (d₁ : ℕ) : ℕ → Vec d → Prop
  | 0, _ => True
  | t + 1, x => cube (cellCentre (G.top (t + 1) - 2) x) (G.top (t + 1) + d₁ + 6) ⊆
      cube (cellCentre (G.buf t) x) (G.buf t)

/-- The masked event `Ỹ_t = 1`. -/
@[expose] def maskedFail (G : BlockGrid) (d₁ : ℕ) (F : ℕ → Vec d → Set (ℤ → ShellField d)) (t : ℕ)
    (x : Vec d) : Set (ℤ → ShellField d) :=
  {ω | deepMask G d₁ t x ∧ ω ∈ F t x}

/-- The weight `∏_{t<n} (1 + a Ỹ_t(x))`. -/
@[expose] noncomputable def coreWeight (a : ℝ≥0∞) (G : BlockGrid) (d₁ : ℕ)
    (F : ℕ → Vec d → Set (ℤ → ShellField d)) (n : ℕ) (x : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∏ t ∈ Finset.range n, (1 + a * (maskedFail G d₁ F t x).indicator 1 ω)

namespace BlockGrid

variable (G : BlockGrid)

theorem buf_le_top {t : ℕ} (hs : G.s₁ ≤ G.M) : G.buf t + 2 ≤ G.top t := by
  have h : (G.s₁ : ℤ) * G.H ≤ G.M * G.H := by exact_mod_cast Nat.mul_le_mul_right _ hs
  rw [buf, top]; linarith

theorem buf_antitone : Antitone G.buf := antitone_nat_of_succ_le fun t ↦ by
  have h : (0 : ℤ) ≤ G.M * G.H := by positivity
  rw [buf, buf]; push_cast; linarith

theorem top_succ_add_le (hs : 1 ≤ G.s₁) (t : ℕ) : G.top (t + 1) + 1 ≤ G.buf t := by
  have h1 := G.top_succ t
  have h : (3 : ℤ) ≤ G.s₁ * G.H := by
    exact_mod_cast (show 3 ≤ G.H by simp [H]).trans (Nat.le_mul_of_pos_left _ hs)
  lia

end BlockGrid

variable {G : BlockGrid} {d₁ : ℕ} {F : ℕ → Vec d → Set (ℤ → ShellField d)} {a : ℝ≥0∞}

/-- The mask of the super-block `t` depends only on the cell of scale `ℓ_t - 2`. -/
theorem deepMask_congr (hs1 : 1 ≤ G.s₁) {t : ℕ} {x y : Vec d}
    (h : cellOf (G.top t - 2) x = cellOf (G.top t - 2) y) : deepMask G d₁ t x ↔ deepMask G d₁ t y := by
  cases t with
  | zero => exact Iff.rfl
  | succ t =>
    have h1 := ivbal_cellOf_mono (by have := G.top_succ_add_le hs1 t; lia : G.top (t + 1) - 2 ≤ G.buf t) h
    simp only [deepMask, cellCentre, h, h1]

/-- The weight depends only on the buffer cell of the last super-block. -/
theorem coreWeight_congr (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {n : ℕ} {x y : Vec d}
    (h : ∀ t < n, cellOf (G.buf t) x = cellOf (G.buf t) y) :
    coreWeight a G d₁ F n x = coreWeight a G d₁ F n y := by
  funext ω
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have h1 := h t (Finset.mem_range.1 ht)
  have h2 := deepMask_congr (d₁ := d₁) (t := t) hs1 (ivbal_cellOf_mono (by have := G.buf_le_top (t := t) hs; lia) h1)
  simp only [maskedFail, h2, hF t x y h1]

theorem one_le_coreWeight (n : ℕ) (x : Vec d) (ω : ℤ → ShellField d) : 1 ≤ coreWeight a G d₁ F n x ω :=
  Finset.one_le_prod fun _ _ ↦ le_self_add

theorem coreWeight_mono {n m : ℕ} (h : n ≤ m) (x : Vec d) (ω : ℤ → ShellField d) :
    coreWeight a G d₁ F n x ω ≤ coreWeight a G d₁ F m x ω :=
  Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h) fun _ _ _ ↦ le_self_add

private theorem factor_le (t : ℕ) (x : Vec d) (ω : ℤ → ShellField d) :
    1 + a * (maskedFail G d₁ F t x).indicator 1 ω ≤ 1 + a := by
  gcongr
  exact mul_le_of_le_one_right' (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω)

theorem coreWeight_le_pow (n : ℕ) (x : Vec d) (ω : ℤ → ShellField d) :
    coreWeight a G d₁ F n x ω ≤ (1 + a) ^ n :=
  (Finset.prod_le_pow_card _ _ _ fun t _ ↦ factor_le t x ω).trans_eq (by rw [Finset.card_range])

/-- The super-blocks whose mask is zero have the factor one. -/
theorem coreWeight_le_mul (x : Vec d) (ω : ℤ → ShellField d) {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (h : ∀ t, n < t → t ≤ m → ¬ deepMask G d₁ t x) :
    coreWeight a G d₁ F k x ω ≤ (1 + a) ^ (1 + (k - m)) * coreWeight a G d₁ F n x ω := by
  rw [mul_comm]
  unfold coreWeight
  rw [← Finset.prod_range_mul_prod_Ico _ (hnm.trans hmk)]
  gcongr
  calc _ ≤ ∏ t ∈ Finset.Ico n k, if t = n ∨ m < t then 1 + a else 1 := Finset.prod_le_prod fun t ht ↦ by
        split_ifs with h1
        · exact factor_le t x ω
        · have h2 : maskedFail G d₁ F t x = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
            h t (lt_of_le_of_ne (Finset.mem_Ico.1 ht).1 fun e ↦ h1 (.inl e.symm)) (by lia) hω.1
          simp [h2]
    _ ≤ (1 + a) ^ (1 + (k - m)) := by
        rw [← Finset.prod_filter, Finset.prod_const]
        refine pow_le_pow_right₀ le_self_add ?_
        have h3 : (Finset.Ico n k).filter (fun t ↦ t = n ∨ m < t) ⊆ insert n (Finset.Ioo m k) := fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo] at ht ⊢
          lia
        refine (Finset.card_le_card h3).trans ((Finset.card_insert_le _ _).trans ?_)
        rw [Nat.card_Ioo]; lia

/-- A deep cell has a large neighbourhood in the buffer cell. -/
theorem cube_subset_of_deepMask {t : ℕ} {x : Vec d} (h : deepMask G d₁ (t + 1) x) :
    cube x (G.top (t + 1) + d₁ + 5) ⊆ cube (cellCentre (G.buf t) x) (G.buf t) := by
  refine Set.Subset.trans (fun y hy ↦ ?_) h
  have h1 := Cells.mem_closure_cube_cellOf (G.top (t + 1) - 2) x
  rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm] at h1
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  have h2 := norm_sub_le_norm_sub_add_norm_sub y x (cellCentre (G.top (t + 1) - 2) x)
  have h3 : (3 : ℝ) ^ (G.top (t + 1) - 2) ≤ (3 : ℝ) ^ (G.top (t + 1) + d₁ + 5) :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h4 : (3 : ℝ) ^ (G.top (t + 1) + d₁ + 6) = 3 * (3 : ℝ) ^ (G.top (t + 1) + d₁ + 5) := by
    rw [show G.top (t + 1) + (d₁ : ℤ) + 6 = 1 + (G.top (t + 1) + d₁ + 5) by ring, zpow_add₀ three_ne_zero, zpow_one]
  have h5 : (0 : ℝ) < (3 : ℝ) ^ (G.top (t + 1) + d₁ + 5) := by positivity
  rw [h4]
  change ‖x - cellCentre (G.top (t + 1) - 2) x‖ ≤ _ at h1
  linarith

/-- On a cube in the buffer cell of the super-block `n - 1`, the weight of the first `n` super-blocks is the one
of the centre. -/
theorem coreWeight_eq_of_mem (hs : G.s₁ ≤ G.M) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) {n : ℕ} {x y : Vec d}
    (hn : deepMask G d₁ n x) (hy : y ∈ cube x (G.top n + d₁ + 5)) :
    coreWeight a G d₁ F n x = coreWeight a G d₁ F n y := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : cellOf (G.buf n) x = cellOf (G.buf n) y := (cellOf_eq_of_mem (cube_subset_of_deepMask hn hy)).symm
    exact coreWeight_congr hs hs1 hF fun t ht ↦ ivbal_cellOf_mono (G.buf_antitone (by lia)) h1

/-- The weight of the first `n` super-blocks is measurable for `𝒢` of a rung of scale at most `ℓ_n + 3`. -/
theorem measurable_coreWeight (M : ABKModel d) (hs1 : 1 ≤ G.s₁)
    (hF : ∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x))
    {n : ℕ} {x : Vec d} (hn : deepMask G d₁ n x) {i : ℤ} (hi : i ≤ G.top n + d₁) :
    Measurable[ladderSigma M d₁ x i] (coreWeight a G d₁ F n x) := by
  refine Finset.measurable_fun_prod (m := ladderSigma M d₁ x i) _ fun t ht ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := Finset.mem_range.1 ht; lia⟩
  have htn : t ≤ n := by have := Finset.mem_range.1 ht; lia
  have hb := G.buf_antitone htn
  have ht1 := G.top_succ_add_le hs1 n
  have h1 : cube x i ⊆ cube (cellCentre (G.buf t) x) (G.buf t) :=
    (TwoLevel.chainA_cube_subset x (by lia)).trans ((cube_subset_of_deepMask hn).trans
      (Blocks.cube_cellOf_subset hb x))
  have h2 : MeasurableSet[ladderSigma M d₁ x i] (F t x) :=
    exmax_sigma_le M (by lia) (Set.compl_subset_compl.2 h1) _ (hF t x)
  let : MeasurableSpace (ℤ → ShellField d) := ladderSigma M d₁ x i
  exact measurable_const.add (measurable_const.mul
    ((measurable_one (α := ℝ≥0∞)).indicator ((MeasurableSet.const _).inter h2)))

end ScalarMultifractal.One.Diff.Core
