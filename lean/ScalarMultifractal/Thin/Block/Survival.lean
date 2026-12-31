module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Corollaries.LLN.Facts
import ScalarMultifractal.Thin.Block.Event
import ScalarMultifractal.Thin.Block.Geometry
import ScalarMultifractal.Thin.Block.Independence

/-! # Survival (Lemma 9.7)

Source: `sections/09-thin.tex:83-91`. For lengths `M_1, M_2, …` and events `𝖡` of the blocks,
`𝖲_0(I) = Ω` and `𝖲_j(I) = 𝖡(I) ∩ {at most βn_1 cells Q of scale r - M_1 of I fail 𝖲_{j-1}(Q)}`, where
`𝖲_{j-1}(Q)` is defined with the lengths `M_2, M_3, …`. The events depend on the shells of the scales
at most `r + 2` on the closure of `W_I` and fail with probability at most `u₀`, for all `j`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

open Classical in
/-- **The events `𝖲_j(I)`**, `I = x + □_r`, for the events `Ev M' r x` of the blocks and the lengths
`Ms 0, Ms 1, …`. -/
@[expose] def survival (Ev : ℕ → ℤ → Vec d → Set (ℤ → ShellField d)) (β : ℝ) :
    ℕ → (ℕ → ℕ) → ℤ → Vec d → Set (ℤ → ShellField d)
  | 0, _, _, _ => Set.univ
  | j + 1, Ms, r, x => Ev (Ms 0) r x ∩ {ω | (((cellFin d (r - Ms 0) r).filter fun y ↦
      ω ∉ survival Ev β j (fun i ↦ Ms (i + 1)) (r - Ms 0) (x + latticePt (r - Ms 0) y)).card : ℝ) ≤
        β * (cellFin d (r - Ms 0) r).card}

/-- The bound for the number of failing cells is small for long blocks. -/
private theorem exists_length_bound (d : ℕ) [NeZero d] {β u₀ : ℝ} (hβ : 0 < β) (hu : 0 < u₀) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ (M' : ℕ) (s r : ℤ), s = r - M' → m₀ ≤ M' → s + (d + 2 : ℕ) ≤ r ∧
      ((cellFin d s (s + (d + 2 : ℕ))).card : ℝ) *
        Real.exp (-(β * (cellFin d (s + (d + 2 : ℕ)) r).card / 2)) ≤ u₀ / 2 := by
  let K₀ : ℝ := (3 : ℝ) ^ (d * (d + 2))
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨4 * K₀ / (β * u₀) + (d + 2 : ℕ), by positivity, fun M' s r hs hM ↦ ?_⟩
  have h₀ : ((d + 2 : ℕ) : ℝ) ≤ M' := le_trans (le_add_of_nonneg_left (by positivity)) hM
  have h₀' : d + 2 ≤ M' := by exact_mod_cast h₀
  have hsr : s + (d + 2 : ℕ) ≤ r := by omega
  refine ⟨hsr, ?_⟩
  have h₁ : ((cellFin d s (s + (d + 2 : ℕ))).card : ℝ) = K₀ := by
    rw [card_cellFin d (by omega), add_sub_cancel_left, Int.toNat_natCast]
    push_cast; rfl
  set m : ℝ := ((cellFin d (s + (d + 2 : ℕ)) r).card : ℝ) with hm
  have h₂ : 4 * K₀ / (β * u₀) ≤ m := by
    have h₃ : M' - (d + 2) ≤ (cellFin d (s + (d + 2 : ℕ)) r).card := by
      rw [card_cellFin d hsr, show (r - (s + (d + 2 : ℕ))).toNat = M' - (d + 2) by omega]
      exact ((Nat.lt_pow_self (by norm_num)).le).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (NeZero.pos d)))
    have h₄ : ((M' - (d + 2) : ℕ) : ℝ) ≤ m := Nat.cast_le.2 h₃
    rw [Nat.cast_sub h₀'] at h₄
    linarith only [h₄, hM]
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) h₂
  rw [h₁, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h₅ := (div_le_iff₀ (by positivity)).1 h₂
  have h₆ : β * m / 2 ≤ Real.exp (β * m / 2) := by
    linarith only [Real.add_one_le_exp (β * m / 2)]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (half_pos hu).le
  linarith only [h₅, h₇]

/-- **Survival (Lemma 9.7).** Let the events `Ev M' r x` of the blocks `x + □_r`, with cells of scale
`r - M'`, be measurable for the shells of the scales at most `r + 2` on the closure of `x + □_{r+2}`
and fail with probability at most `u₀/2`, where `u₀ ≤ β/4`. For `γ ≤ γ₄` the same holds for the
events `𝖲_j`, with the probability `u₀`, for all `j` and all lengths with `|γ M_i log 3 - L| ≤ η`. -/
theorem exists_measure_survival_compl_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) {L β u₀ : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hu : 0 < u₀) (huβ : 4 * u₀ ≤ β) :
    ∃ γ₄ : ℝ, 0 < γ₄ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₄ →
      ∀ (η ρ : ℝ) (Ev : ℕ → ℤ → Vec d → Set (ℤ → ShellField d)), η ≤ L / 2 →
      (∀ (M' : ℕ) (r : ℤ) (x : Vec d), |γ * M' * Real.log 3 - L| ≤ η → r ≤ -2 →
        cube x r ⊆ cube 0 0 → molecularRatio M.nu γ cstar (r - M' + 2) ≤ ρ →
        (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
          MeasurableSet[sigmaLE M (r + 2) U] (Ev M' r x)) ∧
        M.P.toMeasure (Ev M' r x)ᶜ ≤ ENNReal.ofReal (u₀ / 2)) →
      ∀ (j : ℕ) (Ms : ℕ → ℕ), (∀ i < j, |γ * Ms i * Real.log 3 - L| ≤ η) →
      ∀ (r : ℤ) (x : Vec d), r ≤ -2 → cube x r ⊆ cube 0 0 →
        molecularRatio M.nu γ cstar (r - ∑ i ∈ Finset.range j, (Ms i : ℤ) + 2) ≤ ρ →
        (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
          MeasurableSet[sigmaLE M (r + 2) U] (survival Ev β j Ms r x)) ∧
        M.P.toMeasure (survival Ev β j Ms r x)ᶜ ≤ ENNReal.ofReal u₀ := by
  classical
  obtain ⟨m₀, hm₀, H⟩ := exists_length_bound d hβ hu
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨L / 2 / (m₀ * Real.log 3), by positivity, fun γ M hM hγ η ρ Ev hη hEv j ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  induction j with
  | zero =>
    intro Ms _ r x _ _ _
    refine ⟨fun U _ ↦ MeasurableSet.univ, ?_⟩
    simp only [survival, Set.compl_univ, measure_empty, zero_le]
  | succ j ih =>
    intro Ms hMs r x hr hx hρ
    set s : ℤ := r - Ms 0 with hs
    have hsum : r - ∑ i ∈ Finset.range (j + 1), (Ms i : ℤ) + 2 =
        s - ∑ i ∈ Finset.range j, (Ms (i + 1) : ℤ) + 2 := by
      rw [Finset.sum_range_succ', hs]; ring
    rw [hsum] at hρ
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range j, (Ms (i + 1) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hM0 := hMs 0 (Nat.succ_pos j)
    obtain ⟨hB₁, hB₂⟩ := hEv (Ms 0) r x hM0 hr hx
      ((Corollaries.LLN.molecularRatio_anti hγ0 hc (by omega)).trans hρ)
    have hlen : m₀ ≤ Ms 0 := by
      have h₁ := (le_div_iff₀ (by positivity)).1 hγ
      have h₂ := (abs_le.1 (hM0.trans hη)).1
      have h₃ : m₀ * (γ * Real.log 3) ≤ Ms 0 * (γ * Real.log 3) := by linarith only [h₁, h₂]
      exact le_of_mul_le_mul_right h₃ (by positivity)
    obtain ⟨hsr, hexp⟩ := H (Ms 0) s r hs hlen
    have hchild (y : Fin d → ℤ) (hy : y ∈ cellFin d s r) :=
      ih (fun i ↦ Ms (i + 1)) (fun i hi ↦ hMs (i + 1) (Nat.succ_lt_succ hi)) s (x + latticePt s y)
        (by omega) ((cube_cell_subset x (by omega) (mem_cellFin.1 hy)).trans hx) hρ
    have hW (y : Fin d → ℤ) (hy : y ∈ cellFin d s r) :
        closure (cube (x + latticePt s y) (s + 2)) ⊆ closure (cube x (r + 2)) :=
      closure_mono (cube_middle_subset x (m := r) (by omega) (by omega) (mem_cellFin.1 hy))
    let A (y : Fin d → ℤ) : Set (ℤ → ShellField d) :=
      {ω | ω ∉ survival Ev β j (fun i ↦ Ms (i + 1)) s (x + latticePt s y)}
    constructor
    · intro U hU
      have hA (y : Fin d → ℤ) (hy : y ∈ cellFin d s r) : MeasurableSet[sigmaLE M (r + 2) U] (A y) :=
        Weighted.wtSigmaLE_mono M (by omega) ((hW y hy).trans hU) _
          (((hchild y hy).1 _ subset_rfl).compl)
      have hB := hB₁ U hU
      let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (r + 2) U
      exact hB.inter (measurableSet_card_filter_le (cellFin d s r) hA _)
    · have hcount := measure_card_local_gt_le M hM x hsr (A := A)
        (fun y hy ↦ ((hchild y hy).1 _ subset_rfl).compl) hu.le huβ fun y hy ↦ (hchild y hy).2
      have hcount' := hcount.trans (ENNReal.ofReal_le_ofReal hexp)
      have hu2 : ENNReal.ofReal u₀ = ENNReal.ofReal (u₀ / 2) + ENNReal.ofReal (u₀ / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [hu2]
      refine le_trans (measure_mono fun ω hω ↦ ?_)
        ((measure_union_le _ _).trans (add_le_add hB₂ hcount'))
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      have hcon₂ := hcon.2
      rw [Set.mem_ofPred_eq, not_lt] at hcon₂
      refine hω ⟨not_not.1 hcon.1, ?_⟩
      change ((Finset.filter _ _).card : ℝ) ≤ _
      convert hcon₂
      exact Iff.rfl

end ScalarMultifractal.Thin.Block
