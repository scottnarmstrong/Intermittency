module

public import ScalarMultifractal.One.Doubling.Errors
public import ScalarMultifractal.One.Doubling.Replaced
import AnomalousScaling.Exports.ShellPolish
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Split.Start.Geom
import Mathlib.Probability.Kernel.Disintegration.Integral
import ScalarMultifractal.One.Blocks.ErrorCount
import ScalarMultifractal.One.Doubling.Copies
import ScalarMultifractal.Thin.Trees.Limit

/-! # Cells with a good copy along a chain (Section 14.1, Step 6b)

Source: `sections/14b-one.tex:166-184`. Among the `N = 200 k` cells of a chain at least `7N/50` pass the
tests and have a copy with a given property, for infinitely many viscosities of a given sequence, except
with probability `C e^{-k}`. The copy does not depend on the viscosity, and the limit along the sequence
is taken on the space of the sample and the copies. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Dimension.Local (upperShellSize)
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

open Blocks

variable {d : ℕ}

/-- The cell `x + □_l` passes the tests and is replaced by a copy in `𝒜`, for infinitely many
viscosities of the sequence `ν_n`. -/
@[expose] def HasCopy [NeZero d] (M : ABKModel d) (v : ℕ → {v : ℝ // 0 < v}) (𝒜 : Set (ℤ → ShellField d))
    (b : ℕ) (ε₂ t B : ℝ) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : Prop :=
  upperShellSize M.gamma x l ω ≤ t ∧ ∃ η ∈ 𝒜, ∃ᶠ n in atTop,
    ErrorTest { M with nu := (v n).1, nu_pos := (v n).2 } ε₂ b l x ω ∧
      IsReplaced { M with nu := (v n).1, nu_pos := (v n).2 } B x (l + 2) ω η

/-- If all points of the fibre over a point of `S` are in `A`, then the conditional probability of `A`
is one there; Markov's inequality for the conditional probability. -/
private theorem measure_le_two_mul {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {μ : Measure (Ω × Y)} [IsFiniteMeasure μ] {P : Measure Ω}
    (hfst : μ.map Prod.fst = P) {S : Set Ω} {A : Set (Ω × Y)} (h : ∀ ω ∈ S, ∀ y, (ω, y) ∈ A) :
    P S ≤ 2 * μ A := by
  have hm := measurableSet_toMeasurable μ A
  have hf : Measurable fun ω ↦ μ.condKernel ω {y | (ω, y) ∈ toMeasurable μ A} :=
    Kernel.measurable_kernel_prodMk_left hm
  have h1 := mul_meas_ge_le_lintegral (μ := μ.fst) hf (1 / 2)
  rw [Measure.lintegral_condKernel_mem hm, measure_toMeasurable] at h1
  have h2 : P S ≤ μ.fst {ω | 1 / 2 ≤ μ.condKernel ω {y | (ω, y) ∈ toMeasurable μ A}} := by
    rw [← hfst]
    refine measure_mono fun ω hω ↦ ?_
    have : {y | (ω, y) ∈ toMeasurable μ A} = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ subset_toMeasurable _ _ (h ω hω y)
    rw [Set.mem_ofPred_eq, this, measure_univ]
    exact ENNReal.half_le_self
  calc P S ≤ 2 * (1 / 2 * P S) := by
        rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right ((mul_le_mul_right h2 _).trans h1) _

/-- The chain in the order of the copies. -/
private theorem card_filter_rev (N : ℕ) (p : ℕ → Prop) [DecidablePred p]
    [DecidablePred fun t : Fin N ↦ p t.rev] :
    (Finset.univ.filter fun t : Fin N ↦ p t.rev).card = {j ∈ Finset.range N | p j}.card := by
  refine Finset.card_bij (fun t _ ↦ (t.rev : ℕ)) (fun t ht ↦ ?_) (fun s _ t _ h ↦ ?_) fun j hj ↦ ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 t.rev.2, (Finset.mem_filter.1 ht).2⟩
  · exact Fin.rev_injective (Fin.val_injective h)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact ⟨Fin.rev ⟨j, Finset.mem_range.1 h1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h2⟩, by simp⟩

open Classical in
/-- **The number of cells with a good copy.** The step `b` of the blocks is at least `b₀`, which depends on
the bound `B` of the replacement. -/
theorem exists_hasCopy_count (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar B : ℝ} (hcstar : 0 < cstar)
    (hB : 0 < B) : ∃ (b₀ : ℕ) (t : ℝ), ∀ (b g : ℕ) (ε₂ : ℝ), b₀ ≤ b → 0 < ε₂ →
      ∃ γ₀ C : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ (v : ℕ → {v : ℝ // 0 < v}) (𝒜 : Vec d → ℤ → Set (ℤ → ShellField d)),
      (∀ x l, MeasurableSet (𝒜 x l)) → (∀ x l, 1 / 4 ≤ M.P.toMeasure (𝒜 x l)) → ∀ (x : Vec d) (k : ℕ),
      M.P.toMeasure {ω | 50 * {j ∈ Finset.range (200 * k) |
          HasCopy M v (𝒜 (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j))
            b ε₂ t B (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j) ω}.card
          < 7 * (200 * k)} ≤ ENNReal.ofReal (C * Real.exp (-k)) := by
  obtain ⟨Δ₀, γ₁, hγ₁, Hc⟩ := exists_good_copies d hd hcstar hB
  obtain ⟨t, -, Ht⟩ := exists_upperShell_count d
  refine ⟨Δ₀, t, fun b g ε₂ hb hε₂ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, He⟩ := exists_errorTest_count d hd hcstar hε₂ b g (A := 100) (by norm_num) le_rfl
  refine ⟨min γ₁ γ₂, 2 * (1 + 2 * (b + 2) + 1), lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hR hγ v 𝒜 h𝒜 hp x k
  set N := 200 * k with hN
  let c (j : ℕ) : Vec d := latticePt (blockScale b g j) (cellOf (blockScale b g j) x)
  -- the base cell
  set L := blockScale b g N with hL
  let l (t : Fin N) : ℤ := blockScale b g t.rev
  have hl (t : Fin N) : l t = L + (t + 1 : ℕ) * ((b + g + 3 : ℕ) : ℤ) := by
    have h1 : (t.rev : ℕ) + (t + 1) = N := by rw [Fin.val_rev]; omega
    have h2 : ((t.rev : ℕ) : ℤ) = N - (t + 1 : ℕ) := by omega
    simp only [l]
    rw [hL, blockScale_eq_sub b g t.rev, blockScale_eq_sub b g N, h2]
    ring
  obtain ⟨μ, hμ, hfst, -, Hc⟩ := Hc γ M hM hR (hγ.trans (min_le_left _ _)) (b + g + 3) (by omega) L
    (cellOf L x) N l hl
  have hcell (t : Fin N) : latticePt (l t) (cellOf (l t) (latticePt L (cellOf L x))) = c t.rev := by
    rw [gnsplit_cellOf_cellOf (by rw [hl]; exact le_add_of_nonneg_right (by positivity))]
  let M' (n : ℕ) : ABKModel d := { M with nu := (v n).1, nu_pos := (v n).2 }
  let A' : Set ((ℤ → ShellField d) × (Fin N → ℤ → ShellField d)) :=
    {q | 50 * (Finset.univ.filter fun s : Fin N ↦ upperShellSize γ (c s.rev) (l s) q.1 ≤ t ∧
      q.2 s ∈ 𝒜 (c s.rev) (l s) ∧ ∃ᶠ n in atTop,
        ErrorTest (M' n) ε₂ b (l s) (c s.rev) q.1 ∧
        IsReplaced (M' n) B (c s.rev) (l s + 2) q.1 (q.2 s)).card < 7 * N}
  have hA : μ A' ≤ ENNReal.ofReal ((1 + 2 * (b + 2) + 1) * Real.exp (-k)) := by
    let E₁ (n : ℕ) : Set ((ℤ → ShellField d) × (Fin N → ℤ → ShellField d)) :=
      {q | 6 * (Finset.univ.filter fun s : Fin N ↦ q.2 s ∈ 𝒜 (c s.rev) (l s) ∧
        IsReplaced (M' n) B (latticePt (l s) (cellOf (l s) (latticePt L (cellOf L x)))) (l s + 2) q.1
          (q.2 s)).card < N}
    let E₂ (n : ℕ) : Set (ℤ → ShellField d) := {ω | N < 100 * {j ∈ Finset.range N |
      ¬ ErrorTest (M' n) ε₂ b (blockScale b g j) (c j) ω}.card}
    let E₃ : Set (ℤ → ShellField d) := {ω | N < 100 * {j ∈ Finset.range N |
      t < upperShellSize γ (c j) (blockScale b g j) ω}.card}
    have hfst' (S : Set (ℤ → ShellField d)) : μ (Prod.fst ⁻¹' S) ≤ M.P.toMeasure S := by
      rw [← hfst]; exact Measure.le_map_apply measurable_fst.aemeasurable S
    have hS (n : ℕ) : μ (E₁ n ∪ (Prod.fst ⁻¹' E₂ n ∪ Prod.fst ⁻¹' E₃)) ≤
        ENNReal.ofReal ((1 + 2 * (b + 2) + 1) * Real.exp (-k)) := by
      have h1 : μ (E₁ n) ≤ ENNReal.ofReal (Real.exp (-k)) := by
        refine (Hc (v n) (fun s ↦ 𝒜 (c s.rev) (l s)) (fun s ↦ h𝒜 _ _) fun s ↦ hp _ _).trans_eq ?_
        congr 3
        rw [hN]; push_cast; ring
      have h2 : μ (Prod.fst ⁻¹' E₂ n) ≤ ENNReal.ofReal (2 * (b + 2) * Real.exp (-k)) :=
        (hfst' _).trans ((He γ (M' n) hM hR (hγ.trans (min_le_right _ _)) x N).trans (ENNReal.ofReal_le_ofReal
          (by rw [one_mul]; gcongr; exact Nat.le_mul_of_pos_left _ (by norm_num))))
      have h3 : μ (Prod.fst ⁻¹' E₃) ≤ ENNReal.ofReal (Real.exp (-k)) :=
        (hfst' _).trans (Ht γ cstar M hM b g x k)
      refine ((measure_union_le _ _).trans (add_le_add h1 ((measure_union_le _ _).trans
        (add_le_add h2 h3)))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    refine Thin.Trees.measure_le_of_eventually_mem (.of_forall hS) (.of_forall fun q hq ↦ ?_)
    have h1 : ∀ᶠ n in atTop, ∀ s : Fin N, (ErrorTest (M' n) ε₂ b (l s) (c s.rev) q.1 ∧
        IsReplaced (M' n) B (c s.rev) (l s + 2) q.1 (q.2 s)) → ∃ᶠ n in atTop,
          ErrorTest (M' n) ε₂ b (l s) (c s.rev) q.1 ∧
          IsReplaced (M' n) B (c s.rev) (l s + 2) q.1 (q.2 s) := by
      refine eventually_all.2 fun s ↦ ?_
      by_cases h : ∃ᶠ n in atTop, ErrorTest (M' n) ε₂ b (l s) (c s.rev) q.1 ∧
          IsReplaced (M' n) B (c s.rev) (l s + 2) q.1 (q.2 s)
      · exact .of_forall fun _ _ ↦ h
      · exact (not_frequently.1 h).mono fun n h1 h2 ↦ (h1 h2).elim
    filter_upwards [h1] with n hn
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨h2, h3, h4⟩ := hnot
    have h2' : N ≤ 6 * _ := not_lt.1 h2
    have h3' : 100 * _ ≤ N := not_lt.1 h3
    have h4' : 100 * _ ≤ N := not_lt.1 h4
    rw [← card_filter_rev N fun j ↦ ¬ ErrorTest (M' n) ε₂ b (blockScale b g j) (c j) q.1] at h3'
    rw [← card_filter_rev N fun j ↦ t < upperShellSize γ (c j) (blockScale b g j) q.1] at h4'
    have hq' : 50 * _ < 7 * N := hq
    have hsub : (Finset.univ.filter fun s : Fin N ↦ q.2 s ∈ 𝒜 (c s.rev) (l s) ∧
        IsReplaced (M' n) B (latticePt (l s) (cellOf (l s) (latticePt L (cellOf L x)))) (l s + 2) q.1
          (q.2 s)) ⊆ (Finset.univ.filter fun s : Fin N ↦ upperShellSize γ (c s.rev) (l s) q.1 ≤ t ∧
      q.2 s ∈ 𝒜 (c s.rev) (l s) ∧ ∃ᶠ n in atTop, ErrorTest (M' n) ε₂ b (l s) (c s.rev) q.1 ∧
        IsReplaced (M' n) B (c s.rev) (l s + 2) q.1 (q.2 s)) ∪
        ((Finset.univ.filter fun s : Fin N ↦ ¬ ErrorTest (M' n) ε₂ b (blockScale b g s.rev) (c s.rev) q.1) ∪
          (Finset.univ.filter fun s : Fin N ↦ t < upperShellSize γ (c s.rev) (blockScale b g s.rev) q.1)) := by
      intro s hs
      obtain ⟨-, h5, h6⟩ := Finset.mem_filter.1 hs
      rw [hcell] at h6
      by_contra hns
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not,
        not_lt] at hns
      exact hns.1 ⟨hns.2.2, h5, hn s ⟨hns.2.1, h6⟩⟩
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have hne : Nonempty (Fin N → ℤ → ShellField d) := (nonempty_of_isProbabilityMeasure μ).map Prod.snd
  have hfib := measure_le_two_mul hfst (A := A') (S := {ω | 50 * {j ∈ Finset.range N |
      HasCopy M v (𝒜 (c j) (blockScale b g j)) b ε₂ t B (c j) (blockScale b g j) ω}.card < 7 * N})
    fun ω hω y ↦ ?_
  · refine hfib.trans ((mul_le_mul_right hA 2).trans_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two, mul_assoc 2]
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 50 ?_) hω
    rw [← card_filter_rev N fun j ↦ HasCopy M v (𝒜 (c j) (blockScale b g j)) b ε₂ t B (c j)
      (blockScale b g j) ω]
    refine Finset.card_le_card (Finset.monotone_filter_right _ fun s _ hs ↦ ?_)
    obtain rfl := hM.1
    exact ⟨hs.1, y s, hs.2⟩

end ScalarMultifractal.One.Doubling
