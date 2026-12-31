module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Compact
public import ScalarMultifractal.One.Blocks.Scales
public import ScalarMultifractal.One.Blocks.Tests
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.One.Blocks.ErrorCount
import ScalarMultifractal.One.Blocks.FreshTest
import ScalarMultifractal.One.Blocks.ShellCount
import ScalarMultifractal.One.Blocks.Sums

/-! # The count of the successful blocks (Section 14.1, Step 2c)

Source: `sections/14b-one.tex:66-85`, display `e.one0.count`. The three tests fail in more than
`k/16` of the `k` blocks of a cell with probabilities at most `e^{-k}`, `2e^{-k}` and `e^{-k}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

private theorem blockScale_sub {b g j j' : ℕ} (h : j < j') :
    blockScale b g j' + (b + g + 3 : ℕ) ≤ blockScale b g j := by
  have h1 : ((j : ℤ) + 1) * (b + g + 3 : ℕ) ≤ j' * (b + g + 3 : ℕ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  simp only [blockScale, blockTop]
  linarith only [h1]

open Classical in
/-- **The count of the successful blocks**, display `e.one0.count`. The constants `β`, `J` and `s₀`
come first, then `g`, `b`, `η`, `ε₂`, and the threshold on `γ` last; the compact set `Z` depends on the
law, on `S` and on `γ`, but not on `ν`. For every `ν > 0`, `k` and point `x`, more than `3k/16` of the
blocks of the cell of `x` are not successful at `ν` with probability at most `4e^{-k}`. -/
theorem exists_success_count (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (β : ℝ) (J s₀ : ℕ), 0 < β ∧ 0 < J ∧ 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ ∧
      ∀ (g b : ℕ), s₀ ≤ b → ∀ η ε₂ : ℝ, 0 < η → 0 < ε₂ → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      ∃ Z : Set (VectorMeasure (Vec d) (Mat d)), Z ⊆ Set.range (fun ω ↦ dimRestrict S (μ ω) (hμ ω)) ∧
        IsWeakSeqCompact Z ∧ ∀ (ν : {v : ℝ // 0 < v}) (k : ℕ) (x : Vec d),
        M.P.toMeasure {ω | 3 * k < 16 * (Finset.univ.filter fun j : Fin k ↦ ¬ IsSuccessful
          { M with nu := ν.1, nu_pos := ν.2 } S μ hμ Z β η ε₂ J s₀ b (blockScale b g j)
            (latticePt (blockScale b g j) (cellOf (blockScale b g j) x))
            (latticePt (blockScale b g j - 1) (cellOf (blockScale b g j - 1) x)) ω).card} ≤
          ENNReal.ofReal (4 * Real.exp (-k)) := by
  obtain ⟨β, hβ, H₁⟩ := exists_fresh_failures d hd cstar hcstar
  obtain ⟨J, hJ, H₁⟩ := H₁ (Real.exp (-64)) (Real.exp_pos _)
  obtain ⟨s₀, hs₀⟩ := pow_unbounded_of_one_lt (45 * Real.sqrt d * J) (by norm_num : (1 : ℝ) < 3)
  refine ⟨β, J, s₀, hβ, hJ, hs₀.le, fun g b hb η ε₂ hη hε₂ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ η hη
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_shellTest_failures d cstar hcstar.1 J s₀ hs₀.le η hη
    (Real.exp (-64)) (Real.exp_pos _)
  obtain ⟨γ₃, hγ₃, H₃⟩ := exists_errorTest_count d hd hcstar.1 hε₂ b g (A := 16) (by norm_num)
    (K := 2 * b + 5) (by linarith only [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun γ hγ hle M hM hrot μ hE hμ S hS half ↦ ?_⟩
  obtain ⟨Z, hZr, hZc, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hE hμ S hS half
  refine ⟨Z, hZr, hZc, fun ν k x ↦ ?_⟩
  let M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk16 : (k : ℝ) ≤ 16 * (k / 16 + 1 : ℕ) := by exact_mod_cast (by lia)
  have hk32 : (k : ℝ) ≤ 32 * ((k / 16 + 2) / 2 : ℕ) := by exact_mod_cast (by lia)
  let r (j : Fin k) : ℤ := blockScale b g j
  let q (j : Fin k) : Vec d := latticePt (r j) (cellOf (r j) x)
  let ρ (j : Fin k) : Vec d := latticePt (r j - 1) (cellOf (r j - 1) x)
  have hsep (j j' : Fin k) (h : j < j') := blockScale_sub (b := b) (g := g) (Fin.lt_def.1 h)
  have h₁ := ((H₁ ν s₀).2 hs₀.le k r q ρ (fun j j' h ↦ ⟨by have := hsep j j' h; simp only [r]; lia,
    cube_cellOf_subset (by have := hsep j j' h; simp only [r]; lia) x⟩) (k / 16 + 1)).trans
      (two_pow_mul_exp_pow_le (b := k) (by linarith only [hk16]))
  have h₂ := (H₂ γ M' hM (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) k r
    (fun j ↦ cellOf (r j) x) ρ x (fun j ↦ by
      have : (0 : ℤ) ≤ (j : ℕ) * (b + g + 3 : ℕ) := by positivity
      simp only [r, blockScale, blockTop]; lia) (fun j j' h ↦ by have := hsep j j' h; simp only [r]; lia)
    (fun j ↦ Cells.mem_closure_cube_cellOf _ x) ((k / 16 + 2) / 2)).trans
      (mul_le_mul_right (two_pow_mul_exp_pow_le (b := k) (by linarith only [hk32])) 2)
  have h₃ : M'.P.toMeasure {ω | k < 16 * (Finset.univ.filter fun j : Fin k ↦
      ¬ ErrorTest M' ε₂ b (r j) (q j) ω).card} ≤ ENNReal.ofReal (Real.exp (-k)) := by
    refine (measure_mono fun ω hω ↦ ?_).trans ((H₃ γ M' hM hrot
      (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) x k).trans (ENNReal.ofReal_le_ofReal ?_))
    · rwa [Set.mem_ofPred_eq, ← card_filter_fin k fun j ↦ ¬ ErrorTest M' ε₂ b (blockScale b g j)
        (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) ω]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h : 2 * ((b : ℝ) + 2) ≤ Real.exp (2 * (b + 2) * k) :=
        (le_mul_of_one_le_right (by positivity) hk1).trans
          (by linarith only [Real.add_one_le_exp (2 * ((b : ℝ) + 2) * k)])
      refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_))
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hc hω
    have hcard := (Finset.card_le_card (s := Finset.univ.filter fun j ↦
        ¬ IsSuccessful M' S μ hμ Z β η ε₂ J s₀ b (r j) (q j) (ρ j) ω)
      (t := ((Finset.univ.filter fun j ↦ ¬ FreshTest M' S μ hμ Z β η J s₀ (r j) (q j) (ρ j) ω) ∪
        Finset.univ.filter fun j ↦ ¬ ShellTest M' η J s₀ (r j) (q j) (ρ j) ω) ∪
        Finset.univ.filter fun j ↦ ¬ ErrorTest M' ε₂ b (r j) (q j) ω) fun j hj ↦ by
          rw [← Finset.filter_or, ← Finset.filter_or, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have := (Finset.mem_filter.1 hj).2
          rw [IsSuccessful] at this
          tauto).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h1 := hc.1.1
    have h2 := hc.1.2
    have h3 := hc.2
    lia
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
    congr 1
    ring

end ScalarMultifractal.One.Blocks
