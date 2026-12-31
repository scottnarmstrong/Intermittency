module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Root.Defs.Expansion
public import ScalarMultifractal.One.Diff.Core.ClaimB
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferB.Shells
import IntermittentField.Exponents.Maximal.Sigma
import ScalarMultifractal.One.Blocks.Scales
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Core.Weight

/-! # The local failures of the test (T1) as core events

Source: `sections/14b-one.tex:373-374`, (B2) and (B3), `:482`, `:505`. The event that more than `M'/8` blocks of a
super-block have a large local variable depends on the point through the buffer cell, reads the shells outside this
cell or above its scale, and reads only shells near the cell of scale `ℓ_t - 2`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

open Classical in
/-- The event of (B3): more than `M'/8` blocks `j ∈ J_t` have `Ξ^loc_k > v` or `Ψ^loc_k > v` at a scale of their
test. -/
@[expose] def localFail [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (v : ℝ) (t : ℕ) (x : Vec d) :
    Set (ℤ → ShellField d) :=
  {ω | ((G.blocks t).card : ℝ) / 8 < ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
    ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω).card}

theorem localFail_congr [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (v : ℝ) (t : ℕ) {x y : Vec d}
    (h : cellOf (G.buf t) x = cellOf (G.buf t) y) : localFail M γ G v t x = localFail M γ G v t y := by
  have h1 : cellCentre (G.buf t) x = cellCentre (G.buf t) y := by rw [cellCentre, h, cellCentre]
  classical
  have h2 (k : ℤ) : xiLoc M G t k x = xiLoc M G t k y := by rw [xiLoc, h1, xiLoc]
  have h3 (k : ℤ) : psiLoc γ G t k x = psiLoc γ G t k y := by rw [psiLoc, h1, psiLoc]
  ext ω
  have h4 : ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
      ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω) =
      (G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
        ENNReal.ofReal v < xiLoc M G t k y ω ∨ ENNReal.ofReal v < psiLoc γ G t k y ω :=
    Finset.filter_congr fun j _ ↦ by simp only [h2, h3]
  rw [localFail, localFail, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h4]

private theorem measurableSet_localFail_of [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (v : ℝ) (t : ℕ)
    (x : Vec d) {m : MeasurableSpace (ℤ → ShellField d)}
    (h : ∀ j ∈ G.blocks t, ∀ k ∈ G.scales j, Measurable (xiLoc M G t k x) ∧ Measurable (psiLoc γ G t k x)) :
    MeasurableSet (localFail M γ G v t x) := by
  classical
  have h1 (j : ℕ) (hj : j ∈ G.blocks t) : MeasurableSet {ω | ∃ k ∈ G.scales j,
      ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω} := by
    have he : {ω | ∃ k ∈ G.scales j, ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω} =
        ⋃ k ∈ G.scales j, ({ω | ENNReal.ofReal v < xiLoc M G t k x ω} ∪
          {ω | ENNReal.ofReal v < psiLoc γ G t k x ω}) := by
      ext ω; simp
    rw [he]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k hk ↦
      ((h j hj k hk).1 measurableSet_Ioi).union ((h j hj k hk).2 measurableSet_Ioi)
  exact measurableSet_lt measurable_const (measurable_from_nat.comp (measurable_card_filter (G.blocks t) h1))

/-- The supremum of a shell of scale above `l` is measurable for the shells above `l`. -/
private theorem measurable_countZeta_sigmaGT (M : ABKModel d) (γ : ℝ) (T : Finset ℤ) (w : Vec d) {k m l : ℤ}
    (hm : l < m) : Measurable[sigmaGT M l] fun ω ↦ countZeta γ T ω w k m := by
  have h1 : Measurable fun j : ShellField d ↦ countShellSup γ m (cube (pathCentre T k w) k) j := by
    have h2 (j : ShellField d) : countShellSup γ m (cube (pathCentre T k w) k) j =
        shellSize γ m (cube (pathCentre T k w) k) j := by
      simp only [countShellSup, shellSize, ENNReal.mul_iSup]
      refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      rfl
    simp only [h2]
    exact Weighted.measurable_shellSize_of_eval γ m (cube_isDomain _ k).1 subset_rfl (j := fun j ↦ j)
      fun x _ a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (ShellField.measurable_eval x))
  have h3 : MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω m) inferInstance ≤ sigmaGT M l := by
    unfold sigmaGT completion
    exact le_sup_of_le_left (le_iSup₂_of_le m hm le_rfl)
  exact h1.comp (Measurable.of_comap_le h3)

/-- **(B2), the exterior.** -/
theorem measurableSet_localFail_exterior [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (v : ℝ) (t : ℕ)
    (x : Vec d) : MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (localFail M γ G v t x) := by
  set w := cellCentre (G.buf t) x
  refine @measurableSet_localFail_of d _ M γ G v t x (_) fun j hj k hk ↦ ⟨?_, ?_⟩
  · refine measurable_xiPart M _ w _ k fun ι hι _ ↦ ?_
    have hι : G.buf t + 2 ≤ ι := hι
    have hsub : siteAnnulus w ι ⊆ (cube w (G.buf t))ᶜ := fun z hz hz' ↦ by
      have h1 := hz.1
      have h2 := mem_cube_iff_norm_sub_lt.1 hz'
      have h3 : (3 : ℝ) ^ G.buf t ≤ (3 : ℝ) ^ (ι - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
      have h4 : (0 : ℝ) < (3 : ℝ) ^ G.buf t := by positivity
      linarith
    rcases le_total (G.buf t) (ι - separationDepth d) with h | h
    · exact (le_sup_right : _ ≤ sigmaGT M _ ⊔ sigmaLE M (ι - separationDepth d) (siteAnnulus w ι)).trans
        (exmax_sigma_le M h hsub)
    · exact (Weighted.wtSigmaLE_mono M h hsub).trans le_sup_right
  · exact measurable_psiPart γ _ w _ k fun i hi ↦
      (measurable_countZeta_sigmaGT M γ _ w (by have := hi.1; lia)).mono le_sup_left le_rfl

/-- **(B2), the interior.** -/
theorem measurableSet_localFail_interior [NeZero d] (M : ABKModel d) (γ : ℝ) (G : BlockGrid) (hs1 : 1 ≤ G.s₁)
    (hs : G.s₁ ≤ G.M) (v : ℝ) (t : ℕ) (x : Vec d) :
    MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))]
      (localFail M γ G v t x) := by
  have hsH : (3 : ℤ) ≤ G.s₁ * G.H := by
    exact_mod_cast (show 3 ≤ G.H by simp [BlockGrid.H]).trans (Nat.le_mul_of_pos_left _ hs1)
  have h3 : (3 : ℝ) ^ (G.top t - 1) = 3 * (3 : ℝ) ^ (G.top t - 2) := by
    rw [show G.top t - 1 = G.top t - 2 + 1 by ring, zpow_add_one₀ three_ne_zero]; ring
  -- a point of a smaller cell of `x` is near the centre of the cell of scale `ℓ_t - 2`
  have hnear {n : ℤ} (hn : n ≤ G.top t - 2) :
      ‖cellCentre n x - cellCentre (G.top t - 2) x‖ < (3 : ℝ) ^ (G.top t - 2) / 2 := by
    refine mem_cube_iff_norm_sub_lt.1 (Blocks.cube_cellOf_subset hn x (mem_cube_iff_norm_sub_lt.2 ?_))
    rw [cellCentre, sub_self, norm_zero]; positivity
  refine @measurableSet_localFail_of d _ M γ G v t x (_) fun j hj k hk ↦ ?_
  have hk4 : k + 4 ≤ G.top t := by
    have h1 := G.test_le_top hj
    have h2 := (Set.mem_Icc.1 hk).2
    lia
  refine ⟨measurable_xiPart M _ _ _ k fun ι _ hιk ↦ Weighted.wtSigmaLE_mono M (by lia) fun z hz ↦
    mem_cube_iff_norm_sub_lt.2 ?_, measurable_psiPart γ _ _ _ k fun i hi ↦
      measurable_countZeta_sigmaLE M γ _ _ hi.2 fun z hz ↦ mem_cube_iff_norm_sub_lt.2 ?_⟩
  · have h1 := hz.2
    have h2 := hnear (n := G.buf t) (by have := G.buf_le_top (t := t) hs; lia)
    have h4 : (3 : ℝ) ^ (ι + 1) ≤ (3 : ℝ) ^ (G.top t - 3) := zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h5 : (3 : ℝ) ^ (G.top t - 2) = 3 * (3 : ℝ) ^ (G.top t - 3) := by
      rw [show G.top t - 2 = G.top t - 3 + 1 by ring, zpow_add_one₀ three_ne_zero]; ring
    have h6 := norm_sub_le_norm_sub_add_norm_sub z (cellCentre (G.buf t) x) (cellCentre (G.top t - 2) x)
    have h7 : (0 : ℝ) < (3 : ℝ) ^ (G.top t - 3) := by positivity
    rw [h3]; linarith
  · rw [pathCentre_marks G hj hk] at hz
    have h1 := mem_cube_iff_norm_sub_lt.1 hz
    have h2 := hnear (n := G.test j) (by have := G.test_le_top hj; lia)
    have h4 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (G.top t - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h6 := norm_sub_le_norm_sub_add_norm_sub z (cellCentre (G.test j) x) (cellCentre (G.top t - 2) x)
    have h7 : (0 : ℝ) < (3 : ℝ) ^ (G.top t - 2) := by positivity
    rw [h3]; linarith

end ScalarMultifractal.One.Diff.Core
