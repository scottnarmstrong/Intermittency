module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.FreshFail
public import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Diff.Core.CoreMoment

/-! # The core moment for the core indicator (Section 14.2, Step 6)

Source: `sections/14b-one.tex:492-531`, display `e.dif4.core`, for the core event of a super-block: more than `M'/8` of
its blocks have `V_j ⊄ U_j`, or an event `E` in place of the failure of Test 1, or a large local variable of (B3). The
two hypotheses on `E` are the `σ`-algebra of Test 1 and the count of its failures over nested blocks. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Blocks
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The events `E` at the cells of the blocks along the address of `x`. -/
@[expose] noncomputable def blockEvent {d : ℕ} (G : BlockGrid) (E : ℤ → Vec d → Vec d → Set (ℤ → ShellField d))
    (j : ℕ) (x : Vec d) : Set (ℤ → ShellField d) :=
  E (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x)

/-- The probability of the event of (B3), for `γ` small. -/
private theorem exists_localFail_le (d : ℕ) [NeZero d] {cstar v : ℝ} (hcstar : 0 < cstar) (hv : 0 < v) (b : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (G : BlockGrid), G.b = b → 10 * G.s₁ ≤ G.M → ∀ (t : ℕ) (x : Vec d),
        completedLaw M (localFail M γ G v t x) ≤ ENNReal.ofReal (2 * Real.exp (-(G.M / 2))) := by
  classical
  obtain ⟨cW, γ₀, hcW, hγ₀, H⟩ := exists_claimB_three d hcstar hv b
  refine ⟨min γ₀ cW, lt_min hγ₀ hcW, fun γ M hM hrot hγ G hG hs t x ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  refine (Measure.completion_apply M.P.toMeasure _).trans_le ?_
  refine (H γ M hM hrot (hγ.trans (min_le_left _ _)) G hG hs t x).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
  have hm := Nat.cast_nonneg (α := ℝ) G.M
  rw [le_div_iff₀ hγ0]
  nlinarith [hγ.trans (min_le_right _ _)]

open Classical in
/-- **The core moment**, display `e.dif4.core`. -/
theorem exists_coreFail_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (C₂ : ℝ) (g₀ : ℕ), 0 ≤ C₂ ∧ ∀ (b : ℕ) (v : ℝ), 0 < v → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ g : ℕ, g₀ ≤ g → γ * (b + g + 3 : ℕ) * Real.log 3 ≤ 1 / 20 →
    ∀ lam : ℝ, 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid), G.b = b → G.g = g → M₀ ≤ G.M → d₁ + 4 ∣ G.M → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    ∀ (J s₀ : ℕ), 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀ → ∀ E : ℤ → Vec d → Vec d → Set (ℤ → ShellField d),
    (∀ t, ∀ j ∈ G.blocks t, ∀ x,
      MeasurableSet[sigmaLE M (G.test j - s₀) (windowRegion G J s₀ j x)] (blockEvent G E j x)) →
    (∀ (k : ℕ) (r : Fin k → ℤ) (q ρ : Fin k → Vec d),
      (∀ j j', j < j' → r j' ≤ r j ∧ cube (q j') (r j') ⊆ cube (ρ j) (r j - 1)) → ∀ n : ℕ,
      M.P.toMeasure {ω | n ≤ (Finset.univ.filter fun j ↦ ω ∈ E (r j) (q j) (ρ j)).card} ≤
        2 ^ k * ENNReal.ofReal (Real.exp (-16)) ^ n) →
    ∀ T : ℕ, molecularRatio M.nu γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength κ γ : ℝ)⁻¹ →
    (∀ t, 1 ≤ t → t < T →
      sigmaBar M (G.top (t + 1)) ≤ 4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar M (G.top t)) →
    ∀ s, 1 ≤ s → s ≤ T → ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ (coreFail M γ G v (blockEvent G E)) s ω ∂completedLaw M ≤
      ENNReal.ofReal ((3 / 2) ^ (s - 1) * (Real.sqrt C₂ * Real.exp lam)) := by
  obtain ⟨C₂, γ₁, hC₂, hγ₁, H₁⟩ := exists_core_moment d hd hcstar hκ
  obtain ⟨g₀, H₂⟩ := exists_geomFail_sum_le d
  refine ⟨C₂, g₀, hC₂, fun b v hv ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, H₃⟩ := exists_localFail_le d hcstar.1 hv b
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ g hg hgH lam hlam ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨M₀, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle.1 c₂ hc₂ (b + g + 3) hgH 4 lam (by norm_num) hlam
  refine ⟨max M₀ 10, fun M hM hrot G hGb hGg hMG hdvd hs hs' J s₀ hJ E hEm hEc T hmol hσ ↦ ?_⟩
  have hs1 : 1 ≤ G.s₁ := by have := (le_max_right _ _).trans hMG; lia
  have hE1 (t : ℕ) (j : ℕ) (hj : j ∈ G.blocks t) (x y : Vec d) (h : cellOf (G.buf t) x = cellOf (G.buf t) y) :
      blockEvent G E j x = blockEvent G E j y := by
    rw [blockEvent, blockEvent, cellCentre_eq_of_buf hj h (by lia), cellCentre_eq_of_buf hj h le_rfl]
  have hE2 (t : ℕ) (x : Vec d) (j : ℕ) (hj : j ∈ G.blocks t) :=
    sigmaLE_windowRegion_le_exterior M hJ hj x _ (hEm t j hj x)
  refine H₁ M hM hrot G _ (by rw [BlockGrid.H, hGb, hGg]) ((le_max_left _ _).trans hMG) hdvd hs hs'
    (coreFail_congr hE1) (fun t x ↦ measurableSet_coreFail_exterior (hE2 t x))
    (fun t x ↦ measurableSet_coreFail_interior hs1 (by lia) fun j hj ↦
      sigmaLE_windowRegion_le_interior M hJ hj x _ (hEm t j hj x))
    (fun t _ z _ ↦ sum_coreFail_le hE1 hE2 hs1 (H₂ G (hGg ▸ hg) hs1 hs M t z) (fun x ↦ ?_)
      (H₃ γ M hM hrot hle.2 G hGb hs t)) T hmol hσ
  refine (Measure.completion_apply M.P.toMeasure _).trans_le ?_
  exact measure_countFail_le M.P.toMeasure hs hEc t x

end ScalarMultifractal.One.Diff.Core
