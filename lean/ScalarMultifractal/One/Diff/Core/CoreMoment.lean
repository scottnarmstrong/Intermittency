module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.TraceSum
public import ScalarMultifractal.One.Diff.Moments.Annulus
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Zero.Cells.Seq
import ScalarMultifractal.One.Diff.Core.CoreStep
import ScalarMultifractal.One.Diff.Core.LadderStep
import ScalarMultifractal.One.Diff.Core.TopMass

/-! # The core moment (Section 14.2, Step 6)

Source: `sections/14b-one.tex:492-531`, display `e.dif4.core`: `E_s ≤ C₂^{1/2} e^λ (3/2)^{s-1}` for `1 ≤ s ≤ T`, for
a family of events `F t x` which depends on `x` through the buffer cell, reads the shells outside this cell and the
shells of scale at most `ℓ_t` near the cell of scale `ℓ_t - 2`, and is rare in each such cell. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The first super-block: `E_1 ≤ e^λ C₂^{1/2}`. -/
private theorem lintegral_coreTrace_one_le {d : ℕ} [NeZero d] (M : ABKModel d) {C₂ lam : ℝ} (hC₂ : 0 ≤ C₂)
    (hlam : 0 ≤ lam) (h2 : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂)
    (E : Set (ℤ → ShellField d)) (G : BlockGrid) (d₁ : ℕ) (F : ℕ → Vec d → Set (ℤ → ShellField d)) :
    ∫⁻ ω, E.indicator 1 ω * coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (Real.sqrt C₂ * Real.exp lam) := by
  have h1 : 1 + ENNReal.ofReal (Real.exp lam - 1) = ENNReal.ofReal (Real.exp lam) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith [Real.add_one_le_exp lam])]
    congr 1; ring
  have h3 (ω : ℤ → ShellField d) : E.indicator 1 ω * coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F 1 ω ≤
      ENNReal.ofReal (Real.exp lam) * viscousMeasure M ω none (cube 0 0) := by
    refine (mul_le_of_le_one_left zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) ω)).trans ?_
    refine (lintegral_mono fun x ↦ (coreWeight_le_pow 1 x ω).trans_eq (by rw [pow_one, h1])).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono (TwoLevel.chainA_cube_subset 0 (by norm_num))) _
  have hm := measurable_viscousMeasure M (measurableSet_cube (0 : Vec d) 0) subset_rfl
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul _ hm, mul_comm (Real.sqrt C₂), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have h4 := lintegral_indicator_mul_le (P := completedLaw M) (@MeasurableSet.univ _ (completedSigma M)) (V := fun ω ↦
    viscousMeasure M ω none (cube 0 0)) hm.aemeasurable
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h4
  refine (lintegral_mono fun ω ↦ ?_).trans (h4.trans ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_))
  · rw [Set.indicator_univ, Pi.one_apply, one_mul]
  · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]

/-- **The core moment**, display `e.dif4.core`, for a general family `F` of core events. -/
theorem exists_core_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C₂ γ₀ : ℝ, 0 ≤ C₂ ∧ 0 < γ₀ ∧
    ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ H₀ : ℕ, γ * H₀ * Real.log 3 ≤ 1 / 20 →
    ∀ A lam : ℝ, 0 ≤ A → 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)), G.H = H₀ → M₀ ≤ G.M → d₁ + 4 ∣ G.M →
    10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    (∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x)) →
    (∀ t, 1 ≤ t → ∀ z ∈ cellIndex d (G.top t - 2) (-2),
      ∫⁻ ω, ∑ I ∈ cubeCells z (G.top t - 2) (G.top t - 2 - (G.M * G.H : ℕ)) (by lia),
        (cellFail F t I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * (G.M * G.H : ℕ) : ℝ) * Real.exp (-(G.M / 2)))) →
    ∀ T : ℕ, molecularRatio M.nu γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength κ γ : ℝ)⁻¹ →
    (∀ t, 1 ≤ t → t < T →
      sigmaBar M (G.top (t + 1)) ≤ 4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar M (G.top t)) →
    ∀ s, 1 ≤ s → s ≤ T → ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F s ω ∂completedLaw M ≤
      ENNReal.ofReal ((3 / 2) ^ (s - 1) * (Real.sqrt C₂ * Real.exp lam)) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_core_step d hd hcstar hκ
  obtain ⟨cA, C₂, γ₂, hcA, hC₂, hγ₂, H₂⟩ := exists_top_mass d hd cstar hcstar
  refine ⟨C₂, min γ₁ γ₂, hC₂, lt_min hγ₁ hγ₂,
    fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ H₀ hH₀ A lam hA hlam ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨M₁, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle.1 c₂ hc₂ H₀ hH₀ A lam hA hlam
  obtain ⟨_, H₂⟩ := H₂ d₁ (d₁ + 4) (by lia) c₂ hc₂
  refine ⟨M₁, fun M hM hrot G F hH hMG hdvd hs10 hs10' hF hFe hFl hsum T hmol hσ s hs hsT ↦ ?_⟩
  induction s, hs using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, one_mul]
    exact lintegral_coreTrace_one_le M hC₂ hlam (H₂ γ hγ hle.2 M hM hrot).1 _ G d₁ F
  | succ n hn ih =>
    have htop : G.top n - 2 - ((G.M * G.H : ℕ) : ℤ) + 2 = G.top (n + 1) := by
      rw [BlockGrid.top, BlockGrid.top]; push_cast; ring
    have hscale : -(G.r : ℤ) - (2 * d + 1) * T * (G.M * G.H : ℕ) - 2 ≤
        G.top n - 2 - ((G.M * G.H : ℕ) : ℤ) - (2 * d * (G.M * G.H) : ℕ) := by
      have h1 : (n + 1 + 2 * d : ℤ) ≤ (2 * d + 1) * T := by
        have : (0 : ℤ) ≤ 2 * d * (T - 1) := by have : (1 : ℤ) ≤ T := by lia
                                               exact mul_nonneg (by positivity) (by lia)
        linarith [show ((n : ℤ) + 1) ≤ T by lia]
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ ((G.M * G.H : ℕ) : ℤ) by positivity)
      rw [BlockGrid.top]; push_cast at h2 ⊢; linarith
    have hstep := H₁ M hM hrot G F hH hMG hdvd hs10 hs10' hF hFe hFl n (G.top n - 2) (G.M * G.H) hn rfl rfl
      ((zcells_molecularRatio_mono hγ hcstar.1 hscale).trans (by rw [sub_add_cancel]; exact hmol))
      (by rw [htop, sub_add_cancel]; exact hσ n hn (by lia)) (hsum n hn)
    refine hstep.trans ((mul_le_mul_right (ih (by lia)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, Nat.add_sub_cancel]

end ScalarMultifractal.One.Diff.Core
