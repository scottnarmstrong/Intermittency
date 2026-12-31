module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.RungSum
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.One.Diff.Core.FirstRung
import ScalarMultifractal.One.Diff.Core.RungBounds
import ScalarMultifractal.One.Diff.Core.StepConstants
import ScalarMultifractal.One.Diff.Core.StepSplit
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # One step of the core induction (Section 14.2, Step 6)

Source: `sections/14b-one.tex:497-531`: `E_s ≤ (3/2) E_{s-1}`, for `M` large. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

/-- The bound for the rung `0`. -/
private theorem first_constant {a b p e S w Q m : ℝ} (h : 0 ≤ a * b * Q * S)
    (hp : p ≤ Real.exp (m / 20)) (he : e = Real.exp (-(m / 2 / 5))) (hw0 : 0 ≤ w) (hw : w ≤ Real.exp (m / 40)) :
    a * (b * p * e * S * w * Q) ≤ a * (b * Q) * S * Real.exp (-(1 / 40 * m)) := by
  have h1 : p * w * e ≤ Real.exp (-(1 / 40 * m)) := by
    calc _ ≤ Real.exp (m / 20) * Real.exp (m / 40) * Real.exp (-(m / 2 / 5)) := by rw [he]; gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = a * b * Q * S * (p * w * e) := by ring
    _ ≤ a * b * Q * S * Real.exp (-(1 / 40 * m)) := mul_le_mul_of_nonneg_left h1 h
    _ = _ := by ring

/-- **The event that the rung `0` is good.** -/
private theorem exists_firstRung_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ H₀ : ℕ, γ * H₀ * Real.log 3 ≤ 1 / 20 →
    ∀ A lam : ℝ, 0 ≤ A → 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)), G.H = H₀ → M₀ ≤ G.M →
    G.s₁ ≤ G.M → 1 ≤ G.s₁ →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    (∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x)) →
    ∀ (n : ℕ) (L : ℤ) (N : ℕ), 1 ≤ n → L = G.top n - 2 → N = G.M * G.H →
    G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    (∀ z ∈ cellIndex d L (-2), ∫⁻ ω, ∑ I ∈ cubeCells z L (L - N) (by lia),
        (cellFail F n I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-(G.M / 2)))) →
    ENNReal.ofReal (Real.exp lam - 1) * ∑ z ∈ (finite_cellIndex d L (-2)).toFinset,
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          (coreWeight (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n (latticePt L z) ω *
            {_ω | deepMask G d₁ n (latticePt L z)}.indicator 1 ω *
          ((goodRung M γ d₁ (latticePt L z) ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M)
              (rung (G.top n) d₁ 0)).indicator 1 ω *
            ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I *
              (cellFail F n I).indicator 1 ω)) ∂completedLaw M ≤
      ENNReal.ofReal (1 / 8) * ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n ω ∂completedLaw M := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_firstRung_sum_le d hd hcstar hκ
  refine ⟨γ₁, hγ₁, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ H₀ hH₀ A lam hA hlam ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle c₂ hc₂
  have ha0 : 0 ≤ Real.exp lam - 1 := by linarith [Real.add_one_le_exp lam]
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (eventually_mul_ladderSize_le hc₂ (q := 1 / 40) (ε := 1 / 8) (by norm_num)
    (by norm_num) ((Real.exp lam - 1) * (C₁ * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (d * (d₁ + 4)))) 30)
  refine ⟨M₂, fun M hM hrot G F hH hMG hs hs1 hF hFe hFl n L N hn hL hN htop hmol hσ hsum ↦ ?_⟩
  have hKh : 0 ≤ shellThreshold c₂ G.M := Real.sqrt_nonneg _
  have hT0 := H₁ M hM hrot G F (ENNReal.ofReal (Real.exp lam - 1)) hs hs1 hF hFe hFl n L N hn hL hN
    htop hmol hσ A (G.M / 2) hA hsum ((G.M : ℝ) ^ 2) (sq_nonneg _)
  have hS0 := (ladderSize_pos c₂ G.M).le
  refine (mul_le_mul_right hT0 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha0]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((first_constant (m := G.M)
    (S := ladderSize c₂ G.M ^ 30) (by positivity) ?_ rfl (Real.exp_pos _).le
      (exp_mul_sq_le_of_le_shellThreshold hc₂ hKh le_rfl)).trans (hM₂ G.M hMG))) _
  rw [hN]
  exact three_rpow_mul_le_exp (by rw [hH]; exact hH₀) G.M

/-- **One step of the core induction**: `E_{n+1} ≤ (3/2) E_n`. -/
theorem exists_core_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ H₀ : ℕ, γ * H₀ * Real.log 3 ≤ 1 / 20 →
    ∀ A lam : ℝ, 0 ≤ A → 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (G : BlockGrid) (F : ℕ → Vec d → Set (ℤ → ShellField d)), G.H = H₀ → M₀ ≤ G.M → d₁ + 4 ∣ G.M →
    10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    (∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y) →
    (∀ t x, MeasurableSet[sigmaGT M (G.buf t) ⊔
      sigmaLE M (G.buf t) (cube (cellCentre (G.buf t) x) (G.buf t))ᶜ] (F t x)) →
    (∀ t x, MeasurableSet[sigmaLE M (G.top t) (cube (cellCentre (G.top t - 2) x) (G.top t - 1))] (F t x)) →
    ∀ (n : ℕ) (L : ℤ) (N : ℕ), 1 ≤ n → L = G.top n - 2 → N = G.M * G.H →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    (∀ z ∈ cellIndex d L (-2), ∫⁻ ω, ∑ I ∈ cubeCells z L (L - N) (by lia),
        (cellFail F n I).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-(G.M / 2)))) →
    ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F (n + 1) ω ∂completedLaw M ≤
      ENNReal.ofReal (3 / 2) * ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F n ω ∂completedLaw M := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_firstRung_bound d hd hcstar hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_rungs_bound d hd hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂,
    fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ H₀ hH₀ A lam hA hlam ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨M₁, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle.1 c₂ hc₂ H₀ hH₀ A lam hA hlam
  obtain ⟨M₂, H₂⟩ := H₂ d₁ hd₁ c₂ hc₂ lam hlam
  refine ⟨max (max M₁ M₂) (max 20 (4 * (2 * d₁ + 7))),
    fun M hM hrot G F hH hMG hdvd hs10 hs10' hF hFe hFl n L N hn hL hN hmol hσ hsum ↦ ?_⟩
  simp only [max_le_iff] at hMG
  obtain ⟨⟨hMa, hMb⟩, hMd, hMe⟩ := hMG
  obtain ⟨J, hJ1, hJtop, hJN⟩ := exists_last_rung G hdvd hMe hn
  have hs : G.s₁ ≤ G.M := by lia
  have hs1 : 1 ≤ G.s₁ := by lia
  have hrung (j : ℕ) (hj : j < J) : rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r := by
    rw [← hJtop, rung, rung]
    have : ((d₁ : ℤ) + 4) * j ≤ (d₁ + 4) * J := mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity)
    lia
  have htop : G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r := by
    have := hrung 0 hJ1; rw [rung] at this; push_cast at this; lia
  obtain ⟨h2, h3⟩ := H₂ γ hγ hle.2 M hM hrot G F hMb hs hs1 hF hFe n J L hn hL hJtop hJN hrung
  refine (lintegral_coreTrace_succ_le (Ke := (G.M : ℝ) ^ 2) (Kh := shellThreshold c₂ G.M) M
    ENNReal.ofReal_ne_top hs hs1 hF (fun t x ↦ exterior_le_completedSigma M _ _ _ (hFe t x)) n J hL hN hrung).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add_right (add_le_add (H₁ M hM hrot G F hH hMa hs hs1 hF hFe hFl n L N hn hL hN htop hmol hσ hsum)
    (add_le_add h2 h3)) _).trans ?_
  rw [← add_mul, ← add_mul, ← one_add_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end ScalarMultifractal.One.Diff.Core
