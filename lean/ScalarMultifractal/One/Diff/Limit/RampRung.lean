module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.RungSum
public import ScalarMultifractal.One.Diff.Core.StepConstants
public import ScalarMultifractal.One.Diff.Limit.RampStep
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import Mathlib.Analysis.Complex.ExponentialBounds
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Diff.Limit.RampCount
import ScalarMultifractal.One.Diff.Moments.Annulus
import ScalarMultifractal.One.Diff.Moments.Weighted

/-! # The rungs of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:551-553`. The count of the cells near the new faces, and the bounds of the trace of
these cells on the event that the rung `0` is good, on the event that the rung `j ≥ 1` is the first good one, and on
the event that all the rungs are bad. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- **The count**, with the factor `e^{-M/2}`. -/
theorem sum_rampMark_le [NeZero d] {G : BlockGrid} {d₁ n : ℕ} (hH : 5 ≤ G.H) (hs : 10 * G.s₁ ≤ G.M)
    (hs' : G.M < 10 * G.s₁ + 10) (hbig : d₁ + 9 ≤ G.s₁) {L : ℤ} {N : ℕ} (hL : L = G.top n - 2) (hN : N = G.M * G.H)
    (z : Fin d → ℤ) :
    ∑ I ∈ cubeCells z L (L - N) (by lia), rampMark G.buf G.top d₁ n I ≤
      ENNReal.ofReal (8 * d * (3 : ℝ) ^ (d₁ + 9) * Real.exp 5 * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-(G.M / 2))) := by
  classical
  have hsH : G.s₁ * 5 ≤ G.s₁ * G.H := Nat.mul_le_mul_left _ hH
  have hMH : 10 * (G.s₁ * G.H) ≤ G.M * G.H := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hs
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (show d₁ + 9 ≤ G.s₁ * G.H by lia)
  have htop := G.top_succ n
  have hbt : G.buf n = G.top n - 2 - (G.M * G.H : ℕ) + (G.s₁ * G.H : ℕ) := by
    rw [BlockGrid.buf, BlockGrid.top]; push_cast; ring
  have hsH' : (G.s₁ : ℤ) * G.H = (G.s₁ * G.H : ℕ) := by push_cast; rfl
  have hr : rampRadius G.top d₁ n (n + 1) ≤ (3 : ℝ) ^ (G.top (n + 1) + d₁ + 7) := by
    have h1 : (3 : ℝ) ^ (G.top (n + 1) + d₁ + 6) = (3 : ℝ) ^ (G.top (n + 1) + d₁ + 3) * 27 := by
      rw [show G.top (n + 1) + d₁ + 6 = G.top (n + 1) + d₁ + 3 + 3 by ring, zpow_add₀ three_ne_zero]; norm_num
    have h2 : (3 : ℝ) ^ (G.top (n + 1) + d₁ + 7) = (3 : ℝ) ^ (G.top (n + 1) + d₁ + 3) * 81 := by
      rw [show G.top (n + 1) + d₁ + 7 = G.top (n + 1) + d₁ + 3 + 4 by ring, zpow_add₀ three_ne_zero]; norm_num
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (G.top (n + 1) + d₁ + 3) := by positivity
    rw [rampRadius, rampMargin, h1, h2]; linarith
  have h := sum_nearFace_le (d := d) (L := L) (s := G.buf n) (o := G.top (n + 1) + d₁ + 7) (m := L - N) (D := D)
    (by lia) (by lia) (by lia) hr z
  have h1 : ∑ I ∈ cubeCells z L (L - N) (by lia), rampMark G.buf G.top d₁ n I = ENNReal.ofReal
      (∑ I ∈ cubeCells z L (L - N) (by lia),
        (if ∃ x ∈ I, NearFace (G.buf n) (rampRadius G.top d₁ n (n + 1)) x then (1 : ℝ) else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ ↦ by split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : ∃ x ∈ I, NearFace (G.buf n) (rampRadius G.top d₁ n (n + 1)) x
    · rw [ite_eq_left hI, ENNReal.ofReal_one]; exact ite_eq_left hI
    · rw [ite_eq_right hI, ENNReal.ofReal_zero]; exact ite_eq_right hI
  rw [h1]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have hlog : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le three_pos).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h2 : (3 : ℝ) ^ (-(D : ℤ)) ≤ (3 : ℝ) ^ (d₁ + 9) * Real.exp 5 * Real.exp (-(G.M / 2)) := by
    have h3 : (3 : ℝ) ^ (-(D : ℤ)) = (3 : ℝ) ^ (d₁ + 9) * ((3 : ℝ) ^ (G.s₁ * G.H))⁻¹ := by
      rw [hD, zpow_neg, zpow_natCast, pow_add _ (d₁ + 9) D]
      field_simp
    have h4 : Real.exp (G.M / 2 - 5) ≤ (3 : ℝ) ^ (G.s₁ * G.H) := by
      rw [← Real.exp_log (show (0 : ℝ) < 3 ^ (G.s₁ * G.H) by positivity), Real.log_pow, Real.exp_le_exp]
      have h5 : (G.s₁ * 5 : ℝ) ≤ (G.s₁ * G.H : ℕ) := by exact_mod_cast hsH
      have h6 : (G.M : ℝ) ≤ 10 * G.s₁ + 10 := by exact_mod_cast hs'.le
      have h7 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (G.s₁ * G.H))
      linarith
    rw [h3, mul_assoc, ← Real.exp_add, show (5 : ℝ) + -(G.M / 2) = -(G.M / 2 - 5) by ring, Real.exp_neg]
    gcongr
  rw [show (L - (L - (N : ℤ))).toNat = N by lia, ← Real.rpow_natCast 3 (d * N)]
  push_cast
  calc _ ≤ 8 * d * ((3 : ℝ) ^ (d₁ + 9) * Real.exp 5 * Real.exp (-(G.M / 2))) * (3 : ℝ) ^ (d * N : ℝ) := by gcongr
    _ = _ := by ring

/-- The trace of the marked cells is at most the trace of the cell. -/
theorem sum_mark_le_measure [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (b l : ℕ → ℤ) (D n : ℕ) (L : ℤ) (N : ℕ)
    (z : Fin d → ℤ) :
    ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I * rampMark b l D n I ≤
      viscousMeasure M ω none (cube (latticePt L z) L) := by
  have h2 := setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω)
    (show L - (N : ℤ) ≤ L by lia) (latticePt L z) fun _ ↦ 1
  simp only [setLIntegral_one] at h2
  rw [h2, Cells.sum_cubeCells]
  exact Finset.sum_le_sum fun I _ ↦ mul_le_of_le_one_right' (rampMark_le_one n _)

/-- **(e.dif0.Aw) for deterministic marks** and the weight one. -/
private theorem exists_marked_trace_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ d₁ : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (z : Fin d → ℤ) (L : ℤ) (N : ℕ), L + d₁ ≤ -5 →
    ‖latticePt (d := d) L z‖ ≤ 1 / 4 →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ (B : Set (ℤ → ShellField d)) (Kz Kh : ℝ), MeasurableSet[ladderSigma M d₁ (latticePt L z) (L + 2 + d₁)] B →
    (∀ ω ∈ B, qiresampleZ M (L + 2 + d₁ - 2) 0
        (fun k : Fin (exjN d + 1) ↦ exreplCentre (latticePt L z) (L + 2 + d₁) (exjIdx k)) ω ≤ Kz ∧
      ladderShell γ d₁ (latticePt L z) (L + 2 + d₁) ω ≤ Kh) →
    ∀ y : Set (Vec d) → ℝ≥0∞, (∀ I, y I ≤ 1) → ∀ A x : ℝ, 0 ≤ A →
    ∑ I ∈ cubeCells z L (L - N) (by lia), y I ≤ ENNReal.ofReal (A * (3 : ℝ) ^ (d * N : ℝ) * Real.exp (-x)) →
    ∫⁻ ω, B.indicator 1 ω * ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I * y I ∂completedLaw M ≤
      ENNReal.ofReal (C₁ * A ^ (1 / 5 : ℝ) * (3 : ℝ) ^ (γ * N) * Real.exp (-(x / 5)) * Kz ^ 4 *
        (1 + Kh) ^ 18 * Real.exp (c₂ * Kh ^ 2)) *
      ∫⁻ ω, B.indicator 1 ω * viscousMeasure M ω none (exreplAnnulus (latticePt L z) (L + 2 + d₁)) ∂completedLaw M := by
  obtain ⟨γ₁, hγ₁, HA⟩ := exists_lintegral_sum_viscousMeasure_mul_le d hd hcstar hκ
  refine ⟨γ₁, hγ₁, fun γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨C₁, hC₁, HA⟩ := HA γ hγ hle c₂ hc₂
  refine ⟨C₁, hC₁, fun d₁ hd₁ M hM hrot z L N hL hz hmol hσ B Kz Kh hB hK y hy A x hA hAx ↦ ?_⟩
  have hsub : cube (latticePt (d := d) L z) (L + 2 + d₁ + 2) ⊆ cube 0 0 := by
    have h := cube_subset_unit_of_half (L := L + d₁) (d₁ := 0) hz (by push_cast; lia)
    rwa [show L + d₁ + 2 + ((0 : ℕ) : ℤ) + 2 = L + 2 + d₁ + 2 by push_cast; ring] at h
  have hbot : (⨆ I ∈ cubeCells z L (L - N) (by lia), MeasurableSpace.comap
      (fun _ : ℤ → ShellField d ↦ y I) inferInstance) = ⊥ := by
    simp only [MeasurableSpace.comap_const, iSup_bot]
  rw [ladderSigma, add_sub_cancel_right] at hB
  simp only [ladderShell, add_sub_cancel_right] at hK
  have h := HA d₁ hd₁ M hM hrot z L N (by lia) hsub hmol hσ (fun _ ↦ 1) (@measurable_const _ _ _ (_) 1) B hB Kz Kh hK
    (fun I _ ↦ y I) (fun I _ ↦ ⟨@measurable_const _ _ _ (completedSigma M) _, fun _ ↦ hy I⟩)
    (by rw [hbot]; exact indep_bot_right _) A x hA (by rwa [lintegral_const, measure_univ, mul_one])
  simpa only [one_mul] using h

private theorem constant_zero_le {C A p e Cz Ke Kh w : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hKe : 0 ≤ Ke) (hKh : 0 ≤ Kh) (hw : 0 ≤ w) :
    C * A * p * e * (Cz * (1 + Ke + Kh) ^ 3) ^ 4 * (1 + Kh) ^ 18 * w ≤
      C * A * Cz ^ 4 * p * e * (1 + Ke + Kh) ^ 30 * w := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + Ke + Kh := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + Kh := ⟨_, rfl⟩
  rw [← hs, ← ht]
  have h2 : t ^ 18 ≤ s ^ 18 := pow_le_pow_left₀ (by linarith) (by linarith) 18
  have hs0 : 0 ≤ s := by linarith
  calc _ = C * A * p * e * (Cz ^ 2) ^ 2 * s ^ 12 * w * t ^ 18 := by ring
    _ ≤ C * A * p * e * (Cz ^ 2) ^ 2 * s ^ 12 * w * s ^ 18 := by gcongr
    _ = _ := by ring

/-- **The rung `0`.** The marks are deterministic, so (e.dif0.Aw) applies with the weight one. -/
theorem exists_ramp_rung_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, 2 ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ G : BlockGrid, 5 ≤ G.H → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 → d₁ + 9 ≤ G.s₁ →
    ∀ (n : ℕ) (L : ℤ) (N : ℕ), L = G.top n - 2 → N = G.M * G.H →
    G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r →
    molecularRatio M.nu γ cstar (L - N - (2 * d * N : ℕ) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (L - N + 2) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M (L + 2) →
    ∀ Ke : ℝ, 0 ≤ Ke → ∀ z : Fin d → ℤ, ‖latticePt (d := d) L z‖ ≤ 1 / 4 →
    ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M ∩
          goodRung M γ d₁ (latticePt L z) Ke (shellThreshold c₂ G.M) (rung (G.top n) d₁ 0)).indicator 1 ω *
        ∑ I ∈ cubeCells z L (L - N) (by lia), viscousMeasure M ω none I * rampMark G.buf G.top d₁ n I
          ∂completedLaw M ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (γ * N) * Real.exp (-(G.M / 10)) *
          (1 + Ke + shellThreshold c₂ G.M) ^ 30 * Real.exp (c₂ * shellThreshold c₂ G.M ^ 2)) *
        ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          viscousMeasure M ω none (exreplAnnulus (latticePt L z) (rung (G.top n) d₁ 0)) ∂completedLaw M := by
  obtain ⟨γ₁, hγ₁, HA⟩ := exists_marked_trace_le d hd hcstar hκ
  obtain ⟨γ₂, hγ₂, HZ⟩ := exists_goodRung_error_le d hd hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ ↦ ?_⟩
  obtain ⟨C₁, hC₁, HA⟩ := HA γ hγ (hle.trans (min_le_left _ _)) c₂ hc₂
  obtain ⟨C₂, hC₂, HZ⟩ := HZ d₁ hd₁
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * d * (3 : ℝ) ^ (d₁ + 9) * Real.exp 5 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨C₁ * A ^ (1 / 5 : ℝ) * C₂ ^ 4, by positivity,
    fun M hM hrot G hH hs hs' hbig n L N hL hN htop hmol hσ Ke hKe z hz ↦ ?_⟩
  have hKh : 0 ≤ shellThreshold c₂ G.M := Real.sqrt_nonneg _
  have ei : rung (G.top n) d₁ 0 = L + 2 + d₁ := by rw [rung, hL]; ring
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  rw [ei]
  have hcount := sum_rampMark_le hH hs hs' hbig hL hN z
  rw [← hA] at hcount
  refine (HA d₁ hd₁' M hM hrot z L N (by lia) hz hmol hσ _ (C₂ * (1 + Ke + shellThreshold c₂ G.M) ^ 3)
    (shellThreshold c₂ G.M) (@MeasurableSet.inter _ (ladderSigma M d₁ (latticePt L z) (L + 2 + d₁)) _ _
      (measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M _ (by lia)) (measurableSet_goodRung M γ _ Ke _ _))
    (fun ω hω ↦ ⟨HZ γ M hM (hle.trans (min_le_right _ _)) _ _ (by lia) Ke _ ω hω.2, hω.2.2⟩)
    (rampMark G.buf G.top d₁ n) (rampMark_le_one n) A (G.M / 2) hA0.le hcount).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono fun ω ↦ mul_le_mul_left ?_ _))
  · rw [show (G.M : ℝ) / 2 / 5 = G.M / 10 by ring]
    exact constant_zero_le hC₁.le (by positivity) (by positivity) (Real.exp_pos _).le hKe hKh (Real.exp_pos _).le
  · exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ ↦ zero_le) ω

end ScalarMultifractal.One.Diff.Limit
