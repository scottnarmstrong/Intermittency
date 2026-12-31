module

public import ScalarMultifractal.One.Diff.Limit.RampLadder
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Zero.Cells.Seq
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.LadderStep
import ScalarMultifractal.One.Diff.Core.TopMass
import ScalarMultifractal.One.Diff.Limit.RampSum
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The moment of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:542-545`, `:553-554`, display `e.dif4.ramp`: the weighted trace of `s` super-blocks is
at most `C₂^{1/2} e^λ (3/2)^s`. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The sum of the constants of the rungs. -/
private theorem sum_rampRate_le {C c γ c₂ lam : ℝ} {m N Q J : ℕ} (hC : 0 ≤ C) (hc₂ : 0 < c₂)
    (hp : (3 : ℝ) ^ (γ * N) ≤ Real.exp (m / 20)) (hq : Real.exp lam * (3 : ℝ) ^ Q * Real.exp (-(c * m)) ≤ 1 / 2) :
    ∑ j ∈ Finset.range J, rampRate C c γ c₂ lam m N Q j ≤
      C * (3 : ℝ) ^ Q * ladderSize c₂ m ^ 30 * Real.exp (-(1 / 40 * m)) +
        2 * C * ((3 : ℝ) ^ Q) ^ 2 * Real.exp lam * ladderSize c₂ m ^ 12 * Real.exp (-(c * m)) := by
  have hS0 := (ladderSize_pos c₂ m).le
  set S := ladderSize c₂ m
  set q := Real.exp lam * (3 : ℝ) ^ Q * Real.exp (-(c * m)) with hq'
  have hq0 : 0 ≤ q := by positivity
  have hpos (j) : 0 ≤ rampRate C c γ c₂ lam m N Q j := by unfold rampRate; split_ifs <;> positivity
  have h0 : rampRate C c γ c₂ lam m N Q 0 ≤ C * (3 : ℝ) ^ Q * S ^ 30 * Real.exp (-(1 / 40 * m)) := by
    have h1 := exp_mul_sq_le_of_le_shellThreshold hc₂ (Real.sqrt_nonneg _) (le_refl (shellThreshold c₂ m))
    have h2 : (3 : ℝ) ^ (γ * N) * Real.exp (c₂ * shellThreshold c₂ m ^ 2) * Real.exp (-(m / 10)) ≤
        Real.exp (-(1 / 40 * m)) := by
      calc _ ≤ Real.exp (m / 20) * Real.exp (m / 40) * Real.exp (-(m / 10)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hp h1 (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [rampRate, ite_eq_left rfl]
    simp only [pow_zero, mul_one, add_zero]
    calc _ = C * (3 : ℝ) ^ Q * S ^ 30 *
          ((3 : ℝ) ^ (γ * N) * Real.exp (c₂ * shellThreshold c₂ m ^ 2) * Real.exp (-(m / 10))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 (j : ℕ) (hj : 1 ≤ j) : rampRate C c γ c₂ lam m N Q j = C * S ^ 12 * (3 : ℝ) ^ Q * q ^ j := by
    have h2 : Real.exp (-(c * m * j)) = Real.exp (-(c * m)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [rampRate, ite_eq_right (by lia), h2, hq', mul_pow, mul_pow, ← pow_mul, mul_add, mul_one, pow_add]
    ring
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := insert 0 (Finset.Ico 1 J)) (fun j hj ↦ ?_)
    fun j _ _ ↦ hpos j).trans ?_
  · have := Finset.mem_range.1 hj
    rw [Finset.mem_insert, Finset.mem_Ico]; lia
  rw [Finset.sum_insert (by simp)]
  refine add_le_add h0 ?_
  rw [Finset.sum_congr rfl fun j hj ↦ h1 j (Finset.mem_Ico.1 hj).1, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_le hq0 hq J) (by positivity)).trans_eq ?_
  rw [hq']; ring

/-- The constant of the last event. -/
private theorem last_term_le {a R lam c m J : ℝ} {K n : ℕ} (haR : 0 ≤ a * R) (hlam : 0 ≤ lam)
    (h : d * Real.log 3 * K + lam * n - c * m * J / 2 ≤ -m) (hm : a * (3 : ℝ) ^ (2 * d) * Real.exp (-m) ≤ 1 / 4)
    (hR : 0 ≤ R) :
    a * ((3 : ℝ) ^ (d * (K + 2)) * (Real.exp lam ^ n * (Real.exp (-(c * m * J / 2)) * R))) ≤
      1 / 4 * (R * Real.exp lam) := by
  have h2 : (3 : ℝ) ^ (d * K) = Real.exp (d * Real.log 3 * K) := by
    rw [show d * Real.log 3 * K = ((d * K : ℕ) : ℝ) * Real.log 3 by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log three_pos]
  have h1 : (3 : ℝ) ^ (d * K) * Real.exp lam ^ n * Real.exp (-(c * m * J / 2)) ≤ Real.exp (-m) := by
    rw [h2, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = a * R * (3 : ℝ) ^ (2 * d) * ((3 : ℝ) ^ (d * K) * Real.exp lam ^ n * Real.exp (-(c * m * J / 2))) := by
        rw [mul_add, pow_add, mul_comm d 2]; ring
    _ ≤ a * R * (3 : ℝ) ^ (2 * d) * Real.exp (-m) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = a * (3 : ℝ) ^ (2 * d) * Real.exp (-m) * R := by ring
    _ ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right hm hR
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left (Real.one_le_exp hlam) hR
      linarith

/-- The first two indices. -/
private theorem rampMoment_le_pow [NeZero d] (M : ABKModel d) {C₂ γ c₂ lam : ℝ} (hC₂ : 0 ≤ C₂) (hlam : 0 ≤ lam)
    (h2 : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂) (G : BlockGrid)
    (d₁ : ℕ) {n : ℕ} (hn : n ≤ 1) :
    rampMoment M γ c₂ lam G d₁ n ≤ ENNReal.ofReal (Real.sqrt C₂ * Real.exp lam) := by
  have h1 := one_add_exp_sub hlam
  have h3 (ω : ℤ → ShellField d) : (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
      ∫⁻ x, rampWeight (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁ n x ∂viscousMeasure M ω none ≤
      ENNReal.ofReal (Real.exp lam) * viscousMeasure M ω none (cube 0 0) := by
    refine (mul_le_of_le_one_left zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) ω)).trans ?_
    refine (lintegral_mono fun x ↦ ((rampWeight_le_pow n x).trans (pow_le_pow_right₀ le_self_add hn)).trans_eq
      (by rw [pow_one, h1])).trans ?_
    rw [lintegral_const, viscousMeasure_univ]
  have hm := measurable_viscousMeasure M (measurableSet_cube (0 : Vec d) 0) subset_rfl
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul _ hm, mul_comm (Real.sqrt C₂), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have h4 := lintegral_indicator_mul_le (P := completedLaw M) (@MeasurableSet.univ _ (completedSigma M))
    hm.aemeasurable
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h4
  simp only [Set.indicator_univ, Pi.one_apply, one_mul] at h4
  refine h4.trans ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_)
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]

/-- The smallest scale of the step `n < T`. -/
private theorem ramp_scale_le (G : BlockGrid) (d : ℕ) {n T : ℕ} (h : n < T) :
    -(G.r : ℤ) - (2 * d + 1) * T * (G.M * G.H : ℕ) - 2 ≤
      G.top n - 2 - ((G.M * G.H : ℕ) : ℤ) - (2 * d * (G.M * G.H) : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : (0 : ℤ) ≤ 2 * d * n * (G.M * G.H) + (2 * d + 1) * k * (G.M * G.H) := by positivity
  rw [BlockGrid.top]
  push_cast
  linarith

/-- **The moment of the ramp**, display `e.dif4.ramp`. -/
theorem exists_ramp_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C₂ γ₀ : ℝ, 0 ≤ C₂ ∧ 0 < γ₀ ∧
    ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∀ H₀ : ℕ, 5 ≤ H₀ → γ * H₀ * Real.log 3 ≤ 1 / 20 →
    ∀ lam : ℝ, 0 ≤ lam → ∃ M₀ : ℕ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ G : BlockGrid, G.H = H₀ → M₀ ≤ G.M → d₁ + 4 ∣ G.M → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 →
    ∀ T : ℕ, molecularRatio M.nu γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength κ γ : ℝ)⁻¹ →
    (∀ t, 1 ≤ t → t < T →
      sigmaBar M (G.top (t + 1)) ≤ 4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar M (G.top t)) →
    ∀ s ≤ T, rampMoment M γ c₂ lam G d₁ s ≤
      ENNReal.ofReal ((3 / 2) ^ s) * ENNReal.ofReal (Real.sqrt C₂ * Real.exp lam) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ramp_step d hd hcstar hκ
  obtain ⟨cA, C₂, γ₂, hcA, hC₂, hγ₂, H₂⟩ := exists_top_mass d hd cstar hcstar
  refine ⟨C₂, min γ₁ γ₂, hC₂, lt_min hγ₁ hγ₂,
    fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ H₀ hH₀ hγH lam hlam ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C, c, G₀, hC, hc, H₁⟩ := H₁ d₁ hd₁ hd₁' γ hγ hle.1 c₂ hc₂
  obtain ⟨_, H₂⟩ := H₂ d₁ (d₁ + 4) (by lia) c₂ hc₂
  have ha0 : 0 ≤ Real.exp lam - 1 := by linarith [Real.add_one_le_exp lam]
  set Q := d * (d₁ + 4) with hQ
  set D : ℝ := 4 * (d₁ + 4) with hD
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (((eventually_mul_ladderSize_le hc₂ (q := 1 / 40) (ε := 1 / 8) (by norm_num) (by norm_num)
        ((Real.exp lam - 1) * (C * (3 : ℝ) ^ Q)) 30).and
      (eventually_mul_ladderSize_le hc₂ hc (ε := 1 / 8) (by norm_num)
        ((Real.exp lam - 1) * (2 * C * ((3 : ℝ) ^ Q) ^ 2 * Real.exp lam)) 12)).and
    (((eventually_mul_ladderSize_le hc₂ hc (ε := 1 / 2) (by norm_num) (Real.exp lam * (3 : ℝ) ^ Q) 0).and
      (eventually_mul_ladderSize_le hc₂ one_pos (ε := 1 / 4) (by norm_num)
        ((Real.exp lam - 1) * (3 : ℝ) ^ (2 * d)) 0)).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop
        (max G₀ (2 * D * (d * Real.log 3 + lam + 1))))))
  refine ⟨max M₁ (10 * d₁ + 100), fun M hM hrot G hH hMG hdvd hs hs' T hmol hσ s hsT ↦ ?_⟩
  simp only [max_le_iff] at hMG
  obtain ⟨⟨hE1, hE2⟩, ⟨hE3, hE4⟩, hE5⟩ := hM₁ G.M hMG.1
  obtain ⟨hG1, hG2⟩ := max_le_iff.1 hE5
  rw [pow_zero, mul_one] at hE3 hE4
  rw [one_mul] at hE4
  have h2m := (H₂ γ hγ hle.2 M hM hrot).1
  have hex (n : ℕ) (hn : 1 ≤ n) := exists_last_rung G hdvd (by lia) hn
  choose! J _ hJtop hJN using hex
  have hp : (3 : ℝ) ^ (γ * (G.M * G.H : ℕ)) ≤ Real.exp (G.M / 20) := three_rpow_mul_le_exp (by rw [hH]; exact hγH) G.M
  refine ramp_induction (e := rampMoment M γ c₂ lam G d₁) (a := ENNReal.ofReal (Real.exp lam - 1))
    (rampMoment_le_pow M hC₂ hlam h2m G d₁ le_rfl) (rampMoment_le_pow M hC₂ hlam h2m G d₁ zero_le_one)
    (q := fun _ j ↦ ENNReal.ofReal (rampRate C c γ c₂ lam G.M (G.M * G.H) Q j)) (J := J) (T := T)
    (r := fun n ↦ ENNReal.ofReal ((3 : ℝ) ^ (d * (G.r + n * G.M * G.H + 2)) *
      (Real.exp lam ^ n * (Real.exp (-(c * G.M * J n / 2)) * Real.sqrt C₂)))) (fun n hn hnT ↦ ?_)
    (fun n hn _ ↦ ?_) (fun n hn _ ↦ ?_) hsT
  · have htop : G.top n - 2 - ((G.M * G.H : ℕ) : ℤ) + 2 = G.top (n + 1) := by
      rw [BlockGrid.top, BlockGrid.top]; push_cast; ring
    exact H₁ M hM hrot C₂ hC₂ h2m lam hlam G (by lia) hs hs' (by lia) hG1 n (J n) (hJtop n hn)
      ((zcells_molecularRatio_mono hγ hcstar.1 (ramp_scale_le G d hnT)).trans (by rw [sub_add_cancel]; exact hmol))
      (by rw [htop, sub_add_cancel]; exact hσ n hn hnT)
  · have hpos (j) : 0 ≤ rampRate C c γ c₂ lam G.M (G.M * G.H) Q j := by
      have := (ladderSize_pos c₂ G.M).le
      unfold rampRate; split_ifs <;> positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hpos j, ← ENNReal.ofReal_mul ha0]
    refine ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (sum_rampRate_le hC.le hc₂ hp hE3) ha0).trans ?_)
    rw [mul_add]
    linarith
  · rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (by norm_num)]
    have hM0 : 0 < G.M := by lia
    have hH0 : 0 < G.H := by lia
    have hnK : n ≤ G.r + n * G.M * G.H := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hM0 hH0)
    have hmK : G.M ≤ G.r + n * G.M * G.H := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [mul_right_comm]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hH0)
    have := last_exponent_le (D := D) (c := c) (J := J n) (K := (G.r + n * G.M * G.H : ℕ)) (n := n) (m := G.M)
      hlam (Nat.cast_nonneg _) (by rw [hD]; exact_mod_cast hJN n hn) (e := d * Real.log 3) (by positivity)
      (by exact_mod_cast hnK) (by exact_mod_cast hmK) hG2
    exact ENNReal.ofReal_le_ofReal (last_term_le (mul_nonneg ha0 (Real.sqrt_nonneg C₂)) hlam this hE4
      (Real.sqrt_nonneg C₂))

end ScalarMultifractal.One.Diff.Limit
