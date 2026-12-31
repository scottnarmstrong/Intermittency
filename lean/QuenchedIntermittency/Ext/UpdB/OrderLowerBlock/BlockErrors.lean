module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.SharpAmplitude
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Propagation.Law.Scales
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.ShellSums
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Thresholds
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap

/-! # The homogenization errors and the drifts of one block

Section 11, Step 6e (`12-order.tex:331, 341–346`), for one sample `ω` with the bounds of Step 6d
(`SampleBounds`): the sums of the homogenization errors over the block and over the spacer, and the drifts of
the shells, are small multiples of `x_* = L_act √γ`, if the constants are chosen in the order of the paper:
the tolerance `ε` and the length `L_hom`, then `D_sp`, then `L_act`, then `γ`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

/-- `P √γ` is small for small `γ`. -/
theorem exists_mul_sqrt_le (P : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≤ γ₀, P * Real.sqrt γ ≤ κ := by
  refine ⟨(κ / (|P| + 1)) ^ 2, by positivity, fun γ hγ ↦ ?_⟩
  have h1 : Real.sqrt γ ≤ κ / (|P| + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hγ⟩
  have h2 := (le_div_iff₀ (by positivity)).1 h1
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self P) (Real.sqrt_nonneg γ)
  linarith only [h2, h3, Real.sqrt_nonneg γ]

/-- The fine errors `𝓔_{1/64}(□_ρ; a_{r_j}, σ̄_{r_j})`, summed over the scales
`k_j^- - J ≤ ρ ≤ l_j` of the block, are at most `κ x_*`, after a choice of `ε`, of
`L_hom - L ≥ D₁`, and for `L_act ≥ L_s + J`. -/
theorem exists_sum_fineError_le {C T κ : ℝ} (hC : 1 ≤ C) (hT : 1 ≤ T) (hκ : 0 < κ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ D₁ : ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
      ∀ (d : ℕ) [NeZero d] (M : ABKModel d) (G : BlockScales) (L n j : ℤ) (ω : ℤ → ShellField d),
      0 ≤ G.act → L + D₁ ≤ G.hom → G.outer + G.inner ≤ G.act → n ≤ G.innerScale j → G.outerScale j ≤ 0 →
      SampleBounds M C T ε L n 0 ω →
      ∑ ρ ∈ Finset.Icc (G.innerScale j) (G.outerScale j),
        homogErrorS (1 / 64) 1 0 ρ (coeffField M.nu (G.cutoff j) ω) (sigmaBar M (G.cutoff j)) ≤
          κ * (G.act * Real.sqrt M.gamma) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨D₁, hD₁⟩ := exists_mul_rpow_neg_le (2 * C * T ^ 2) (c := 9 / 1024) (by norm_num)
    (half_pos hκ)
  refine ⟨(κ / (4 * C)) ^ 2 / T, by positivity, D₁, ?_⟩
  intro ε hε d _ M G L n j ω ha hh ho hn hl hS
  have hs := Real.sqrt_nonneg M.gamma
  have h1 : 2 * C * Real.sqrt (T * ε) ≤ κ / 2 := by
    have h2 : Real.sqrt (T * ε) ≤ κ / (4 * C) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := (le_div_iff₀ hT0).1 hε.2
      linarith only [this]
    have h3 := (le_div_iff₀ (by positivity)).1 h2
    linarith only [h3]
  have h2 := hD₁ D₁ le_rfl
  have hterm (ρ : ℤ) (hρ : ρ ∈ Finset.Icc (G.innerScale j) (G.outerScale j)) :
      homogErrorS (1 / 64) 1 0 ρ (coeffField M.nu (G.cutoff j) ω) (sigmaBar M (G.cutoff j)) ≤
        κ / 2 * Real.sqrt M.gamma := by
    have hρ' := Finset.mem_Icc.1 hρ
    refine ((hS ρ (hn.trans hρ'.1) (hρ'.2.trans hl)).2.2.2 (G.cutoff j) D₁ (by positivity) (by
      have := hρ'.1; unfold BlockScales.cutoff; omega)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hs
    push_cast
    linarith only [h1, h2]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  have hx : 0 ≤ κ / 2 * Real.sqrt M.gamma := by positivity
  rcases le_or_gt (G.innerScale j) (G.outerScale j + 1) with h | h
  · have hcard : ((Finset.Icc (G.innerScale j) (G.outerScale j)).card : ℝ) ≤ 2 * G.act := by
      rw [Int.card_Icc]
      have h3 : (((G.outerScale j + 1 - G.innerScale j).toNat : ℤ) : ℝ) ≤ ((2 * G.act : ℤ) : ℝ) := by
        refine Int.cast_le.2 ?_
        rw [Int.toNat_of_nonneg (by omega)]
        unfold BlockScales.outerScale BlockScales.innerScale BlockScales.first
        omega
      push_cast at h3 ⊢
      exact h3
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hx
    linarith only [this]
  · rw [Finset.Icc_eq_empty (by omega), Finset.card_empty, zero_nsmul]
    have ha' : (0 : ℝ) ≤ G.act := by exact_mod_cast ha
    positivity

/-- The errors of the field `a_0`, summed over the scales `l_{j-1} + 2 ≤ ρ ≤ k_j^- - J` of the
spacer, are at most `κ x_*` if `D_sp C T² ≤ κ L_act`. -/
theorem sum_fullError_le {d : ℕ} [NeZero d] {M : ABKModel d} {G : BlockScales} {C T ε κ : ℝ}
    {L n j : ℤ} {ω : ℤ → ShellField d} (hC : 0 ≤ C) (ho : 0 ≤ G.outer) (hi : 0 ≤ G.inner)
    (hs : G.outer + G.inner ≤ G.spacer) (hact : (G.spacer : ℝ) * (C * T ^ 2) ≤ κ * G.act)
    (hn : n ≤ G.outerScale (j - 1) + 2) (hv : G.innerScale j ≤ 0)
    (hS : SampleBounds M C T ε L n 0 ω) :
    ∑ ρ ∈ Finset.Icc (G.outerScale (j - 1) + 2) (G.innerScale j),
      homogErrorS (1 / 64) 1 0 ρ (qibTilde M.nu ω 0 ρ) (sigmaBar M ρ) ≤
        κ * (G.act * Real.sqrt M.gamma) := by
  have hsq := Real.sqrt_nonneg M.gamma
  have hterm (ρ : ℤ) (hρ : ρ ∈ Finset.Icc (G.outerScale (j - 1) + 2) (G.innerScale j)) :
      homogErrorS (1 / 64) 1 0 ρ (qibTilde M.nu ω 0 ρ) (sigmaBar M ρ) ≤
        C * T ^ 2 * Real.sqrt M.gamma := by
    have hρ' := Finset.mem_Icc.1 hρ
    exact (homogErrorS_antitone (by norm_num) (by norm_num) ..).trans
      (hS ρ (hn.trans hρ'.1) (hρ'.2.trans hv)).2.1
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  have hcard : ((Finset.Icc (G.outerScale (j - 1) + 2) (G.innerScale j)).card : ℝ) ≤ G.spacer := by
    rw [Int.card_Icc]
    have h1 := G.innerScale_sub_outerScale j
    have h3 : (((G.innerScale j + 1 - (G.outerScale (j - 1) + 2)).toNat : ℤ) : ℝ) ≤
        ((G.spacer : ℤ) : ℝ) := by
      refine Int.cast_le.2 ?_
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    exact h3
  have hx : 0 ≤ C * T ^ 2 * Real.sqrt M.gamma := by positivity
  rw [nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hcard hx
  have h2 := mul_le_mul_of_nonneg_right hact hsq
  linarith only [h1, h2]

/-- **The drifts of the shells of a block**, relative to `σ̄_b`, for `l = b + N`: the shells above `b`
have on `□_l` a drift of size `P √γ` with `P` depending on `N` and `T`, and the shells above `l` one of
size `4 A √T c*^{-1/2} √γ`, where the constant does not depend on `N`. -/
theorem exists_blockDrift (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {A T : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ P γ₀ ϱ₀ : ℝ, 0 ≤ P ∧ 0 < γ₀ ∧ 0 < ϱ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (b l m : ℤ), l = b + N → l ≤ m →
      molecularRatio M.nu γ cstar b ≤ ϱ₀ → ∀ ω : ℤ → ShellField d,
      (∀ k ≤ m, countShellSup γ k (cube 0 l) (ω k) ≤ ENNReal.ofReal (qibZetaBound T l k)) →
      ∀ y ∈ cube (0 : Vec d) l,
        A * ∑ k ∈ Finset.Ioc b m, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
            sigmaBar M b * (P * Real.sqrt γ) * (3 : ℝ) ^ (-l) ∧
          A * ∑ k ∈ Finset.Ioc b m,
              ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
            sigmaBar M b * (P * Real.sqrt γ) * (3 : ℝ) ^ (-(2 * l)) ∧
          A * ∑ k ∈ Finset.Ioc l m, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
            sigmaBar M b * (4 * A * Real.sqrt T * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) *
              (3 : ℝ) ^ (-l) := by
  obtain ⟨γ₀, ϱ₀, hγ₀, hϱ₀, hamp⟩ := exists_shell_amplitude d hd cstar hcstar one_pos N
  have ha : 0 < cstar ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hcstar.1 _
  refine ⟨A * (2 + N * 27 ^ N) * Real.sqrt T * (2 * cstar ^ (-(1 / 2 : ℝ))), min γ₀ (1 / 2), ϱ₀,
    by positivity, lt_min hγ₀ (by norm_num), hϱ₀, ?_⟩
  intro γ M hγ hγ' hM hR b l m hbl hlm hmol ω hω y hy
  have hγ₂ : γ ≤ 1 / 2 := hγ'.trans (min_le_right _ _)
  have hσ : (0 : ℝ) < sigmaBar M b := (Annealed.sigmaBar M b).2
  have h1 := (hamp γ M hγ (hγ'.trans (min_le_left _ _)) hM hR b hmol l (by omega) (by omega)).2
  rw [div_le_iff₀ hσ] at h1
  have hT := Real.sqrt_nonneg T
  have hp (e : ℝ) (z : ℤ) (he : e = (z : ℝ)) (B : ℝ) (hB : 0 ≤ B) :
      B * (3 : ℝ) ^ (γ * (l : ℝ) - e) ≤
        sigmaBar M b * (B * (2 * cstar ^ (-(1 / 2 : ℝ))) * Real.sqrt γ) * (3 : ℝ) ^ (-z) := by
    have h2 : (3 : ℝ) ^ (γ * (l : ℝ) - e) = (3 : ℝ) ^ (γ * (l : ℝ)) * (3 : ℝ) ^ (-z) := by
      rw [sub_eq_add_neg, Real.rpow_add three_pos, he, ← Real.rpow_intCast, Int.cast_neg]
    rw [h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg three_pos.le _)
    have h3 := mul_le_mul_of_nonneg_left h1 hB
    linarith only [h3]
  have hb : b = l - N := by omega
  obtain ⟨h2, h3⟩ := sum_deriv_block_le hγ.le hγ₂ N hlm hω hy
  have h4 := sum_deriv_outer_le hγ₂ hω hy
  rw [← hb] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have h5 := hp l l rfl (A * ((2 + N * 27 ^ N) * Real.sqrt T)) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h2 hA
    linarith only [h5, h6]
  · have h5 := hp (2 * l) (2 * l) (by push_cast; ring) (A * ((2 + N * 27 ^ N) * Real.sqrt T))
      (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h3 hA
    linarith only [h5, h6]
  · have h5 := hp l l rfl (A * (2 * Real.sqrt T)) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 hA
    linarith only [h5, h6]

end QuenchedIntermittency.OrderLowerBlock
