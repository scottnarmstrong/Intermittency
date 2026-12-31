module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Scales
public import ScalarMultifractal.Levels.OneParent.TopTransfer
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import ScalarMultifractal.ExceptionalLeaves.UpperShells

/-!
# Base cells with few good ancestors

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). A cell of scale `L = v - k` is bad if
fewer than `3T/40` of its ancestors of the scales `L + tΔ`, `1 ≤ t ≤ T`, are good for the tests with the top `l̄`. The
good cells of *Quenched intermittency* with the top `l̄` fail (T2) with the threshold `γ^{-1/8}/2` at more than `T/40`
of the scales with a probability at most `9^{-T}`, by the Gaussian bound for the shells above the cells and the event
`S_I`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open IntermittentField QuenchedIntermittency ScalarMultifractal.Levels.Surfaces ScalarMultifractal.Viscous
open ScalarMultifractal.Dimension.Local
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The cell `Q` of scale `l` passes the tests with the top `l̄`. -/
@[expose] def lowerGood [NeZero d] (M : ABKModel d) (e' : Vec d) (p : ℝ) (n : ℤ) (cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ) (b : ℕ) (lb l : ℤ)
    (zQ : Fin d → ℤ) : Set (ℤ → ShellField d) :=
  {ω | LocalTop M ω (ε₂ / 2) (M.gamma ^ (-(1 / 8 : ℝ)) / 2) b lb l zQ ∧
    LocalBottom M ω e' p n cw Cδ K2 ε₀ δcnt h CX l zQ}

/-- Fewer than `3T/40` of the ancestors of the base cell `z` are good. -/
@[expose] def fewGood {Ω : Type*} (L : ℤ) (Δ T : ℕ) (good : ℤ → (Fin d → ℤ) → Set Ω) (z : Fin d → ℤ) : Set Ω := by
  classical exact {ω | 40 * (Finset.univ.filter fun t : Fin T ↦
    ω ∈ good (lowScale L 0 Δ (t.val + 1)) (cellOf (lowScale L 0 Δ (t.val + 1)) (latticePt L z))).card < 3 * T}

/-- `2^T e^{-c r t²} ≤ 9^{-T}` for `40 r ≥ T` and `t = γ^{-1/8}/4`, for small `γ`. -/
private theorem exists_gaussian_factor {c : ℝ} (hc : 0 < c) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ T r : ℕ, T ≤ 40 * r → (2 : ℝ≥0∞) ^ T * ENNReal.ofReal (Real.exp (-(c * (r * (γ ^ (-(1 / 8 : ℝ)) / 4) ^ 2)))) ≤ (1 / 9) ^ T := by
  set a : ℝ := min (c / 1920) (1 / 4) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  refine ⟨a ^ 4, by positivity, ?_, fun γ hγ hle T r hr ↦ ?_⟩
  · calc a ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ ha0.le (min_le_right _ _) 4
      _ = _ := by norm_num
  have h1 : a⁻¹ ≤ (γ ^ (-(1 / 8 : ℝ))) ^ 2 := by
    have h := Real.rpow_le_rpow_of_nonpos hγ hle (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha0.le] at h
    norm_num at h
    rw [Real.rpow_neg_one] at h
    rw [← Real.rpow_mul_natCast hγ.le]
    norm_num
    exact h
  have h2 : 1920 ≤ c * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha0]
    have := min_le_left (c / 1920) (1 / 4 : ℝ)
    rw [← ha] at this
    linarith
  have hr' : (T : ℝ) ≤ 40 * r := by exact_mod_cast hr
  have h3 : 3 * (T : ℝ) ≤ c * (r * (γ ^ (-(1 / 8 : ℝ)) / 4) ^ 2) := by
    have h4 : 1920 * (r : ℝ) ≤ c * (γ ^ (-(1 / 8 : ℝ))) ^ 2 * r :=
      mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h1 hc.le)) (Nat.cast_nonneg r)
    rw [div_pow]
    linarith
  have h5 : (18 : ℝ) ≤ Real.exp 3 := by
    have h := Real.exp_one_gt_d9
    calc (18 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr; linarith
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc _ ≤ ENNReal.ofReal (2 ^ T * Real.exp (-(3 * (T : ℝ)))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        gcongr
    _ ≤ ENNReal.ofReal ((1 / 9) ^ T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : Real.exp (-(3 * (T : ℝ))) = ((Real.exp 3)⁻¹) ^ T := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]
          congr 1
          ring
        rw [e, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ T
        rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
    _ = _ := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- **The base cells with few good ancestors are rare.** If the bad cells of *Quenched intermittency* with the top
`l̄` and the tolerance `ε₂/2` have probability at most `3 · 9^{-T}`, then a base cell near the surfaces has fewer than
`3T/40` good ancestors with probability at most `4 · 9^{-T} + P(S_Iᶜ)`. -/
theorem exists_measure_fewGood_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (e' : Vec d) (p : ℝ) (n : ℤ) (cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ) (b Δ T : ℕ) (L : ℤ), 1 ≤ Δ →
        lowScale L 0 Δ T + 2 ≤ boxScale d m → ∀ (c : Vec d) (z : Fin d → ℤ), ‖latticePt L z - c‖ ≤ 8 * (3 : ℝ) ^ (-(m : ℤ)) →
        M.P.toMeasure (lowBadCellEvent L Δ T (fun l z ↦ {ω | ∃ hnl : n ≤ l,
          LowGoodCell M ω e' p n cw Cδ K2 (ε₂ / 2) ε₀ δcnt h CX b (testCutoff d m) l hnl z}) z) ≤ 3 * (1 / 9) ^ T →
        M.P.toMeasure (fewGood L Δ T (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b (testCutoff d m)) z) ≤
          4 * (1 / 9) ^ T + M.P.toMeasure (shellEvent γ c m)ᶜ := by
  classical
  obtain ⟨c₁, hc₁, HG⟩ := ExceptionalLeaves.exists_upperShell_gaussian d
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨γ₀, hγ₀, hγ₀1, Hf⟩ := exists_gaussian_factor (c := c₁ / d ^ 3) (by positivity)
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [eventually_lowSkewTop_le d hd] with m Htop γ M hM hγ e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b Δ T L hΔ hT c z hz hBB
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 := M.shellPrefix.gamma_pos
  set lb := testCutoff d m
  have hlb0 : lb + 2 ≤ -(m : ℤ) := testCutoff_add_two_le hd1 m
  have hvl : boxScale d m ≤ lb := boxScale_le d m
  let l (t : Fin T) := lowScale L 0 Δ (t.val + 1)
  let y (t : Fin T) := cellOf (l t) (latticePt L z)
  have hinj : Function.Injective l := fun s t H ↦ by
    have hΔ' : (0 : ℤ) < Δ := by omega
    change L - 0 + ((s.val + 1 : ℕ) : ℤ) * Δ = L - 0 + ((t.val + 1 : ℕ) : ℤ) * Δ at H
    exact Fin.ext (by have := mul_right_cancel₀ hΔ'.ne' (add_left_cancel H); omega)
  have hlt (t : Fin T) : L ≤ l t ∧ l t + 2 ≤ boxScale d m := by
    have h1 : ((t.val + 1 : ℕ) : ℤ) * Δ ≤ (T : ℤ) * Δ := by gcongr; exact t.2
    have h2 : (0 : ℤ) ≤ ((t.val + 1 : ℕ) : ℤ) * Δ := by positivity
    simp only [l, lowScale] at hT ⊢
    omega
  let r := T / 40 + 1
  let W : Set (ℤ → ShellField d) := {ω | r ≤ ((Finset.univ.image l).filter fun k ↦
    M.gamma ^ (-(1 / 8 : ℝ)) / 4 < upperShellSize M.gamma (latticePt k (cellOf k (latticePt L z))) k ω).card}
  have hW : M.P.toMeasure W ≤ (1 / 9) ^ T := by
    refine ((HG M.gamma cstar M hM (Finset.univ.image l) (fun k hk ↦ ?_) (fun k ↦ cellOf k (latticePt L z)) (latticePt L z)
      fun k hk ↦ ?_).2 r _ (by positivity)).trans ?_
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk
      have := (hlt t).2
      omega
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk
      exact subset_closure (qilowB_lattice_mem_ancestor (hlt t).1 z)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact Hf M.gamma hγ0 hγ T r (by omega)
  have hsub : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ fewGood L Δ T (lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb) z →
      ω ∈ (lowBadCellEvent L Δ T (fun l z ↦ {ω | ∃ hnl : n ≤ l,
          LowGoodCell M ω e' p n cw Cδ K2 (ε₂ / 2) ε₀ δcnt h CX b lb l hnl z}) z ∪ W) ∪ (shellEvent M.gamma c m)ᶜ := by
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hgood hfew
    by_contra! hnot
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hnot
    obtain ⟨⟨hb, hw⟩, hS⟩ := hnot
    let GB := Finset.univ.filter fun t : Fin T ↦ ∃ hnl : n ≤ l t,
      LowGoodCell M ω e' p n cw Cδ K2 (ε₂ / 2) ε₀ δcnt h CX b lb (l t) hnl (y t)
    let GG := Finset.univ.filter fun t : Fin T ↦ ω ∈ lowerGood M e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b lb (l t) (y t)
    let WW := Finset.univ.filter fun t : Fin T ↦ M.gamma ^ (-(1 / 8 : ℝ)) / 4 < upperShellSize M.gamma (latticePt (l t) (y t)) (l t) ω
    have h1 : T ≤ 10 * GB.card := by
      have h := hb
      simp only [lowBadCellEvent, Set.mem_ofPred_eq, not_lt] at h
      convert h
    have h2 : 40 * GG.card < 3 * T := by
      have h := hfew
      simp only [fewGood, Set.mem_ofPred_eq] at h
      convert h
    have h3 : WW.card < r := by
      have h : ¬ r ≤ _ := hw
      rw [not_le] at h
      refine lt_of_le_of_lt ?_ h
      rw [← Finset.card_image_of_injective WW hinj]
      refine Finset.card_le_card fun k hk ↦ ?_
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ t), (Finset.mem_filter.1 ht).2⟩
    have h4 : GB ⊆ GG ∪ WW := fun t ht ↦ by
      obtain ⟨hnl, hT1, -, uJ, huJ, hB⟩ := (Finset.mem_filter.1 ht).2
      by_contra hc
      simp only [Finset.mem_union, not_or, GG, WW, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
      refine hc.1 ⟨⟨fun r hr m' hrm _ ↦ hT1 r hr m' hrm, ?_⟩, hnl, uJ, huJ, hB⟩
      have hx : cube (latticePt (l t) (y t)) (lb + 2) ⊆ cube c (4 - (m : ℤ)) := by
        rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
        refine Metric.ball_subset_ball' ?_
        have h5 := mem_cube_iff_norm_sub_lt.1 (qilowB_lattice_mem_ancestor (hlt t).1 z)
        rw [norm_sub_rev] at h5
        have h6 := norm_sub_le_norm_sub_add_norm_sub (latticePt (l t) (y t)) (latticePt L z) c
        have h7 : (3 : ℝ) ^ (lb + 2) ≤ (3 : ℝ) ^ (-(m : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hlb0
        have h8 : (3 : ℝ) ^ l t ≤ (3 : ℝ) ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by have := (hlt t).2; omega)
        have h9 : (3 : ℝ) ^ (4 : ℤ) = 81 := by norm_num
        have h10 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
        rw [dist_eq_norm, show (4 : ℤ) - m = -(m : ℤ) + 4 by ring, zpow_add₀ (by norm_num) (-(m : ℤ)), h9]
        linarith
      have hup := (Htop M ((hγ.trans hγ₀1).trans (by norm_num)) c ω hS hgood (l t) (y t) (hlt t).2 hx).2
      have hl2 : l t + 2 ≤ 0 := by have := (hlt t).2; omega
      have he : lowSkewTop M ω 0 (l t) (y t) = ENNReal.ofReal (upperShellSize M.gamma (latticePt (l t) (y t)) (l t) ω) := by
        rw [(ofReal_upperShellSize M.gamma _ hl2 ω).2, skewSize_eq_inv_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_neg (by norm_num), ← neg_mul]
        rfl
      rw [he, ← ENNReal.ofReal_add (upperShellSize_nonneg _ _ _ _) (by norm_num)] at hup
      refine hup.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2' : 2 ≤ M.gamma ^ (-(1 / 8 : ℝ)) := by
        calc (2 : ℝ) = (1 / 256 : ℝ) ^ (-(1 / 8 : ℝ)) := by
              rw [show (1 / 256 : ℝ) = 2 ^ (-8 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos hγ0 (hγ.trans hγ₀1) (by norm_num)
      linarith [hc.2]
    have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
    omega
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    ((add_le_add hBB hW).trans_eq ?_)) le_rfl))
  rw [show (4 : ℝ≥0∞) = 3 + 1 by norm_num, add_mul, one_mul]

end ScalarMultifractal.Levels.OneParent
