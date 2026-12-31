module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.Increments.Viscous.Fine
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.Leaf.Fields
import AnomalousScaling.Weighted.TransferA.Deterministic
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells
import QuenchedIntermittency.Window.Lower.Main.Tails

/-! # The probability that a cell is fine (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 2: good cells". For a fixed number of scales the
errors at the matching cutoffs, the bands of shells and the count of bad scales violate their bounds with
a probability which tends to zero with `γ`, uniformly in the cell and in the top scale. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted QuenchedIntermittency.Window
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ} [NeZero d]

/-- A cube of scale `r` lies in the observation region of a window of scale `r`, whose centre is a nearby
point of the coarser lattice. -/
private theorem exists_window_near (x : Vec d) (r : ℤ) :
    ∃ V : Window d, V.scale = r ∧ cube x r ⊆ V.nbhd (rhoC d + 3) := by
  let s : ℝ := (3 : ℝ) ^ (r - 2)
  have hs : 0 < s := by positivity
  let z : Fin d → ℤ := fun i ↦ round (x i / s)
  let c : Vec d := s • fun i ↦ (z i : ℝ)
  have hc : ‖x - c‖ ≤ s := by
    refine (pi_norm_le_iff_of_nonneg hs.le).2 fun i ↦ ?_
    have h := abs_sub_round (x i / s)
    have e : (x - c) i = s * (x i / s - round (x i / s)) := by
      simp only [c, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_div_cancel₀ _ hs.ne']
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    nlinarith only [h, hs]
  let V : Window d := ⟨1, c, r, z, rfl⟩
  refine ⟨V, rfl, fun p hp ↦ ?_⟩
  have hcc : matVecMul (1 : Mat d) c = c := Matrix.one_mulVec c
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))
  refine ⟨c, hcc ▸ V.centre_mem_carrier, ?_⟩
  change vecNorm (p - c) < (rhoC d + 3) * Real.sqrt d * (3 : ℝ) ^ r
  have h₁ := mem_cube_iff_norm_sub_lt.1 hp
  have h₂ := norm_sub_le_norm_sub_add_norm_sub p x c
  have h₃ : (3 : ℝ) ^ r = 9 * s := by
    dsimp only [s]
    rw [zpow_sub₀ three_ne_zero]
    norm_num
    ring
  have hρ : 1 ≤ rhoC d + 3 := by
    have : (0 : ℝ) ≤ rho2 d := by unfold rho2; positivity
    unfold rhoC
    linarith only [this]
  have h₄ : ‖p - c‖ < (rhoC d + 3) * (3 : ℝ) ^ r := by
    have := mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ (3 : ℝ) ^ r)
    rw [h₃] at h₁ this ⊢
    linarith only [h₁, h₂, hc, this, hs]
  refine (QuenchedIntermittency.ShellQuadrupole.vecNorm_le_sqrt_mul_norm _).trans_lt ?_
  have := mul_lt_mul_of_pos_left h₄ hd
  linarith only [this]

/-- The band of shells up to any top scale is large on a cube with a small probability. -/
private theorem exists_band_tail (d : ℕ) [NeZero d] : ∃ c > (0 : ℝ), ∀ (M : ABKModel d) (x : Vec d) {r L : ℤ}, r ≤ L →
    M.P.toMeasure {ω | ¬ skewSize 1 r (cube x r) (shellBand ω r L) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * r) * M.gamma ^ (-(3 / 8) : ℝ))} ≤
      ENNReal.ofReal (2 * Real.exp (-(c * M.gamma ^ (-3 / 4 : ℝ)))) := by
  obtain ⟨c, hc, H⟩ := qiwinlowB_shell_tail d
  refine ⟨c, hc, fun M x r L hrL ↦ ?_⟩
  obtain ⟨V, rfl, hV⟩ := exists_window_near x r
  refine (measure_mono fun ω hω ↦ ?_).trans (H M V L)
  by_contra hs
  refine hω ?_
  have hs : windowShellSum M.gamma L V ω ≤ M.gamma ^ (-3 / 8 : ℝ) := not_lt.1 hs
  have hq : 0 ≤ M.gamma ^ (-3 / 8 : ℝ) := Real.rpow_nonneg M.shellPrefix.gamma_pos.le _
  refine (leaf_skewSize_of_perturbation (windowShellSum_nonneg _ _ _ _) one_pos
    (shellBand_mem_perturbations_of_le M.gamma V hrL ω) le_rfl hV).2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [inv_one, one_mul, show (-(3 / 8) : ℝ) = -3 / 8 by norm_num]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem tendsto_exp_neg_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun γ : ℝ ↦ Real.exp (-(c * γ ^ (-3 / 4 : ℝ)))) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop hc)

private theorem tendsto_exp_neg_log_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun γ : ℝ ↦ Real.exp (-(c * |Real.log γ| / γ))) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  have h₁ : Tendsto (fun γ : ℝ ↦ c * |Real.log γ|) (𝓝[>] 0) atTop :=
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop hc
  simpa only [div_eq_mul_inv] using h₁.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero

/-- **Most cells are fine.** For every number `b` of scales and every `ρ > 0`, a cell violates one of the conditions
with a probability at most `ρ` if `γ` is small. -/
theorem exists_fineCell_tail (hd : 2 ≤ d) {cstar ε ε₀ δcnt CX ρ : ℝ} (hcstar : 0 < cstar) (hε : 0 < ε)
    (hε₀ : 0 < ε₀) (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (hρ : 0 < ρ) (b : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (h : ℕ) {k L : ℤ} (z : Fin d → ℤ), k + 2 + b ≤ L →
      M.P.toMeasure {ω | ¬ FineCell M ε ε₀ δcnt CX h b L k z ω} ≤ ENNReal.ofReal ρ := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := qiwinlowB_error_tail_of_index d hcstar hε (s := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, H₂⟩ := exists_band_tail d
  obtain ⟨γ₃, K, c₃, hγ₃, hK, hc₃, H₃⟩ := qiwinlowB_count_tail d hd hcstar hε₀ hδcnt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q (γ : ℝ) : ℝ := (b + 2 : ℕ) * Real.exp (-(Real.log 2 * γ ^ (-3 / 4 : ℝ))) +
    (b + 2 : ℕ) * (2 * Real.exp (-(c₂ * γ ^ (-3 / 4 : ℝ)))) +
      K * Real.exp (-(c₃ / (16 * CX) * |Real.log γ| / γ))
  have hq : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_exp_neg_rpow hlog2).const_mul ((b + 2 : ℕ) : ℝ)).add
      (((tendsto_exp_neg_rpow hc₂).const_mul 2).const_mul ((b + 2 : ℕ) : ℝ))).add
        ((tendsto_exp_neg_log_div (show 0 < c₃ / (16 * CX) by positivity)).const_mul K)
    simpa only [mul_zero, add_zero] using h
  obtain ⟨γ₄, hγ₄, hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hq.eventually (ge_mem_nhds hρ))
  refine ⟨min γ₁ (min γ₃ γ₄), lt_min hγ₁ (lt_min hγ₃ hγ₄), ?_⟩
  intro γ M hM hR hγ h k L z hL
  simp only [le_min_iff] at hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let I := Finset.Icc (k + 1) (k + 2 + b)
  have hI : I.card = b + 2 := by
    rw [Int.card_Icc]
    omega
  have hsub : {ω | ¬ FineCell M ε ε₀ δcnt CX h b L k z ω} ⊆
      ((⋃ r ∈ I, {ω | ε < homogErrorS (1 / 32) 1 (latticePt k z) r (coeffField M.nu r ω) (sigmaBar M r)}) ∪
        ⋃ r ∈ I, {ω | ¬ skewSize 1 r (cube (latticePt k z) r) (shellBand ω r L) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * r) * M.gamma ^ (-(3 / 8) : ℝ))}) ∪
        {ω | ENNReal.ofReal (|Real.log γ| / (16 * CX)) <
          windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ (cellWindow k z) L ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hc
    exact hω ⟨hc.1.1, hc.1.2, by rw [hM.1]; exact hc.2⟩
  have e₁ := (measure_biUnion_finset_le I fun r ↦ {ω | ε < homogErrorS (1 / 32) 1 (latticePt k z) r
    (coeffField M.nu r ω) (sigmaBar M r)}).trans
      (Finset.sum_le_card_nsmul I _ _ fun r _ ↦ H₁ γ hγ0 hγ.1 M hM hR (latticePt k z) r)
  have e₂ := (measure_biUnion_finset_le I fun r ↦ {ω | ¬ skewSize 1 r (cube (latticePt k z) r) (shellBand ω r L) ≤
    ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * r) * M.gamma ^ (-(3 / 8) : ℝ))}).trans
      (Finset.sum_le_card_nsmul I _ _ fun r hr ↦
        H₂ M (latticePt k z) ((Finset.mem_Icc.1 hr).2.trans hL))
  have e₃ := H₃ γ hγ0 hγ.2.1 M hM hR (cellWindow k z) rfl L (show k + 2 ≤ L by omega) h (|Real.log γ| / (16 * CX))
    (by positivity)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add e₁ e₂)) e₃).trans ?_))
  rw [hI, hM.1, nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hq ⟨hγ0, hγ.2.2⟩))
  dsimp only [q]
  congr 4
  ring

end ScalarMultifractal.Viscous
