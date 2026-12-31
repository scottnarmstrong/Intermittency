module

public import LagrangianIntermittency.PathMoments.LowerCell.Weight
public import LagrangianIntermittency.PathMoments.LowerGradient.Cells

import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Similarity.Ratios.Measurable

/-! # The lower bound, Step 3: removing the weight (`sections/09:72-76`, (e.mp.removed))

Summing (e.mp.cell) over the cells `Q ∈ 𝒞°` (those with `Q_{n+1} ⊆ □_{m−2}`; a point lies in at
most `3^d` of the cubes `Q_{n+1}`) bounds `⨍_{□_{m−2}} 𝒜^{p/2}` from below. Hölder's inequality with
the exponents `h/(h−1)`, `h` and (e.mp.weight) then remove the weight, at the price of lowering the
order of the moment of `|𝔹_Q ξ|` from `p` to `p(1−1/h)`. The result `ljlowA_removed` is the first
hypothesis of `ljlowB_lower`, with `K = 3^d C̄ C_W`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- `x ↦ 𝒜(x)` is measurable. -/
private theorem ljlowA_measurable_meanDissipation (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : Measurable (ljlowA_meanDissipation M hd hγ m n ξ ω) := by
  have : NeZero d := ⟨by omega⟩
  set g := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hgdef
  have hg : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
  have h := (Paths.measurable_lintegral_pathDissipation M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
    (diffusiveTime M n).toNNReal M.nu 1 (G := fun _ _ y ↦ g y) (hg.comp measurable_snd.snd)).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
      Measurable fun x : Vec d ↦ (ω, (0 : Vec d), x))
  simp only [Function.comp_def, ENNReal.rpow_one] at h
  exact h

/-- The cubes `Q_{n+1}` of the cells `Q ∈ 𝒞°` lie in `□_{m−2}` and cover each point at most `3^d`
times. -/
private theorem ljlowA_sum_interiorCells_le {n m : ℤ} (s : Finset (Fin d → ℤ))
    (hs : ∀ y ∈ s, y ∈ ljlowB_interiorCells d n m) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∑ y ∈ s, ∫⁻ x in cube (latticePt n y) (n + 1), f x ≤
      3 ^ d * ∫⁻ x in cube (0 : Vec d) (m - 2), f x := by
  classical
  have hmeas (y : Fin d → ℤ) : MeasurableSet (cube (latticePt n y) (n + 1)) :=
    AnomalousScaling.measurableSet_cube _ _
  have e : ∀ y ∈ s, ∫⁻ x in cube (latticePt n y) (n + 1), f x =
      ∫⁻ x in cube (0 : Vec d) (m - 2), (cube (latticePt n y) (n + 1)).indicator f x :=
    fun y hy ↦ by
    rw [setLIntegral_indicator (hmeas y), Set.inter_eq_left.2 (hs y hy)]
  rw [Finset.sum_congr rfl e, ← lintegral_finsetSum _ fun y _ ↦ hf.indicator (hmeas y),
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x ↦ ?_
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  have h := FirstOrder.ncard_foCentres_mem_le (0 : Vec d) x (n + 1) (m - 2)
  simp only [zero_add, add_sub_cancel_right] at h
  have hsub : ((s.filter fun y ↦ x ∈ cube (latticePt n y) (n + 1)) : Set (Fin d → ℤ)) ⊆
      {z | z ∈ FirstOrder.foCentres d (n + 1) (m - 2) ∧ x ∈ cube (latticePt n z) (n + 1)} := by
    intro y hy
    rw [Finset.coe_filter] at hy
    refine ⟨?_, hy.2⟩
    change cube (latticePt (n + 1 - 1) y) (n + 1) ⊆ cube (0 : Vec d) (m - 2)
    rw [add_sub_cancel_right]
    exact hs y hy.1
  have hfin : {z : Fin d → ℤ | z ∈ FirstOrder.foCentres d (n + 1) (m - 2) ∧
      x ∈ cube (latticePt n z) (n + 1)}.Finite := by
    refine (finite_cellIndex d (n + 1 - 1) (m - 2)).subset fun z hz ↦ ?_
    exact FirstOrder.foCentres_subset_cellIndex _ _ hz.1
  have hcard := (Set.ncard_le_ncard hsub hfin).trans h
  rw [Set.ncard_coe_finset] at hcard
  exact_mod_cast hcard

/-- **(e.mp.removed)** (`sections/09:72-76`): `K^{−p/2} 3^{np} E_π[1_{𝒞°}(Q)
|𝔹_Q ξ|^{p(1−1/h)}]^{h/(h−1)} ≤ Θ_p` with `K = 3^d C̄ C_W`, for every law `π` of the slope, as soon
as `2phγ ≤ c_loc` and `ph C_t γ|log γ|⁶ ≤ 1`. The constants depend on `(d, c_*)`. -/
theorem ljlowA_removed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ K Ct γ₁ cloc : ℝ, 0 < K ∧ 1 ≤ Ct ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧ 0 < cloc ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ p h : ℝ, 2 ≤ p → 2 ≤ h →
      2 * p * h * γ ≤ cloc → p * h * (Ct * γ * |Real.log γ| ^ 6) ≤ 1 →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π],
      ENNReal.ofReal (K ^ (-(p / 2)) * (3 : ℝ) ^ ((n : ℝ) * p)) *
          (∫⁻ ξ, ljlowB_columnMoment M (p * (1 - 1 / h)) m n
            (ljlowB_interiorCells d n m) ξ ∂π) ^ (h / (h - 1)) ≤
        ljlowA_theta M hd hγ p m n π := by
  obtain ⟨Cex, cex, hCex, hcex, -, hexit⟩ := LagrangianIntermittency.exit_estimate d hd
  obtain ⟨Ct, ε₀, γex, Creg, CA, hCt, -, -, hγex, hγex1, hmain⟩ := hexit cstar hcstar
  obtain ⟨CW, cloc, hCW, hcloc, -, hW⟩ := ljlowA_weight_moment d hd cstar hcstar
  set Cbar : ℝ := max Cex cex⁻¹ with hCbar
  have hC0 : 0 < Cbar := one_pos.trans_le (hCex.trans (le_max_left _ _))
  have hCW0 : 0 < CW := one_pos.trans_le hCW
  refine ⟨3 ^ d * Cbar * CW, Ct, min γex cloc, cloc, by positivity, hCt, lt_min hγex hcloc,
    (min_le_left _ _).trans hγex1, hcloc, ?_⟩
  intro γ hγ hγle M hM hRot n m hnm p h hp hh hphγ hphC π _
  classical
  have := neZero_of_model M
  obtain ⟨hΞ, hex⟩ := hmain γ hγ (hγle.trans (min_le_left _ _)) M hM hRot
  -- exponents
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  set θ : ℝ := 1 - 1 / h with hθ
  have hθ0 : 0 < θ := by
    rw [hθ, sub_pos, div_lt_one hh0]
    linarith
  have hθh : θ * (h / (h - 1)) = 1 := by
    rw [hθ]
    field_simp
  have hinv : h / (h - 1) = θ⁻¹ := eq_inv_of_mul_eq_one_right hθh
  have hh'1 : 1 ≤ h / (h - 1) := by
    rw [le_div_iff₀ hh1]
    linarith
  set r : ℝ := p * (h - 1) / 2 with hr
  -- the cells
  have hfin := finite_cellIndex d n (m - 2)
  set s : Finset (Fin d → ℤ) := hfin.toFinset with hsdef
  have hs : (s : Set (Fin d → ℤ)) = cellIndex d n (m - 2) := hfin.coe_toFinset
  have hmem : ∀ y ∈ s, y ∈ cellIndex d n (m - 2) := fun y hy ↦ hfin.mem_toFinset.1 hy
  have hcard : s.card = (3 ^ (m - 2 - n).toNat) ^ d := by
    rw [← Set.ncard_coe_finset, hs, TwoLevel.ncard_cellIndex_eq_pow (by omega : n ≤ m - 2),
      ]
    rw [← pow_mul, Nat.mul_comm]
  have hs0 : s.Nonempty := Finset.card_pos.1 (hcard ▸ by positivity)
  set N : ℝ≥0∞ := (s.card : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by simpa [hN] using hs0.ne_empty
  have hNtop : N ≠ ⊤ := ENNReal.natCast_ne_top _
  -- the quantities at a cell
  set Ξ : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ↦
    exitThreshold M Creg CA ε₀ (n + 1) (latticePt n y) with hΞdef
  have hΞ1 : ∀ y ω, 1 ≤ Ξ y ω := fun y ω ↦ (hΞ (n + 1) (latticePt n y)).1 ω
  have hlog : 0 < |Real.log γ| :=
    abs_pos.2 (Real.log_neg hγ.1 (lt_of_le_of_lt hγ.2 (by norm_num))).ne
  have hq1 : 1 ≤ p * (h - 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hqC : p * (h - 1) ≤ (Ct * γ * |Real.log γ| ^ 6)⁻¹ := by
    have hpos : 0 < Ct * γ * |Real.log γ| ^ 6 :=
      mul_pos (mul_pos (one_pos.trans_le hCt) hγ.1) (pow_pos hlog _)
    rw [le_inv_comm₀ (one_pos.trans_le hq1) hpos, ← one_div,
      le_div_iff₀ (one_pos.trans_le hq1), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpos.le) hphC
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hweight : ∀ y, AEMeasurable (fun ω ↦ ljlowA_weight M m n y (Ξ y ω) ω) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (ljlowA_weight M m n y (Ξ y ω) ω ^ r) ∂M.P.toMeasure ≤
        ENNReal.ofReal (CW ^ r) := fun y ↦
    hW γ hγ.1 (hγle.trans (min_le_right _ _)) M hM hRot m n (by omega) y p h hp hh hphγ (Ξ y)
      (hΞ (n + 1) (latticePt n y)).2.1 (hΞ1 y)
      ((hΞ (n + 1) (latticePt n y)).2.2.2.2 _ hq1 hqC)
  have hWpos : ∀ y ω, 0 < ljlowA_weight M m n y (Ξ y ω) ω := by
    intro y ω
    have h0 : 0 ≤ cubeError M m (latticePt n y) n (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
    unfold ljlowA_weight
    exact mul_pos (one_pos.trans_le (hΞ1 y ω)) (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      one_pos (mul_nonneg (Real.sqrt_nonneg _) h0)) (by positivity))
  -- almost surely the exit bound holds on every cell
  obtain ⟨hmeasR, hfull, -⟩ := ivbridge_regEvent_properties M hM hcstar.1
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M :=
    (mem_ae_iff_prob_eq_one hmeasR).2 hfull
  have hexall := (ae_ball_iff s.countable_toSet).2 fun y (_ : y ∈ (s : Set (Fin d → ℤ))) ↦
    hex m n hnm (n + 1) (by omega) (latticePt n y)
  -- the two integrands
  set B : Vec d → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun ξ y ω ↦ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) with hBdef
  have hB0 : ∀ ξ y ω, 0 ≤ B ξ y ω := fun _ _ _ ↦ norm_nonneg _
  set Cint : Set (Fin d → ℤ) := ljlowB_interiorCells d n m with hCint
  set β : Vec d → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun ξ y ω ↦
    Cint.indicator (fun z ↦ B ξ z ω ^ p * ljlowA_weight M m n z (Ξ z ω) ω ^ (-(p / 2))) y with hβ
  have hβ0 : ∀ ξ y ω, 0 ≤ β ξ y ω := fun ξ y ω ↦ Set.indicator_nonneg
    (fun z _ ↦ mul_nonneg (Real.rpow_nonneg (hB0 _ _ _) _)
      (Real.rpow_nonneg (hWpos z ω).le _)) _
  set c : ℝ := (3 : ℝ) ^ (2 * n) / (3 ^ d * Cbar) with hc
  have hc0 : 0 < c := by positivity
  have hsingle : ∀ ξ : Vec d,
      ENNReal.ofReal ((3 ^ d * Cbar * CW) ^ (-(p / 2)) * (3 : ℝ) ^ ((n : ℝ) * p)) *
          ljlowB_columnMoment M (p * θ) m n Cint ξ ^ (h / (h - 1)) ≤
        ∫⁻ ω, ljlowA_quenchedTheta M hd hγ p m n ξ ω ∂M.P.toMeasure := by
    intro ξ
    set βs : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ N⁻¹ * ∑ y ∈ s, ENNReal.ofReal (β ξ y ω)
      with hβs
    set γs : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ N⁻¹ * ∑ y ∈ s,
      ENNReal.ofReal (ljlowA_weight M m n y (Ξ y ω) ω ^ r) with hγs
    have hβm : AEMeasurable βs M.P.toMeasure := by
      refine (Finset.aemeasurable_fun_sum s fun y hy ↦ ?_).const_mul _
      refine AEMeasurable.ennreal_ofReal ?_
      by_cases hyC : y ∈ Cint
      · simp only [hβ, Set.indicator_of_mem hyC]
        have hsub : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
          (ljlowA_cube_succ_subset hnm (hmem y hy)).trans' (compare_cube_mono _ (by omega))
        exact ((liratio_aemeasurable_cubeMatrix_norm M m n (latticePt n y) ξ hsub).pow_const p).mul
          ((hweight y).1.pow_const _)
      · simp only [hβ, Set.indicator_of_notMem hyC]
        exact aemeasurable_const
    have hγm : AEMeasurable γs M.P.toMeasure :=
      (Finset.aemeasurable_fun_sum s fun y _ ↦
        ((hweight y).1.pow_const _).ennreal_ofReal).const_mul _
    -- the cells of `𝒞°`
    have hcell : ENNReal.ofReal (c ^ (p / 2)) * ∫⁻ ω, βs ω ∂M.P.toMeasure ≤
        ∫⁻ ω, ljlowA_quenchedTheta M hd hγ p m n ξ ω ∂M.P.toMeasure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hreg, hexall] with ω hω hexω
      have hω' : ω ∈ OmegaReg d γ := by
        have hγM : M.gamma = γ := hM.1
        rw [← hγM]
        exact hω
      set 𝒜 := ljlowA_meanDissipation M hd hγ m n ξ ω with h𝒜
      have h𝒜m : Measurable 𝒜 :=
        ljlowA_measurable_meanDissipation M hd hγ hM hcstar.1 m n ξ ω
      set v : ℝ≥0∞ := ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) with hv
      have hvol (y : Fin d → ℤ) : volume (cube (latticePt n y) (n + 1)) = 3 ^ d * v := by
        rw [← ENNReal.ofReal_toReal (TwoLevel.chain_volume_cube_ne_top (latticePt n y) (n + 1)),
          TwoLevel.chain_volume_cube, zpow_add_one₀ (by norm_num), mul_pow,
          mul_comm (((3 : ℝ) ^ n) ^ d), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      have hbig : volume (cube (0 : Vec d) (m - 2)) = N * v := by
        have hpow : (3 : ℝ) ^ (m - 2) = 3 ^ (m - 2 - n).toNat * 3 ^ n := by
          rw [← zpow_natCast (3 : ℝ) (m - 2 - n).toNat, ← zpow_add₀ (by norm_num),
            Int.toNat_of_nonneg (by omega)]
          congr 1
          ring
        rw [← ENNReal.ofReal_toReal (TwoLevel.chain_volume_cube_ne_top (0 : Vec d) (m - 2)),
          TwoLevel.chain_volume_cube, hpow, mul_pow, ENNReal.ofReal_mul (by positivity), hN, hcard,
          Nat.cast_pow, Nat.cast_pow, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
      have hone : ∀ y ∈ s.filter (· ∈ Cint), ENNReal.ofReal (c ^ (p / 2)) *
          ENNReal.ofReal (β ξ y ω) ≤
            (3 ^ d * v)⁻¹ * ∫⁻ x in cube (latticePt n y) (n + 1), 𝒜 x ^ (p / 2) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hexy : ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
            Cex * Ξ y ω * t ≤ 9 * diffusiveTime M n → ∀ x ∈ cube (latticePt n y) n,
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
                {w | ContinuousPath.exitTime (cube (latticePt n y) (n + 1)) w ≤
                  ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * (9 * diffusiveTime M n / t)))) := by
          intro t ht htn ht9 x hx
          have h9 : (3 : ℝ) ^ (2 * (n + 1 - n)) = 9 := by
            rw [show 2 * (n + 1 - n) = (2 : ℤ) by ring]
            norm_num
          have := hexω y hy.1 (ShellField.negateSequence ω) (Or.inr rfl) t ht htn
            (h9 ▸ ht9) x (subset_closure (by rwa [add_sub_cancel_right]))
          rwa [h9] at this
        have hcellb := ljlowA_cell M hd hγ hcstar hM hRot hnm (hmem y hy.1) hω' ξ hCex hcex
          (hΞ1 y ω) hexy
        have hprob := ljlowA_isProbabilityMeasure_cube (latticePt n y) (n + 1)
        have hJ := ljlowA_rpow_lintegral_le ((volume (cube (latticePt n y) (n + 1)))⁻¹ •
          volume.restrict (cube (latticePt n y) (n + 1))) 𝒜 (q := p / 2) (by linarith)
        rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, hvol] at hJ
        rw [hvol] at hcellb
        refine le_trans (le_of_eq ?_)
          ((ENNReal.rpow_le_rpow hcellb (by linarith : (0 : ℝ) ≤ p / 2)).trans hJ)
        have hW0 := hWpos y ω
        have hq0 : 0 ≤ B ξ y ω ^ 2 / ljlowA_weight M m n y (Ξ y ω) ω :=
          div_nonneg (sq_nonneg _) hW0.le
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0.le hq0) (by linarith),
          Real.mul_rpow hc0.le hq0, Real.div_rpow (sq_nonneg _) hW0.le,
          ← Real.rpow_natCast_mul (hB0 _ _ _)]
        simp only [hβ, Set.indicator_of_mem hy.2]
        rw [Real.rpow_neg hW0.le, ← div_eq_mul_inv, Nat.cast_ofNat,
          mul_div_cancel₀ p (two_ne_zero' ℝ)]
      have h3d0 : (3 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3dtop : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hsum : ∑ y ∈ s, ENNReal.ofReal (β ξ y ω) =
          ∑ y ∈ s.filter (· ∈ Cint), ENNReal.ofReal (β ξ y ω) := by
        refine (Finset.sum_filter_of_ne fun y _ hy ↦ ?_).symm
        by_contra hyC
        exact hy (by simp only [hβ, Set.indicator_of_notMem hyC, ENNReal.ofReal_zero])
      have htot : ENNReal.ofReal (c ^ (p / 2)) * ∑ y ∈ s, ENNReal.ofReal (β ξ y ω) ≤
          v⁻¹ * ∫⁻ x in cube (0 : Vec d) (m - 2), 𝒜 x ^ (p / 2) := by
        rw [hsum, Finset.mul_sum]
        refine (Finset.sum_le_sum hone).trans ?_
        rw [← Finset.mul_sum]
        refine (mul_le_mul_right (ljlowA_sum_interiorCells_le (n := n) (m := m) _
          (fun y hy ↦ (Finset.mem_filter.1 hy).2) (h𝒜m.pow_const _)) _).trans_eq ?_
        rw [← mul_assoc, ENNReal.mul_inv (Or.inl h3d0) (Or.inl h3dtop), mul_comm (3 ^ d)⁻¹,
          mul_assoc v⁻¹, ENNReal.inv_mul_cancel h3d0 h3dtop, mul_one]
      calc ENNReal.ofReal (c ^ (p / 2)) * βs ω
          = N⁻¹ * (ENNReal.ofReal (c ^ (p / 2)) * ∑ y ∈ s, ENNReal.ofReal (β ξ y ω)) := by
            rw [hβs]
            ring
        _ ≤ N⁻¹ * (v⁻¹ * ∫⁻ x in cube (0 : Vec d) (m - 2), 𝒜 x ^ (p / 2)) :=
            mul_le_mul_right htot _
        _ = ljlowA_quenchedTheta M hd hγ p m n ξ ω := by
            unfold ljlowA_quenchedTheta
            rw [← mul_assoc, ← ENNReal.mul_inv (Or.inl hN0) (Or.inl hNtop), ← hbig]
    -- Hölder's inequality removes the weight
    have hHol : ljlowB_columnMoment M (p * θ) m n Cint ξ ≤
        (∫⁻ ω, βs ω ∂M.P.toMeasure) ^ θ * (∫⁻ ω, γs ω ∂M.P.toMeasure) ^ (1 / h) := by
      have hθh1 : θ + 1 / h = 1 := by
        rw [hθ]
        ring
      refine le_trans (lintegral_mono fun ω ↦ ?_) (ENNReal.lintegral_mul_norm_pow_le hβm hγm
        hθ0.le (by positivity) hθh1)
      have hα0 (y : Fin d → ℤ) : 0 ≤ Cint.indicator (fun z ↦ B ξ z ω ^ (p * θ)) y :=
        Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (hB0 _ _ _) _) _
      rw [Corollaries.LLN.cellAvg_eq_sum (finite_cellIndex d n (m - 2)), ← hsdef,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hs0.card_pos), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hα0 y, ENNReal.div_eq_inv_mul]
      have hterm : ∀ y ∈ s, ENNReal.ofReal (Cint.indicator (fun z ↦ B ξ z ω ^ (p * θ)) y) =
          ENNReal.ofReal (β ξ y ω) ^ θ *
            ENNReal.ofReal (ljlowA_weight M m n y (Ξ y ω) ω ^ r) ^ (1 / h) := by
        intro y _
        by_cases hyC : y ∈ Cint
        · have hW0 := hWpos y ω
          simp only [hβ, Set.indicator_of_mem hyC]
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg (hB0 _ _ _) _)
              (Real.rpow_nonneg hW0.le _)) hθ0.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hW0.le _) (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hB0 _ _ _) _)
              (Real.rpow_nonneg hW0.le _)) _),
            Real.mul_rpow (Real.rpow_nonneg (hB0 _ _ _) _) (Real.rpow_nonneg hW0.le _),
            ← Real.rpow_mul (hB0 _ _ _), ← Real.rpow_mul hW0.le, ← Real.rpow_mul hW0.le,
            mul_assoc, ← Real.rpow_add hW0]
          have h0 : -(p / 2) * θ + r * (1 / h) = 0 := by
            rw [hθ, hr]
            field_simp
            ring
          rw [h0, Real.rpow_zero, mul_one]
        · simp only [hβ, Set.indicator_of_notMem hyC, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hθ0, zero_mul]
      have hH := ENNReal.inner_le_Lp_mul_Lq s
        (fun y ↦ ENNReal.ofReal (β ξ y ω) ^ θ)
        (fun y ↦ ENNReal.ofReal (ljlowA_weight M m n y (Ξ y ω) ω ^ r) ^ (1 / h))
        (p := θ⁻¹) (q := h) (Real.holderConjugate_iff.2
          ⟨(one_lt_inv₀ hθ0).2 (by
            rw [hθ]
            exact sub_lt_self _ (by positivity)), by rw [inv_inv, ← one_div]; exact hθh1⟩)
      simp only [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', inv_mul_cancel₀ hh0.ne',
        ENNReal.rpow_one, one_div, inv_inv] at hH
      rw [Finset.sum_congr rfl hterm]
      simp only [one_div, hβs, hγs]
      refine (mul_le_mul_right hH _).trans_eq ?_
      have hNN : N⁻¹ ^ θ * N⁻¹ ^ h⁻¹ = N⁻¹ := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 hNtop) (ENNReal.inv_ne_top.2 hN0),
          ← one_div h, hθh1, ENNReal.rpow_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hh0.le), mul_mul_mul_comm, hNN]
    have hγint : ∫⁻ ω, γs ω ∂M.P.toMeasure ≤ ENNReal.ofReal (CW ^ r) := by
      rw [hγs, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hN0),
        lintegral_finsetSum' s fun y _ ↦ ((hweight y).1.pow_const _).ennreal_ofReal]
      refine (mul_le_mul_right (Finset.sum_le_sum fun y _ ↦ (hweight y).2) _).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← hN, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop,
        one_mul]
    have hpow : ljlowB_columnMoment M (p * θ) m n Cint ξ ^ (h / (h - 1)) ≤
        (∫⁻ ω, βs ω ∂M.P.toMeasure) * ENNReal.ofReal (CW ^ (p / 2)) := by
      refine (ENNReal.rpow_le_rpow (hHol.trans (mul_le_mul_right
        (ENNReal.rpow_le_rpow hγint (by positivity)) _))
        (zero_le_one.trans hh'1)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hh'1), ← ENNReal.rpow_mul, hθh,
        ENNReal.rpow_one, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hCW0.le _)
          (mul_nonneg (by positivity) (zero_le_one.trans hh'1)), ← Real.rpow_mul hCW0.le]
      congr 3
      rw [hr]
      field_simp
    refine (mul_le_mul_right hpow _).trans (le_trans (le_of_eq ?_) hcell)
    rw [mul_comm (∫⁻ ω, βs ω ∂M.P.toMeasure), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have h3 : ((3 : ℝ) ^ (2 * n)) ^ (p / 2) = (3 : ℝ) ^ ((n : ℝ) * p) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hc, Real.div_rpow (by positivity) (by positivity), h3,
      Real.mul_rpow (by positivity) hCW0.le, Real.rpow_neg hCW0.le,
      Real.rpow_neg (by positivity)]
    field_simp
  -- Jensen for `E_π`
  refine (mul_le_mul_right (ljlowA_rpow_lintegral_le π _ hh'1) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hsingle

end LagrangianIntermittency.PathMoments
