module

public import QuenchedIntermittency.Moments.Window.Spatial.WindowMoment
public import IntermittentField.Frozen.Defs.chainOscillation
import QuenchedIntermittency.Moments.Scales.Near.Geometry
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Inviscid.Cells.Structure
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Dissipation.Moments.Osc.Averages
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Variance.Main.Cells
import LagrangianIntermittency.Cubes.Oscillation.Measurable

import IntermittentField.Exponents.Second.Step

import QuenchedIntermittency.Ext.UpdB.OrderWideScale.WindowAverage
import QuenchedIntermittency.Ext.Window.OrderRestriction

/-! # Averaging the one-window bound over near-scale windows -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On_nonneg)
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ}

private noncomputable def qiscaleB_window (l : ℤ) (z : Fin d → ℤ) : Window d :=
  ⟨1, latticePt (l - 2) z, l, ⟨z, rfl⟩⟩

/-- Average the one-window estimate over the partition at scale `l - 2`,
keeping the chain oscillation moment on the full outer cube. -/
theorem qiscaleB_window_average_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (u : Vec d), vecNorm u = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 7 ≤ m →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p)
      ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * structureFn M e p l n hn *
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y (l + jd + 5) ω ^ (10 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  obtain ⟨D, -, H⟩ := qiwinB2_window_of_growth d hd hcstar hκ hjd
  obtain ⟨C, hC, c₀, hc₀, H⟩ := H D le_rfl
  let K : ℝ := (3 : ℝ) ^ (1 + (d : ℝ) / 2)
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨C * K, one_le_mul_of_one_le_of_one_le hC hK, c₀, hc₀, fun c hc Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc Cmol hCmol
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot hrd n hmol hGrowth e he m l hn hm ξ hξ
  classical
  let I := cellIndex d (l - 2) (m - 2)
  let J := cellIndex d n (l - 2)
  let L := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex ..).fintype
  let : Fintype J := (finite_cellIndex ..).fintype
  let : Fintype L := (finite_cellIndex ..).fintype
  let : Nonempty I := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let : Nonempty J := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  let hnl : n ≤ l - 2 := by omega
  let hlm : l - 2 ≤ m - 2 := by omega
  let t : I × J ≃ L := crvar2Equiv hnl hlm
  let w (a : I) := qiscaleB_window l a.1
  have hI (a : I) : cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m := by
    have hcellIn : cube (latticePt (l - 2) a.1) (l - 2) ⊆ cube 0 (m - 2) := by
      simpa only [zero_add, latticePt] using (cube_cellPartition hlm (0 : Vec d)).2.1 a.1 a.2
    intro y hy
    have hy' := mem_cube_iff_norm_sub_lt.mp (hcellIn hy)
    exact mem_cube_iff_norm_sub_lt.mpr (hy'.trans_le (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (show m - 2 ≤ m by omega)) (by norm_num)))
  let F (z : L) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z.1) n) ω) ξ) ^ p
  let r : ℝ := 10 / 7 * p
  have hp : 0 ≤ p := by linarith [hr.2.2.1]
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  let G (z : L) (ω : ℤ → ShellField d) :=
    chainOscillation M m ξ n z.1 (l + jd + 5) ω ^ r
  let A (a : I) (ω : ℤ → ShellField d) := cellAvg J fun b ↦ F (t (a, b)) ω
  let B (a : I) (ω : ℤ → ShellField d) := cellAvg J fun b ↦ G (t (a, b)) ω
  let μ := M.P.toMeasure
  let Q (a : I) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (B a ω) ∂μ
  have hF (z : L) : Measurable (F z) := by
    have hz : z.1 - 0 ∈ cellIndex d n (m - 2) := by simpa only [sub_zero] using z.2
    have heq ω := cubeMatrix_eq_cellMatrix M.nu_pos (show n + 2 ≤ m by omega) hz ω
    dsimp [F]
    simp_rw [← TwoLevel.latticePt_zero (d := d) n, heq]
    apply Measurable.pow_const _ p
    have hc : Continuous fun D : Mat d ↦ vecNorm (matVecMul D ξ) := by
      unfold vecNorm matVecMul
      fun_prop
    exact hc.measurable.comp (Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos _ hz i j)
  have hG (z : L) : Measurable (G z) :=
    (LagrangianIntermittency.limomA_measurable_chainOscillation M m ξ (by omega) z.2).pow_const _
  have hA (a : I) : Measurable (A a) := by
    simp only [A, cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun b _ ↦ hF (t (a, b))).div_const _
  have hB (a : I) : Measurable (B a) := by
    simp only [B, cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun b _ ↦ hG (t (a, b))).div_const _
  have hA₀ (a : I) (ω) : 0 ≤ A a ω :=
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hosc₀ (z : L) (ω) : 0 ≤ chainOscillation M m ξ n z.1 (l + jd + 5) ω :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  have hB₀ (a : I) (ω) : 0 ≤ B a ω :=
    div_nonneg (finsum_nonneg fun b ↦ Real.rpow_nonneg (hosc₀ (t (a, b)) ω) _) (Nat.cast_nonneg _)
  have hcentre (a : I) : latticePt n ((3 : ℤ) ^ (l - 2 - n).toNat • a.1) = (w a).centre :=
    crvar2_latticePt_smul hnl a.1
  have hcell (a : I) (b : J) :
      latticePt n (t (a, b)).1 = (w a).centre + (3 : ℝ) ^ n • fun j ↦ (b.1 j : ℝ) := by
    rw [crvar2Equiv_val hnl hlm, crvar2Fine, add_comm]
    exact qiwinB2_latticePt_add (w a) (hcentre a) b.1
  have hAeq (a : I) (ω) : windowCellAvg M n m p (w a) hn (hI a) ξ ω = ENNReal.ofReal (A a ω) := by
    unfold windowCellAvg
    change ENNReal.ofReal (cellAvg {z | latticePt n z ∈ cube (w a).centre ((w a).scale - 2)}
      (fun z ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z.1) n) ω) ξ) ^ p)) = _
    apply congrArg ENNReal.ofReal
    rw [qiwinB2_cellAvg_eq (w a) (hcentre a) (fun z ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)]
    dsimp only [A, F, cellAvg]
    rw [Nat.card_coe_set_eq, ← finsum_set_coe_eq_finsum_mem]
    congr 1
    apply congrArg finsum
    funext b
    rw [crvar2Equiv_val hnl hlm, crvar2Fine, add_comm]
  have hpoint (a : I) :
      (∫⁻ ω, ENNReal.ofReal (A a ω) ∂μ) ≤
        (ENNReal.ofReal ((C * K) ^ p) * structureFn M e p l n hn) * Q a ^ (7 / 10 : ℝ) := by
    obtain ⟨x, hx⟩ := quenched_round (w a).centre l
    have hw : (w a).centre ∈ cube 0 (m - 2) := ivcells_mem_cellIndex.mp a.2
    obtain ⟨hU, hcubes⟩ := qiscaleB_window_cubes (by omega : l + jd + 6 ≤ m) hw hx
    have hW := H hr M hM hrot hrd n hmol
      (fun hp j ↦ hGrowth hp (Pi.single j 1) (extwo_vecNorm_single j)) e he m l hn (by omega) (w a) (latticePt l x)
      rfl rfl hx hU ξ hξ
    simp_rw [hAeq] at hW
    refine hW.trans ?_
    have hosc (b : J) (ω) : cubeOscAvg M (l + jd) m (latticePt l x) ξ (subset_closure.trans hU) ω ≤
        ENNReal.ofReal K * ENNReal.ofReal (chainOscillation M m ξ n (t (a, b)).1 (l + jd + 5) ω) := by
      have hy : latticePt n (t (a, b)).1 ∈ cube (w a).centre (l - 2) := by
        rw [hcell]
        have hmem := ivcells_mem_cellIndex.mp b.2
        rw [mem_cube_iff_norm_sub_lt, sub_zero] at hmem
        rwa [mem_cube_iff_norm_sub_lt, add_sub_cancel_left]
      exact qiscaleB_osc_le M _ ξ _ (hcubes _ hy).1 (hcubes _ hy).2 ω
    have hInt : (∫⁻ ω, cubeOscAvg M (l + jd) m (latticePt l x) ξ (subset_closure.trans hU) ω ^ r ∂μ) ≤
        ENNReal.ofReal (K ^ r) * Q a := by
      dsimp only [Q, B]
      rw [osc_lintegral_cellAvg μ J _ (fun b ↦ hG (t (a, b)))
        (fun b ω ↦ Real.rpow_nonneg (hosc₀ (t (a, b)) ω) _)]
      have hterm (b : J) : (∫⁻ ω, cubeOscAvg M (l + jd) m (latticePt l x) ξ (subset_closure.trans hU) ω ^ r ∂μ) ≤
          ENNReal.ofReal (K ^ r) * ∫⁻ ω, ENNReal.ofReal (G (t (a, b)) ω) ∂μ := by
        rw [← lintegral_const_mul _ (hG (t (a, b))).ennreal_ofReal]
        apply lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hosc b ω) hr₀).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀, ← ENNReal.ofReal_rpow_of_nonneg
          (zero_le_one.trans hK) hr₀, ← ENNReal.ofReal_rpow_of_nonneg (hosc₀ _ _) hr₀]
      have hcard : (Fintype.card J : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hnorm : ENNReal.ofReal ((Nat.card J : ℝ)⁻¹) * (Fintype.card J : ℝ≥0∞) = 1 := by
        rw [Nat.card_eq_fintype_card, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
          ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)]
      conv_lhs => rw [← one_mul (∫⁻ ω, _ ∂μ), ← hnorm, mul_assoc, ← nsmul_eq_mul,
        ← Finset.card_univ (α := J), ← Finset.sum_const]
      simpa only [← Finset.mul_sum, mul_left_comm] using
        mul_le_mul' (le_refl (ENNReal.ofReal ((Nat.card J : ℝ)⁻¹)))
          (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hterm b)
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hInt (by norm_num))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (7 / 10 : ℝ)),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hK) _) (by norm_num),
      ← Real.rpow_mul (zero_le_one.trans hK), show r * (7 / 10 : ℝ) = p by dsimp [r]; ring,
      Real.mul_rpow (zero_le_one.trans hC) (zero_le_one.trans hK), ENNReal.ofReal_mul
        (Real.rpow_nonneg (zero_le_one.trans hC) _)]
    ac_rfl
  change (∫⁻ ω, ENNReal.ofReal (cellAvg L fun z ↦ F z ω) ∂μ) ≤ _
  simp_rw [show ∀ ω, cellAvg L (fun z ↦ F z ω) = cellAvg I (fun a ↦ A a ω) from
    fun ω ↦ crvar2_cellAvg_group hnl hlm (fun z ↦ F z ω)]
  rw [osc_lintegral_cellAvg μ I A hA hA₀]
  change _ ≤ _ * (∫⁻ ω, ENNReal.ofReal (cellAvg L fun z ↦ G z ω) ∂μ) ^ (7 / 10 : ℝ)
  simp_rw [show ∀ ω, cellAvg L (fun z ↦ G z ω) = cellAvg I (fun a ↦ B a ω) from
    fun ω ↦ crvar2_cellAvg_group hnl hlm (fun z ↦ G z ω)]
  rw [osc_lintegral_cellAvg μ I B hB hB₀]
  have hweight : ENNReal.ofReal ((Nat.card I : ℝ)⁻¹) = (Fintype.card I : ℝ≥0∞)⁻¹ := by
    rw [Nat.card_eq_fintype_card, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
  rw [hweight]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpoint a)).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul' le_rfl (by
    simpa only [Finset.card_univ] using order_mean_rpow_le Finset.univ Finset.univ_nonempty Q
      (r := 7 / 10) (by norm_num) (by norm_num))

/-- Average the one-window estimate over the partition at scale `l - 2`,
keeping the chain oscillation moment on the full outer cube. -/
theorem qiscaleB_window_average (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (m l : ℤ) (hn : n + 2 ≤ l), l + jd + 7 ≤ m →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ p)
      ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * structureFn M e p l n hn *
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y (l + jd + 5) ω ^ (10 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) := by
  refine qwindow_restrict_window_order (qiscaleB_window_average_of_growth d hd hcstar hκ hjd) ?_
  intro _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

end QuenchedIntermittency.Moments
