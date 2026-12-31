module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Increment.Excess
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Ext.Increment.PointMoment
import AnomalousScaling.Ext.Increment.ShortReadout
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddCompose
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Short-scale increment estimate

AZ, Lemma 14.15, lines 141–176.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (affineExcessRaw_congr_ae)
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

open TwoLevel Block

/-- AZ Lemma 14.15: in the range, for every shift, for `V = 3^n z + □_l`,
`L₀ ≤ l ≤ L₀ + J₀h`, and `y = 3^n z' ∈ 3^nℤ^d ∩ I_V`,
`‖ |𝐡_{V,y} − Q^t_{V,y} e'| ‖_{L^q} ≤ C √(qγ)` for every real `q ∈ [1, 16p]`. -/
theorem inc_short (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (_hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1),
    ∀ ϑ : cube (0 : Vec d) 0,
    ∀ (z : Fin d → ℤ) (l : ℤ) (hl : n + 2 ≤ l), l ≤ n + 2 + J₀ * blockLength κ γ →
    ∀ (z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (l - 2)), ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
      eLpNorm (fun ω ↦ Book.Ch02.vecNorm
          (incrementVector M.nu_pos n l hl z z' hz ϑ r hr e' he' ω -
            matVecMul (matTranspose (cellMatrix M.nu_pos hl hz ω)) e'))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, hread⟩ := inc_short_readout d hd
  let P := Real.sqrt ((3 : ℝ) ^ d) + 1
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨0, ?_⟩
  intro J j J₀ _ _ _
  obtain ⟨Ce, c₀, hCe, hc₀, hc₀max, hexcess⟩ := inc_excess_majorant d hd hcstar hκ J₀
  let C₁ := (54 * P + 4 * K) * Ce
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  let C := max 1 ((d : ℝ) * C₁)
  refine ⟨C, c₀, le_max_left _ _, hc₀, hc₀max, ?_⟩
  intro c hc hcc
  obtain ⟨γ₀, hγ₀, hγ₀max, hexcess⟩ := hexcess c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ p hp M hM hR r n hr e' he' ϑ z m hm hm' z' hz q hq hqp
  let g := (m - (n + 2)).toNat
  have hg : (g : ℤ) ≤ J₀ * blockLength κ γ := by dsimp [g]; omega
  have hmg : m = n + 2 + (g : ℤ) := by dsimp [g]; omega
  obtain ⟨δ, hδ, hδmax, hδg, hpath⟩ := hexcess γ p hp M hM hR g hg
  let x := latticePt n z
  let y := latticePt n z'
  let U := cube x m
  let a := y + (3 : ℝ) ^ n • ϑ.1
  let b := a + r • e'
  let μ := M.P.toMeasure
  let τ := ENNReal.ofReal q
  let s := Real.sqrt (q * γ)
  let V := fun ω ↦ incrementVector M.nu_pos n m hm z z' hz ϑ r hr e' he' ω -
    matVecMul (matTranspose (cellMatrix M.nu_pos hm hz ω)) e'
  have hτ : 1 ≤ τ := ENNReal.one_le_ofReal.2 hq
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  obtain ⟨hy, ha, hb, ha', hb'⟩ := inc_endpoints_subcubes hm hz ϑ hr he'
  have haU : a ∈ U := (inc_cube_subset ha (le_refl (m - 1)))
    (by rw [blk_cube_eq_ball]; exact Metric.mem_ball_self (by positivity))
  have hbU : b ∈ U := (inc_cube_subset hb (le_refl (m - 1)))
    (by rw [blk_cube_eq_ball]; exact Metric.mem_ball_self (by positivity))
  obtain ⟨v, hvm, hv⟩ := exists_measurable_increment_coordinates hd M.nu_pos x m
  have hvx (k : Fin d) (w : Vec d) : Measurable fun ω ↦ v k ω w :=
    (hvm k).comp (measurable_id.prodMk measurable_const)
  have hV (k : Fin d) : Measurable fun ω ↦ V ω k := by
    have hinc (ω) := incrementVector_eq_continuousEndpoints M.nu_pos hm z z' hz ϑ hr he' ω k
      (hv k ω).1 (hv k ω).2.1 (hv k ω).2.2
    have hmat : Measurable fun ω ↦ matVecMul (matTranspose (cellMatrix M.nu_pos hm hz ω)) e' k := by
      change Measurable fun ω ↦ ∑ i, cellMatrix M.nu_pos hm hz ω i k * e' i
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_cellMatrix M.nu_pos hm hz i k).mul_const _
    simp only [V, Pi.sub_apply, hinc]
    exact (((hvx k b).sub (hvx k a)).div_const r).sub hmat
  have hcoord (k : Fin d) : eLpNorm (fun ω ↦ V ω k) τ μ ≤ ENNReal.ofReal (C₁ * s) := by
    have hk : vecNorm (Pi.single k 1 : Vec d) = 1 := by
      rw [← Real.sqrt_sq (vecNorm_nonneg _), vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot, Pi.single_apply, mul_ite]
    obtain ⟨u, hu, huf, hug, hmajor⟩ := hpath x m (Pi.single k 1) hk
    let B := Ce * s
    have hB : 0 ≤ B := by positivity
    have hscale {i : ℤ} (hi : n - 1 ≤ i) :
        (3 : ℝ) ^ (δ * ((m : ℝ) - i)) ≤ 3 := by
      have hh : ((m : ℝ) - i) ≤ 3 + (g : ℝ) := by
        have h : m - i ≤ 3 + (g : ℤ) := by omega
        exact_mod_cast h
      have hδ' : δ * (3 + (g : ℝ)) ≤ 1 := by nlinarith only [hδg, hδmax]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left hh hδ).trans hδ')).trans (by norm_num)
    have hscale' {i : ℤ} (hi : n ≤ i) :
        (3 : ℝ) ^ (δ * ((m : ℝ) - i)) ≤ 2 := by
      have hh : ((m : ℝ) - i) ≤ 2 + (g : ℝ) := by
        have h : m - i ≤ 2 + (g : ℤ) := by omega
        exact_mod_cast h
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left hh hδ).trans hδg)).trans (by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; norm_num)
    have hvU (ω) : v k ω =ᵐ[volume.restrict U] (u ω).toFun :=
      (hv k ω).2.2.trans (huf ω).symm
    have hvL (ω) : MemLp (v k ω) 2 (volume.restrict U) := (u ω).memL2.ae_eq (hvU ω).symm
    let R (w : Vec d) (ω) := v k ω w - volumeAverage (cube w (n - 1)) (v k ω)
    have hR (w : Vec d) (hw : w ∈ cube x (m - 1)) (hwU : w ∈ U) :
        eLpNorm (R w) τ μ ≤ ENNReal.ofReal (3 * P * (3 : ℝ) ^ (n - 1) * (3 * B)) := by
      obtain ⟨Z, _, _, hZn, hZ⟩ := hmajor w hw q hq hqp
      refine inc_point_sub_average hτ (cube_isDomain x m).1 w (n - 1) hwU (inc_cube_subset hw (by omega))
        (hvm k) (fun ω ↦ (hv k ω).1) (fun ω ↦ (hv k ω).2.1) hvL (by positivity)
        (Z := fun j ↦ Z (n - 1 - (j : ℤ))) ?_ ?_
      · intro j
        refine (hZn _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hρ : (3 : ℝ) ^ δ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hδmax).trans (by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; norm_num)
        have hpow : (3 : ℝ) ^ (δ * ((m : ℝ) - ((n - 1 - (j : ℤ) : ℤ) : ℝ))) =
            (3 : ℝ) ^ (δ * ((m : ℝ) - ((n - 1 : ℤ) : ℝ))) * ((3 : ℝ) ^ δ) ^ j := by
          rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
          congr 1
          push_cast
          ring
        rw [hpow, ← mul_assoc]
        have hs' : B * (3 : ℝ) ^ (δ * ((m : ℝ) - ((n - 1 : ℤ) : ℝ))) ≤ 3 * B :=
          (mul_le_mul_of_nonneg_left (hscale (i := n - 1) le_rfl) hB).trans_eq (mul_comm _ _)
        exact mul_le_mul hs' 
          (pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) hρ j) (by positivity) (by positivity)
      · filter_upwards [hZ] with ω hω
        intro j
        have hh := hω (n - 1 - (j : ℤ)) (by omega)
        unfold affineExcessScaled
        rw [affineExcessRaw_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (inc_cube_subset hw (by omega : n - 1 - (j : ℤ) ≤ m - 1)) (hvU ω))]
        exact hh.1
    obtain ⟨Z, hZm, hZ₀, hZn, hZ⟩ := hmajor y hy q hq hqp
    have hZn' : eLpNorm (Z (n + 1)) τ μ ≤ ENNReal.ofReal (2 * B) := by
      refine (hZn _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_mul_of_nonneg_left (hscale' (i := n + 1) (by omega)) hB).trans_eq (mul_comm _ _)
    let A := fun ω ↦ |R a ω| + |R b ω|
    let G := r⁻¹ • A + (2 * K) • Z (n + 1)
    have hσ := (Annealed.sigmaBar M (n + 1)).2
    have hpoint : ∀ᵐ ω ∂μ, ‖V ω k‖ ≤ G ω := by
      filter_upwards [hZ] with ω hω
      have hh := hread M.nu_pos hm hz ϑ hr he' ω k (u ω) (hu ω) (huf ω) (hug ω)
        (v k ω) (hv k ω).1 (hv k ω).2.1 (hvU ω) (Annealed.sigmaBar M (n + 1)) hσ
      have h := hω (n + 1) (by omega)
      have ht : K * (Z (n + 1) ω + Z (n + 1) ω) = ((2 * K) • Z (n + 1)) ω := by
        change K * (Z (n + 1) ω + Z (n + 1) ω) = (2 * K) * Z (n + 1) ω
        ring
      exact hh.trans (add_le_add_right
        ((mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) hK.le).trans_eq ht) _)
    have hRm (w : Vec d) : Measurable (R w) := (hvx k w).sub
      (((hvm k).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (cube w (n - 1)))).measurable.const_mul _)
    have hRn (w : Vec d) (hw : w ∈ cube x (m - 1)) (hwU : w ∈ U) :
        eLpNorm (fun ω ↦ |R w ω|) τ μ ≤ ENNReal.ofReal (3 * P * (3 : ℝ) ^ (n - 1) * (3 * B)) :=
      (eLpNorm_norm _ (hRm w).aestronglyMeasurable).trans_le (hR w hw hwU)
    have hAn : eLpNorm A τ μ ≤ ENNReal.ofReal (18 * P * (3 : ℝ) ^ (n - 1) * B) := by
      refine (eLpNorm_add_le hτ).trans ((add_le_add (hRn a ha haU) (hRn b hb hbU)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hrscale : r⁻¹ * (3 : ℝ) ^ (n - 1) ≤ 3 := by
      rw [inv_mul_eq_div, div_le_iff₀ hr0, show n - 1 = (n - 2) + 1 by omega,
        zpow_add_one₀ three_ne_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left hr.1.le (by norm_num)
    have hAn' : eLpNorm (r⁻¹ • A) τ μ ≤ ENNReal.ofReal (54 * P * B) := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.2 hr0.le)]
      refine (mul_le_mul_right hAn _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le)]
      apply ENNReal.ofReal_le_ofReal
      convert mul_le_mul_of_nonneg_right hrscale (show 0 ≤ 18 * P * B by positivity) using 1 <;> ring
    have hslope : eLpNorm ((2 * K) • Z (n + 1)) τ μ ≤ ENNReal.ofReal (4 * K * B) := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity : 0 ≤ 2 * K)]
      refine (mul_le_mul_right hZn' _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K)]
      congr 1
      ring
    refine (eLpNorm_mono_ae_real (hV k).aestronglyMeasurable hpoint).trans
      ((eLpNorm_add_le hτ).trans ((add_le_add hAn' hslope).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [B, C₁]
    ring
  have hnorm : Measurable (fun ω ↦ vecNorm (V ω)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp (Measurable.of_eval hV)
  refine (eLpNorm_mono_real (p := τ) hnorm.aestronglyMeasurable
    (g := fun ω ↦ ∑ k, ‖V ω k‖) fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg (V ω))] using chain_vecNorm_le_sum (V ω)).trans ?_
  have hsum : (fun ω ↦ ∑ k, ‖V ω k‖) = ∑ k, (fun ω ↦ ‖V ω k‖) :=
    by
      funext ω
      rw [Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_le hτ).trans ((Finset.sum_le_sum fun k _ ↦
    (eLpNorm_norm _ (hV k).aestronglyMeasurable).trans_le (hcoord k)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    change (d : ℝ) * (C₁ * s) ≤ C * s
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end AnomalousScaling
