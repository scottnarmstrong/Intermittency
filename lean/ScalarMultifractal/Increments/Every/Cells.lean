module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.exists_inviscidExponent
import Mathlib.Analysis.Convex.Continuous
import QuenchedIntermittency.Common.Rates.PowerMean
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined
import QuenchedIntermittency.Window.Lower.Net.Slopes
import QuenchedIntermittency.Zero.Limits.Exponent
import QuenchedIntermittency.Zero.Limits.Interp
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Scale
import ScalarMultifractal.Increments.Every.Transfer

/-! # The lower rate of the cells in every direction

`sections/11-increments.tex`, the cell bound in the proof of Theorem 3.18. The bounds of `Transfer` hold on one event
for all rational orders and levels and a finite net of directions, and their factors have rate zero. Power means and
the continuity of the convex function `p ↦ ξ_p` give all real orders. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal

/-- **The cell bound at every real order.** Almost surely, for all `q ∈ [2, p_♭]`, all active slopes and all directions. -/
theorem Increments.exists_ae_cells_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdir cflat : ℝ, 0 < γdir ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pflat, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ q ∈ Set.Icc 2 pflat,
        ∀ ξ v : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm v = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          ((ξe q : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
              |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                (-((k : ℤ) + 2)) ω) ξ)| ^ q)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, δ, cv, Cv, c₁, hγ₁, hδ, hcv, hc₁, H₁⟩ :=
    Increments.exists_ae_eventually_direction_lower d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, C₂, hγ₂, hc₂, -, H₂⟩ := inviscidExponents_wellDefined d hd cstar hcstar κ hκ
  obtain ⟨γ₃, c₃, C₃, hγ₃, hc₃, -, H₃⟩ := exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨net, hnet, hcov⟩ := qiwinlowA_exists_net d hδ
  obtain ⟨e', he'⟩ := exexist_unit_vec d hd
  have hc : 0 < min c₁ (min c₂ c₃) := by positivity
  refine ⟨min γ₁ (min γ₂ γ₃), min c₁ (min c₂ c₃) / 2, by positivity, half_pos hc, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  intro pflat M hM hrot
  obtain ⟨-, H₂⟩ := H₂ γ hγ hle.2.1
  obtain ⟨-, _, H₃⟩ := H₃ γ hγ hle.2.2
  obtain ⟨ξE, hE, hconv, -⟩ := H₃ M hM hrot
  have hlt {c : ℝ} (hle : min c₁ (min c₂ c₃) ≤ c) {p : ℝ} (hp : p ∈ Set.Icc 2 pflat) :
      pflat < c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have h : 0 < (γ * blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) :=
      pos_of_mul_pos_right (show 0 < pflat by linarith only [hp.1, hp.2]) (half_pos hc).le
    exact mul_lt_mul_of_pos_right (by linarith only [hle, hc]) h
  have hu (p : ℝ) (hp : p ∈ Set.Icc 2 pflat) : ∃! x : ℝ, IsInviscidExponent M p x := (H₂ M hM hrot).1 p hp.1
    (hp.2.trans (hlt ((min_le_right _ _).trans (min_le_left _ _)) hp).le)
  have hξ (p : ℝ) (hp : p ∈ Set.Icc 2 pflat) : IsInviscidExponent M p (ξE p) := by
    rw [← Zero.qizero_inviscidExponent_eq (hu p hp) he' (hE e' he' p hp.1
      (hp.2.trans (hlt ((min_le_right _ _).trans (min_le_right _ _)) hp).le)).1]
    exact Classical.choose_spec (hu p hp).exists
  refine ⟨ξE, fun p hp ↦ ⟨hξ p hp, fun x hx ↦ (hu p hp).unique hx (hξ p hp)⟩, fun μ hμ ↦ ?_⟩
  have hev := ae_all_iff.2 fun q : ℚ ↦ ae_all_iff.2 fun η : ℚ ↦ ae_all_iff.2 fun e : net ↦
    eventually_imp_distrib_left.2 fun hq : (q : ℝ) ∈ Set.Icc 2 pflat ↦
    eventually_imp_distrib_left.2 fun hη : (η : ℝ) ∈ Set.Ioc 0 1 ↦
      H₁ γ hγ hle.1 M hM hrot μ hμ e e' (hnet e e.2) he' q hq.1 (hq.2.trans (hlt (min_le_left _ _) hq).le) η hη.1 hη.2
  filter_upwards [hev] with ω hω q hq ξ v hξ1 hv hpos
  refine Zero.qizero_liminf_real (pf := pflat) (ξf := ξE) (x := fun s k ↦ ENNReal.ofReal
    (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ |vecDot v (matVecMul (inviscidCellMatrix 0
      (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ)| ^ s)) (fun s hs hs' ↦ ?_) (fun s t hs hst k ↦ ?_)
    (fun p hp hp' ↦ ?_) hq.1 hq.2
  · -- a rational order
    have hY : 0 < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ • μ ω (cube 0 (-2))) ξ) := by
      change 0 < ξ ⬝ᵥ (_ • μ ω (cube 0 (-2))).mulVec ξ
      rw [Matrix.smul_mulVec, dotProduct_smul]
      exact mul_pos (Zero.qizero_volume_inv_pos _ _) hpos
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (lt_min zero_lt_one hY)
    obtain ⟨e, he, hve⟩ := hcov v hv
    have h := hω s η ⟨e, he⟩ ⟨hs, hs'⟩ ⟨hη, (hη'.trans_le (min_le_left _ _)).le⟩
    have hrate := Zero.qizero_liminf_of_mul (c := cv ^ (s : ℝ) * ((η : ℝ) / 2) ^ ((s : ℝ) / 2) *
      Real.exp (-(2 * growthExponent d s)) * (2 : ℝ) ^ (-(s : ℝ))) (E := Cv * γ * growthExponent d s) (s := 0)
      (x := fun k : ℕ ↦ ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
        |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ)| ^ (s : ℝ)))
      (y := fun k : ℕ ↦ inviscidStructureFn M e' (s : ℝ) ((k : ℤ) + 2) (by omega))
      (by positivity) ?_ (hξ s ⟨hs, hs'⟩ e' he').liminf_eq.ge
    · simpa only [add_zero] using hrate
    · filter_upwards [(tendsto_add_atTop_nat 2).eventually h] with k hk
      refine le_trans (le_of_eq ?_) (hk (by omega) ξ v hξ1 hv hve (hη'.trans_le (min_le_right _ _)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), zero_mul, Real.rpow_zero, mul_one]
      congr 2
      ring
  · -- power means
    have hnn (s : ℝ) : 0 ≤ cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦ |vecDot v (matVecMul
        (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ)| ^ s :=
      div_nonneg (finsum_nonneg fun y ↦ by positivity) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn s) (div_pos (hs.trans_le hst) hs).le]
    exact ENNReal.ofReal_le_ofReal (Common.qicommon_cellAvg_rpow_le _ _ (fun y ↦ abs_nonneg _) hs hst)
  · -- continuity of the exponent
    have hc := (hconv.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _)).continuousOn isOpen_Ioo
    exact (continuousAt_const.div continuousAt_id (by linarith : p ≠ 0)).mul (hc.continuousAt (Ioo_mem_nhds hp
      (hp'.trans_lt (hlt ((min_le_right _ _).trans (min_le_right _ _)) ⟨hp.le, hp'⟩))))

/-- The cell bound (In.e.cells, `11-increments.tex:172–177`) at zero viscosity, on the orders
`𝔻 = ([2, p_♭] ∩ ℚ) ∪ {2, p_♭}`: with the threshold `γ_dir` and `c_♭` of Theorem 3.18, almost surely, for all `q ∈ 𝔻`,
all active `ξ` and all unit `v`, `liminf_N N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(A_*)} |v·𝔹_Q ξ|^q ≥ ξ_q`. -/
theorem cells_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdir cflat : ℝ, 0 < γdir ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pflat, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ q ∈ Set.Icc 2 pflat,
        (q ∈ Set.range ((↑) : ℚ → ℝ) ∨ q = 2 ∨ q = pflat) →
        ∀ ξ v : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm v = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          ((ξe q : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
              |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                (-((k : ℤ) + 2)) ω) ξ)| ^ q)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  obtain ⟨γdir, cflat, hγdir, hcflat, H⟩ := Increments.exists_ae_cells_lower_rate d hd cstar hcstar κ hκ
  refine ⟨γdir, cflat, hγdir, hcflat, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hξe, H⟩ := H γ hγ hle M hM hrot
  exact ⟨ξe, hξe, fun μ hμ ↦ (H μ hμ).mono fun ω h q hq _ ↦ h q hq⟩

end ScalarMultifractal
