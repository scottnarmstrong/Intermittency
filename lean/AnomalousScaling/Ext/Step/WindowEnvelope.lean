module

public import AnomalousScaling.Ext.Step.RemainderCell
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Second.TwoLevel
import AnomalousScaling.Ext.Step.RootMoment
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.SecondOrder.Crude.Level
import AnomalousScaling.SecondOrder.Slopes.Data

/-! # The weighted two-level envelope for *The multifractal structure*

The size envelope of the parent-to-child comparison has its squared moment
bounded against the maximal observable on the child.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Step

/-- The order-`2p` moment of the two-level size envelope against the maximal observable.
The lower bound on `Cδ` allows the same maximal observable to be used in the slope estimate. -/
theorem step_weighted_window_envelope (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ : ℝ, 1 ≤ Cδ₀ ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ J j J₀ : ℕ, 1 ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ (k₀ k l : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
      k = residueScale n (blockLength κ M.gamma) r a →
    ∀ i : pairIndex d n k₀ k l,
    let W := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p (childWindow hs.order i)
      (coeffField M.nu k ω)
    ∃ Y : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable Y M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ k (cube (latticePt n i.1.1) k) (twoW M hs.order i ω ξ)
          (twoG M n k l i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) ∧
      (∫⁻ ω, Y ω ^ (2 * p) * W ω ∂completedLaw M) ≤
        ENNReal.ofReal (C * p * γ) ^ p * ∫⁻ ω, W ω ∂M.P.toMeasure := by
  obtain ⟨Cδ₀, cT, hδ, hcT, HW⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  refine ⟨Cδ₀, hδ, fun Cδ hCδ J j J₀ _ _ _ ↦ ?_⟩
  let Ns := j + 3 * J + 3
  let sf : ℝ := (128 * (Ns : ℝ))⁻¹
  let s₀ : ℝ := min (1 / 32) (sf / 8) / 2
  have hNs : 1 ≤ Ns := by dsimp [Ns]; omega
  have hsf : 0 < sf := by
    have := Nat.cast_pos (α := ℝ).2 (zero_lt_one.trans_le hNs)
    dsimp [sf]
    positivity
  have hs₀ : 0 < s₀ := half_pos (lt_min (by norm_num) (by positivity))
  have hsmin : s₀ < min (1 / 32) (sf / 8) := half_lt_self (lt_min (by norm_num) (by positivity))
  obtain ⟨ε₀, δcnt, CX, hε, hcnt, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  obtain ⟨EA, HA⟩ := two_level_a_of_one_le d hd cstar κ hcstar hκ Cδ (hδ.trans hCδ)
    cT hcT ε₀ δcnt CX hε hcnt hCX hreg J₀ Ns 32 sf s₀ le_rfl hsf le_rfl hs₀ hsmin
  obtain ⟨EW, HW⟩ := HW Cδ hCδ cT ⟨hcT.1, le_rfl⟩ ε₀ δcnt CX hε hcnt hCX Ns 32 s₀
    hNs ⟨hs₀, hsmin.le.trans (min_le_left _ _)⟩
  let E := max EA EW
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((E + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
      (max (4 * max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2)) 1))
  obtain ⟨hN₁, hN₂, hN₃⟩ := max_lt_iff.mp hN |>.imp_right max_lt_iff.mp
  have hN₁' : E + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 := by
    rw [mul_assoc, ← div_lt_iff₀ (mul_pos hs₀ hlog)]
    exact hN₁
  have hN₂' : max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2) < (N : ℝ) / 4 := by
    linarith only [hN₂]
  have hN₃' : 1 ≤ (N : ℝ) := hN₃.le
  let D := 2 ^ 12 * N
  obtain ⟨CtA, -, HA⟩ := HA E N D (le_max_left _ _) hN₁' hN₂' le_rfl
  obtain ⟨CtW, -, HW⟩ := HW E N D (le_max_right _ _) hN₁' hN₂' le_rfl
  let Ct := max CtA CtW
  obtain ⟨CA, cA, hCA, hcA, HA⟩ := HA Ct (le_max_left _ _)
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW Ct (le_max_right _ _)
  refine ⟨CW * CA ^ 2, min cA cW, one_le_mul_of_one_le_of_one_le hCW (one_le_pow₀ hCA),
    ⟨lt_min hcA.1 hcW.1, (min_le_left _ _).trans hcA.2⟩, ?_⟩
  intro c hc
  obtain ⟨γA, hγA, HA⟩ := HA c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γW, hγW, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min γA γW, ⟨lt_min hγA.1 hγW.1, (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hR n e e' he he' r a hmono k₀ k l hs hk i W
  have hp0 : 0 < p := zero_lt_one.trans_le hr.2.2.1
  have hrA : (γ, p) ∈ Second.orderRange 1 κ c γA := ⟨hr.1,
    hr.2.1.trans (min_le_left _ _), hr.2.2⟩
  have hrW : (γ, p) ∈ pressureRange κ c γW :=
    ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩
  let h := (blockLength κ M.gamma).toNat
  have hlen : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n (k₀ - (0 : ℕ) - 2) (k₀ - 2) := by
    rw [sub_self, Nat.cast_zero, sub_zero]
    exact ⟨fun _ ↦ dvd_zero _, so_zero_mem_cellIndex n _⟩
  obtain ⟨⟨Y, _, _, _, hY, _, _, _, hsize⟩, _⟩ := HA γ p hrA M hM hR n 0 k₀ k l hs i i.1.2 hv
  let V := childWindow hs.order i
  have hk' : V.scale = residueScale n h r a := by rw [hlen]; exact hk
  have hl : l ≤ V.scale + Ns * (h : ℤ) := by
    have hspan : l - k₀ ≤ (Ns : ℤ) * (h : ℤ) := by
      simpa only [Nat.cast_zero, sub_zero] using hs.2.2.2.2.2.2.2.2
    have h₀ := hs.order.2.1
    change l ≤ k + Ns * (h : ℤ)
    omega
  obtain ⟨T, hT, hroot⟩ := so_marked_root hk' hs.order.2.2 hl
  have hYR := hY.2 T hroot
  refine ⟨Y, hYR.1, hsize.mono (fun _ hw ξ ↦ (hw ξ).1), ?_⟩
  obtain ⟨_, hw⟩ := HW γ p hrW M hM hR n e e' he he' r a 2 (by constructor <;> norm_num) hmono V hk
  let q : ℝ := 16 * ((D : ℝ) + 3) * p
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α := ℝ) D]) hr.2.2.1
  have hqE : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have hh := step_root_square_moment (W := W) (C := ENNReal.ofReal CW) hYR hqE
    ENNReal.ofReal_ne_top (fun ι _ F E hE ↦ hw T l hT hroot ι F E fun α ↦
      ⟨(hE α).1, (hE α).2.1.trans (by decide), (hE α).2.2⟩) hp0.le
  have horder : ENNReal.ofReal (16 * ((D : ℝ) + 3) * p) ≤ 2 * ENNReal.ofReal q ∧
      2 * ENNReal.ofReal q ≤ ENNReal.ofReal (2 ^ 14 * N * (16 * ((D : ℝ) + 3)) * p) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ⟨ENNReal.ofReal_le_ofReal (by dsimp [q]; linarith only [hq]),
      ENNReal.ofReal_le_ofReal ?_⟩
    rw [show (2 ^ 14 * (N : ℝ) * (16 * ((D : ℝ) + 3)) * p) = (2 ^ 14 * (N : ℝ)) * q by
      dsimp [q]; ring]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hq)
    linarith only [hN₃']
  refine hh.trans_eq ?_
  congr 2
  dsimp only
  rw [ite_eq_left horder, ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hp0.le hr.1.le),
    ← ENNReal.ofReal_mul (zero_le_one.trans hCW)]
  congr 1
  ring

end AnomalousScaling.Step
