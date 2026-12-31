module

public import IntermittentField.Exponents.Joining.Main.Nu
public import QuenchedIntermittency.Ext.UpdB.Extended.JoinWindow
public import QuenchedIntermittency.Ext.UpdB.Extended.Root
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Ext.Scale.Limit
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.UpdB.Extended.Oscillation

/-!
# The joining inequality at high orders

`sections/12-order.tex:92-100` (`e.ord1.join`), before the sum over the depths: at the orders
`2 ≤ p ≤ γ ^ (-1 + δ)` and for `N = N₁ + N₂`,
`𝒮⁰_p(N) ^ (1 / p) ≤ K (N + 3) ^ (31 + d) 𝒮⁰_p(N₂) ^ (1 / p) F(N₁) + K`, unless `N₁` is at most
logarithmic in `N` or `N₂` is bounded. The hypothesis is the window bound of `order_window`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The average of the window bounds over the windows of scale `-N₁`, and the limit `ν ↓ 0`. The
gap is `k` and the oscillations have the depth `J = N₁ - k`. -/
theorem order_join_limit (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ Co : ℝ, 0 < Co ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ k J jd : ℕ), 2 ≤ N₂ → 2 ≤ J → N₁ = J + k →
      ∀ T c : ℝ, 0 ≤ T →
        (∀ (ν : {v : ℝ // 0 < v}) (a : Fin d) (z : Fin d → ℤ), z ∈ cellIndex d 0 N₁ →
          cube ((3 : ℝ) ^ (-(N₁ : ℤ) + k) • fun i ↦ (exjmain_zs k z i : ℝ)) (-(N₁ : ℤ) + k + jd + 4) ⊆
            Metric.ball (0 : Vec d) (1 / 4) ∧
          ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-((N₁ : ℤ) + N₂)) e' p
              (childWindow N₁ (baseWindow d 0) z)
              (exjGrad { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal T * (Finset.Icc (-((N₁ : ℤ) + N₂) + 2) (-(N₁ : ℤ))).sup
              (structureFunction { M with nu := ν.1, nu_pos := ν.2 } (-((N₁ : ℤ) + N₂)) e' e' p) *
            ∫⁻ ω, ENNReal.ofReal (exjOsc { M with nu := ν.1, nu_pos := ν.2 }
                ((3 : ℝ) ^ (-(N₁ : ℤ) + k) • fun i ↦ (exjmain_zs k z i : ℝ)) (-(N₁ : ℤ) + k + jd + 4)
                (Pi.single a 1) ω) ^ p ∂M.P.toMeasure + ENNReal.ofReal c) →
        exexistSeq M e' p (N₁ + N₂) ≤ ENNReal.ofReal ((d : ℝ) ^ p) *
          (ENNReal.ofReal T * exexistSeq M e' p N₂ *
            ENNReal.ofReal (Co * 9 ^ d * orderF M e' p J ^ p) + ENNReal.ofReal c) := by
  obtain ⟨γ₁, hγ₁, HL⟩ := scale_limit d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HS⟩ := order_tendsto_structureMax d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HG⟩ := exosc_sum_limit d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, HO⟩ := order_oscillation_sum d hd cstar hcstar hδ
  obtain ⟨γ₅, hγ₅, HB⟩ := orderRoot_bounds d hd cstar hcstar hδ
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, fun γ hγ hle p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  obtain ⟨Co, hCo, HO⟩ := HO γ hγ hle₄ p hp
  obtain ⟨K₁, -, HB⟩ := HB γ hγ hle₅ p hp
  refine ⟨Co, hCo, ?_⟩
  intro M hM hrot e' he N₁ N₂ k J jd h₂ hJ hN T c hT hwin
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h₁Z : (2 : ℤ) ≤ N₁ := by omega
  have h₂Z : (2 : ℤ) ≤ N₂ := by omega
  have hJZ : (N₁ : ℤ) - k = J := by omega
  have := ivlim_neBot
  have hν (ν : {v : ℝ // 0 < v}) := exjmain_nu_bound { M with nu := ν.1, nu_pos := ν.2 }
    h₁Z h₂Z e' hp₁ k jd (ENNReal.ofReal T) _ (ENNReal.ofReal c)
    (fun a z hz ↦ hwin ν a z (by simpa using hz))
  rw [hJZ] at hν
  have hcubes := (hν ⟨1, one_pos⟩).1
  have hw (m : Fin d → ℤ) (hm : m ∈ exjmain_Z d N₁ k) : 0 ≤ exjmain_w d N₁ k m ∧
      exjmain_w d N₁ k m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
      cube (latticePt (-(J : ℤ)) m) (((jd + 4 : ℕ) : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4) :=
    ⟨exjmain_w_nonneg d N₁ k m, by
      have := exjmain_w_le d h₁Z k m
      rwa [hJZ] at this, hcubes m hm⟩
  have hosc (a : Fin d) := HO M hM hrot e' (Pi.single a 1) he (by simp [vecNorm]) (jd + 4) (9 ^ d)
    (by positivity) J hJ (exjmain_Z d N₁ k) (exjmain_w d N₁ k) hw
  have hX := HL γ hγ hle₁ M hM hrot e' he p hp₀ ((N₁ : ℤ) + N₂) (by omega)
  rw [exexistSeq_eq M e' p (n := N₁ + N₂) _ (by push_cast; rfl)] at hX
  have hS := HS γ hγ hle₂ M hM hrot e' he p hp.1 (-((N₁ : ℤ) + N₂)) (-(N₁ : ℤ)) N₂ h₂ (by ring)
  have hSfin : exexistSeq M e' p N₂ ≠ ⊤ := by
    rw [(HB M hM hrot e' he).1]
    exact ENNReal.ofReal_ne_top
  have hlim := exjmain_limit (A := ENNReal.ofReal ((d : ℝ) ^ (p - 1))) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_ne_top (r := T)) hX hS
    (fun a : Fin d ↦ HG γ hγ hle₃ M hM hrot p hp₀.le (jd + 4) (Pi.single a 1) J (exjmain_Z d N₁ k)
      (exjmain_w d N₁ k) fun m hm ↦ ⟨(hw m hm).1, (hw m hm).2.2⟩)
    hSfin (fun a ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hosc a))
    (Eventually.of_forall fun ν ↦ (hν ν).2)
  refine hlim.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦
    add_le_add (mul_le_mul' le_rfl (hosc a)) le_rfl)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hd₀.ne',
    div_mul_cancel₀ _ hd₀.ne']

/-- The gap `h + ⌈2 log₃ (N + 2)⌉` costs a polynomial factor. -/
private theorem gap_le {h N : ℕ} {g : ℤ} (hg : g = h + ⌈2 * Real.logb 3 ((N : ℝ) + 2)⌉) :
    (3 : ℝ) ^ (g : ℝ) ≤ 3 ^ (h + 1) * ((N : ℝ) + 3) ^ 2 := by
  have h₁ : (g : ℝ) ≤ h + (2 * Real.logb 3 ((N : ℝ) + 2) + 1) := by
    rw [hg]
    push_cast
    linarith only [(Int.ceil_lt_add_one (2 * Real.logb 3 ((N : ℝ) + 2))).le]
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  calc (3 : ℝ) ^ (g : ℝ) ≤ (3 : ℝ) ^ (((h + 1 : ℕ) : ℝ) + Real.logb 3 ((N : ℝ) + 2) * (2 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h₁])
    _ = 3 ^ (h + 1) * ((N : ℝ) + 2) ^ 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hN, Real.rpow_natCast]
    _ ≤ _ := by gcongr; norm_num

/-- **(e.ord1.join), at one depth.** The two exceptional cases are those in which the first length
is at most logarithmic in the total length, or the second is bounded. -/
theorem order_join_of_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hwindow :
      ∃ jd cd : ℕ, 2 ≤ cd ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)), ∃ C : ℝ, 0 < C ∧
        ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (N₁ N₂ : ℤ), 2 ≤ N₁ → 2 ≤ N₂ →
        let h := (blockLength (3 / 4) γ).toNat
        let g := (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉
        (h : ℤ) + 2 ≤ N₂ → g + cd ≤ N₁ →
        ∀ (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        ∀ (w : Window d), w.rot = 1 → w.scale = -N₁ → cube w.centre (-N₁ - 2) ⊆ cube 0 (-2) →
        ∀ zs : Fin d → ℤ,
          (∀ i, |w.centre i - (3 : ℝ) ^ (-N₁ + g) * zs i| ≤ (3 : ℝ) ^ (-N₁ + g) / 2) →
        cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4) ⊆
            Metric.ball (0 : Vec d) (1 / 4) ∧
          ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p w
              (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
                (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0))
            ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * (((N₁ + N₂ : ℝ) + 3) ^ (30 * p)) *
              (3 : ℝ) ^ (((d : ℝ) + γ) * (g : ℝ) * p / 2)) *
              (Finset.Icc (-(N₁ + N₂) + 2) (-N₁)).sup
                (structureFunction M (-(N₁ + N₂)) e' e' p) *
            ∫⁻ ω, ENNReal.ofReal (cubeOscillation
                (cube ((3 : ℝ) ^ (-N₁ + g) • fun i ↦ (zs i : ℝ)) (-N₁ + g + jd + 4)) (-N₁ + g + jd + 4)
                (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
                  (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p
              ∂M.P.toMeasure + ENNReal.ofReal C) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
      ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ a b t : ℕ, 2 ≤ a → 2 ≤ b →
        (3 : ℝ) ^ a ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (d + 29 + 2) ∨ (3 : ℝ) ^ b ≤ K ∨
          orderRoot M e' p (a + b + t) ≤ K * ((a + b + t : ℕ) + 3 : ℝ) ^ (d + 29 + 2) *
            orderRoot M e' p (b + t) * orderF M e' p a + K := by
  obtain ⟨jd, cd, hcd, γ₁, hγ₁, HW⟩ := hwindow
  obtain ⟨γ₂, hγ₂, HJ⟩ := order_join_limit d hd cstar hcstar hδ
  obtain ⟨γ₃, hγ₃, HB⟩ := orderRoot_bounds d hd cstar hcstar hδ
  refine ⟨min (min γ₁ γ₂) (min γ₃ 1), by positivity, fun γ hγ hle p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hγ₁'⟩ := hle
  obtain ⟨Cw, hCw, HW⟩ := HW γ hγ hle₁ p hp
  obtain ⟨Co, hCo, HJ⟩ := HJ γ hγ hle₂ p hp
  obtain ⟨K₁, -, HB⟩ := HB γ hγ hle₃ p hp
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = (blockLength (3 / 4) γ).toNat := ⟨_, rfl⟩
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (d * (Cw * (Co * 9 ^ d)) ^ (1 / p)) * 3 ^ ((h + 1) * (d + 1)) := ⟨_, rfl⟩
  have hA₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = d * Cw ^ (1 / p) := ⟨_, rfl⟩
  have hA'₀ : 0 < A' := by rw [hA']; positivity
  refine ⟨3 ^ (h + 1 + cd) + 3 ^ (h + 2) + A + A', ?_, ?_⟩
  · have : (1 : ℝ) ≤ 3 ^ (h + 2) := one_le_pow₀ (by norm_num)
    have h₃ : (0 : ℝ) < 3 ^ (h + 1 + cd) := by positivity
    linarith only [this, h₃, hA₀, hA'₀]
  intro M hM hrot e' he a b t ha hb
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = a + b + t := ⟨_, rfl⟩
  rw [← hNdef]
  have hX : (1 : ℝ) ≤ (N : ℝ) + 3 := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith only [this]
  have hX₀ : (0 : ℝ) < (N : ℝ) + 3 := zero_lt_one.trans_le hX
  have h₁₀ : (0 : ℝ) < 3 ^ (h + 1 + cd) := by positivity
  have h₂₀ : (0 : ℝ) < 3 ^ (h + 2) := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = h + ⌈2 * Real.logb 3 ((N : ℝ) + 2)⌉ := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := by
    have := Int.ceil_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.logb_nonneg (b := 3)
      (by norm_num) (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith only [hX])))
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = g := ⟨g.toNat, Int.toNat_of_nonneg hg₀⟩
  have hgap := gap_le hg
  rw [Int.cast_natCast, Real.rpow_natCast] at hgap
  rcases Nat.lt_or_ge a (k + cd) with hlt | hge
  · left
    calc (3 : ℝ) ^ a ≤ 3 ^ (k + cd) := pow_le_pow_right₀ (by norm_num) hlt.le
      _ = 3 ^ k * 3 ^ cd := pow_add ..
      _ ≤ 3 ^ (h + 1) * ((N : ℝ) + 3) ^ 2 * 3 ^ cd := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = 3 ^ (h + 1 + cd) * ((N : ℝ) + 3) ^ 2 := by rw [pow_add _ (h + 1)]; ring
      _ ≤ _ := mul_le_mul (by linarith only [h₂₀, hA₀, hA'₀])
          (pow_le_pow_right₀ hX (by omega)) (by positivity) (by positivity)
  right
  rcases Nat.lt_or_ge b (h + 2) with hlt | hgb
  · left
    exact (pow_le_pow_right₀ (by norm_num) hlt.le).trans (by linarith only [h₁₀, hA₀, hA'₀])
  right
  obtain ⟨J, rfl⟩ : ∃ J, a = J + k := ⟨a - k, by omega⟩
  obtain ⟨hroot, hmono, hlow, hup⟩ := HB M hM hrot e' he
  have hs (n : ℕ) : 0 ≤ orderRoot M e' p n := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hlow n)
  have hr := orderWeight_pos
  have hFm : orderF M e' p J ≤ orderF M e' p (J + k) := orderSmooth_monotone hmono hs hr
    (by positivity) orderGrowth_mul_weight_lt_one hup (Nat.le_add_right _ _)
  have hF₀ (n : ℕ) : 0 ≤ orderF M e' p n := orderSmooth_nonneg hr hs n
  let T : ℝ := Cw * ((N : ℝ) + 3) ^ (30 * p) * (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) * p / 2)
  have hT₀ : 0 ≤ T := by positivity
  have hNZ : ((J + k : ℕ) : ℤ) + ((b + t : ℕ) : ℤ) = N := by rw [hNdef]; push_cast; ring
  have hNR : (((J + k : ℕ) : ℤ) : ℝ) + (((b + t : ℕ) : ℤ) : ℝ) = N := by exact_mod_cast hNZ
  have key := HJ M hM hrot e' he (J + k) (b + t) k J jd (by omega) (by omega) rfl T Cw hT₀
    (fun ν m z hz ↦ by
      have h := HW { M with nu := ν.1, nu_pos := ν.2 } hM hrot ((J + k : ℕ) : ℤ) ((b + t : ℕ) : ℤ)
        (by omega) (by omega)
      dsimp only at h
      rw [← hh, hNR, ← hg] at h
      have h' := h (by omega) (by omega) e' (Pi.single m 1) he (by simp [vecNorm])
        (childWindow (J + k) (baseWindow d 0) z) rfl
        (by simp only [childWindow, baseWindow]; omega)
        (exjmain_child_cube (N₁ := ((J + k : ℕ) : ℤ)) (by omega) (by rwa [Int.toNat_natCast])) (exjmain_zs k z)
        (exjmain_zs_dist (N₁ := ((J + k : ℕ) : ℤ)) (by omega) k z)
      simpa only [Int.cast_natCast] using h')
  rw [show J + k + (b + t) = N by omega] at key
  -- the `p`-th root
  have hmain : orderRoot M e' p N ^ p ≤ (d : ℝ) ^ p * (T * orderRoot M e' p (b + t) ^ p *
      (Co * 9 ^ d * orderF M e' p J ^ p) + Cw) := by
    rw [hroot, hroot, ← ENNReal.ofReal_mul hT₀, ← ENNReal.ofReal_mul (by
        have := Real.rpow_nonneg (hs (b + t)) p; positivity),
      ← ENNReal.ofReal_add (by
        have := Real.rpow_nonneg (hs (b + t)) p
        have := Real.rpow_nonneg (hF₀ J) p
        positivity) hCw.le, ← ENNReal.ofReal_mul (by positivity)] at key
    refine (ENNReal.ofReal_le_ofReal_iff ?_).1 key
    have := Real.rpow_nonneg (hs (b + t)) p
    have := Real.rpow_nonneg (hF₀ J) p
    positivity
  have hT : T ^ (1 / p) = Cw ^ (1 / p) * ((N : ℝ) + 3) ^ (30 : ℕ) *
      (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCw.le (by positivity),
      ← Real.rpow_mul hX₀.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 2
    · congr 1; field_simp; norm_num
    · field_simp
  have hroots {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp₀.ne', Real.rpow_one]
  have hsb := Real.rpow_nonneg (hs (b + t)) p
  have hFJ := Real.rpow_nonneg (hF₀ J) p
  have h₃ : orderRoot M e' p N ≤ d * (T ^ (1 / p) * orderRoot M e' p (b + t) *
      ((Co * 9 ^ d) ^ (1 / p) * orderF M e' p J) + Cw ^ (1 / p)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hs N) p) hmain (by positivity : 0 ≤ 1 / p)
    rw [hroots (hs N), Real.mul_rpow (by positivity) (by positivity), hroots hd₀.le] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hd₀.le)
    refine (Real.rpow_add_le_add_rpow (by positivity) hCw.le (by positivity)
      ((div_le_one hp₀).2 hp₁)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hT₀ hsb, hroots (hs (b + t)),
      Real.mul_rpow (by positivity) hFJ, hroots (hF₀ J)]
  have hgpow : (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) / 2) ≤
      3 ^ ((h + 1) * (d + 1)) * ((N : ℝ) + 3) ^ (d + 1) := by
    calc (3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) / 2) ≤ ((3 : ℝ) ^ k) ^ (((d + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : γ * (k : ℝ) ≤ 1 * k := mul_le_mul_of_nonneg_right hγ₁' k.cast_nonneg
          push_cast
          linarith only [this]
      _ ≤ (3 ^ (h + 1) * ((N : ℝ) + 3) ^ 2) ^ (((d + 1 : ℕ) : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hgap (by positivity)
      _ = ((3 : ℝ) ^ (h + 1)) ^ (((d + 1 : ℕ) : ℝ) / 2) * ((N : ℝ) + 3) ^ (d + 1) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (_ + 3) 2,
            ← Real.rpow_mul hX₀.le, ← Real.rpow_natCast (_ + 3) (d + 1)]
          congr 2
          push_cast
          ring
      _ ≤ ((3 : ℝ) ^ (h + 1)) ^ ((d + 1 : ℕ) : ℝ) * ((N : ℝ) + 3) ^ (d + 1) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
            (one_le_pow₀ (by norm_num)) ?_) (by positivity)
          exact half_le_self (by positivity)
      _ = _ := by rw [Real.rpow_natCast, ← pow_mul]
  have hrest : 0 ≤ orderRoot M e' p (b + t) * orderF M e' p (J + k) := mul_nonneg (hs _) (hF₀ _)
  have hkey : d * (T ^ (1 / p) * orderRoot M e' p (b + t) *
      ((Co * 9 ^ d) ^ (1 / p) * orderF M e' p J)) ≤
        A * ((N : ℝ) + 3) ^ (d + 29 + 2) * (orderRoot M e' p (b + t) * orderF M e' p (J + k)) := by
    have hconst : (Cw * (Co * 9 ^ d)) ^ (1 / p) = Cw ^ (1 / p) * (Co * 9 ^ d) ^ (1 / p) :=
      Real.mul_rpow hCw.le (by positivity)
    have h₄ : 0 ≤ d * Cw ^ (1 / p) * (Co * 9 ^ d) ^ (1 / p) * ((N : ℝ) + 3) ^ 30 := by positivity
    rw [hT, hA, hconst]
    calc _ = d * Cw ^ (1 / p) * (Co * 9 ^ d) ^ (1 / p) * ((N : ℝ) + 3) ^ 30 *
          ((3 : ℝ) ^ (((d : ℝ) + γ) * (k : ℝ) / 2) *
            (orderRoot M e' p (b + t) * orderF M e' p J)) := by ring
      _ ≤ d * Cw ^ (1 / p) * (Co * 9 ^ d) ^ (1 / p) * ((N : ℝ) + 3) ^ 30 *
          (3 ^ ((h + 1) * (d + 1)) * ((N : ℝ) + 3) ^ (d + 1) *
            (orderRoot M e' p (b + t) * orderF M e' p (J + k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hgpow (mul_le_mul_of_nonneg_left hFm (hs _))
            (mul_nonneg (hs _) (hF₀ _)) (by positivity)) h₄
      _ = _ := by ring
  have hAK : A ≤ 3 ^ (h + 1 + cd) + 3 ^ (h + 2) + A + A' := by linarith only [h₁₀, h₂₀, hA'₀]
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK
    (by positivity : 0 ≤ ((N : ℝ) + 3) ^ (d + 29 + 2))) hrest
  rw [mul_add, ← hA'] at h₃
  rw [mul_assoc _ (orderRoot M e' p (b + t))]
  linarith only [h₃, hkey, h₅, h₁₀, h₂₀, hA₀]

end QuenchedIntermittency
