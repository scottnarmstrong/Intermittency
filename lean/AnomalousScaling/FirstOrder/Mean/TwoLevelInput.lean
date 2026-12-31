module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.FirstOrder.Mean.RemainderMoment
import AnomalousScaling.Weighted.Moments.Pure
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Common.Range.Arithmetic

/-! # The grandchild remainder estimate at the residue scales

Theorem t.two.level(c) provides the normalized-size majorant, and Theorem
t.wt.moments(d) bounds its pure factors at the root of the grandchild. This
is the remainder contribution of AZ 13:518–522.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

private theorem mean_marked_residue (n : ℤ) (h r b : ℕ) (hb : 1 ≤ b) :
    ∃ T : Finset ℤ, IsAdapted n h r b T ∧ residueScale n h r b ∈ T ∧ IsMarkedScales h T := by
  let T := (Finset.Icc 1 b).image (fun a : ℕ ↦ residueScale n h r a)
  have hm (a : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : residueScale n h r a ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨ha, hab⟩)
  refine ⟨T, ⟨hm, by omega⟩, hm b hb le_rfl, ?_⟩
  intro l hl k hk hne
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
  have hij : i ≠ j := fun hh ↦ hne (by rw [hh])
  rw [show residueScale n h r i - residueScale n h r j = ((i : ℤ) - j) * h by
    unfold residueScale; ring, abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
  refine (le_mul_of_one_le_left (Int.natCast_nonneg h) ?_)
  exact Int.add_one_le_of_lt (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hij)))

private theorem mean_two_mem_range {κ c γ δ : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hc : 0 < c) (hh : 0 < blockLength κ γ)
    (hsmall : γ * blockLength κ γ ≤ (c / 2) ^ 2) :
    (γ, (2 : ℝ)) ∈ admissibleRange κ c δ := by
  refine ⟨hγ, hγδ, le_rfl, ?_⟩
  have hhR : 0 < (blockLength κ γ : ℝ) := Int.cast_pos.2 hh
  have hp := mul_pos hγ hhR
  change 2 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 hp)]
  have he : Real.sqrt (γ * blockLength κ γ) ≤ c / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hsmall⟩
  linarith only [he]

/-- At the matching residue scales the cell remainder has mean of order γ, using the
statement of the two-level remainder estimate. -/
theorem exists_mean_remainder_of_if (hTwo : AnomalousScaling.Interfaces.TwoLevelCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J j J₀ : ℕ) (hj : 1 ≤ j) (hJ : j + 2 ≤ J₀) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      AEMeasurable (coarseSlope M hs i) M.P.toMeasure →
      ∀ a b : Fin d,
        let Z := fun ω ↦ cellAvg _ (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a b)
        Integrable Z M.P.toMeasure ∧ |∫ ω, Z ω ∂M.P.toMeasure| ≤ C * γ := by
  have hκpos : 0 < κ := (show (0 : ℝ) < 2 / 3 by norm_num).trans hκ.1
  let Nstar := j + 3 * J + 3
  let sf : ℝ := (256 * (Nstar : ℝ))⁻¹
  let s₀ : ℝ := sf / 16
  have hNs : 1 ≤ Nstar := by dsimp [Nstar]; omega
  have hNsR : (1 : ℝ) ≤ Nstar := by exact_mod_cast hNs
  have hsf : 0 < sf := by
    dsimp [sf]
    positivity
  have hsf' : sf ≤ (128 * (Nstar : ℝ))⁻¹ := by
    exact (inv_le_inv₀ (by positivity : 0 < 256 * (Nstar : ℝ))
      (by positivity : 0 < 128 * (Nstar : ℝ))).2 (by linarith only [hNsR])
  have hsf8 : sf ≤ 1 / 8 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity : 0 < 256 * (Nstar : ℝ))
      (by norm_num : (0 : ℝ) < 8)).2 (by linarith only [hNsR])
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hs₀' : s₀ < min (1 / 32) (sf / 8) := by
    dsimp [s₀]
    exact lt_min (by linarith only [hsf8]) (by linarith only [hsf])
  obtain ⟨cb, hcb, HD⟩ := weightedMomentsD d hd cstar κ hcstar hκ
  obtain ⟨ε₀, δcnt, CX, hε, hδcnt, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  obtain ⟨ED, HD⟩ := HD cb (by exact ⟨hcb.1, le_rfl⟩) ε₀ δcnt CX hε hδcnt hCX Nstar 32 s₀ hNs
    ⟨hs₀, (hs₀'.trans_le (min_le_left _ _)).le⟩
  obtain ⟨EC, HC⟩ := hTwo d hd cstar κ hcstar hκ 1 le_rfl cb hcb
    ε₀ δcnt CX hε hδcnt hCX hreg J₀ Nstar 32 sf s₀ le_rfl hsf hsf' hs₀ hs₀'
  let Estar := max ED EC
  have hden : 0 < s₀ * Real.log 3 := mul_pos hs₀ (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((Estar + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (4 * max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2)))
  have hN₁ : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 := by
    rw [mul_assoc]
    exact (div_lt_iff₀ hden).1 ((le_max_left _ _).trans_lt hN)
  have hN₂ : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact (le_max_right _ _).trans_lt hN
  let D := 2 ^ 12 * N
  obtain ⟨CtD, -, HD⟩ := HD Estar N D (le_max_left _ _) hN₁ hN₂ le_rfl
  obtain ⟨CtC, -, HC⟩ := HC Estar N D (le_max_right _ _) hN₁ hN₂ le_rfl
  let Ct := max CtC CtD
  obtain ⟨cD, hcD, HD⟩ := HD Ct (le_max_right _ _)
  obtain ⟨CC, cC, hCC, hcC, HC⟩ := HC Ct (le_max_left _ _)
  let c := min cD cC
  have hc : 0 < c := lt_min hcD.1 hcC.1
  obtain ⟨γD, hγD, HD⟩ := HD c ⟨hc, min_le_left _ _⟩
  obtain ⟨γC, hγC, HC⟩ := HC c ⟨hc, min_le_right _ _⟩
  obtain ⟨B, γG, hB, hγG, HG⟩ := exists_mean_remainder_entry_le d hcstar.1 hsf hsf8
  obtain ⟨δ, hδ, hδ256, Hδ⟩ := Range.exists_block_length_threshold hκ.1 0
    (a := 1) (by norm_num) 1 (show 0 < (c / 2) ^ 2 by positivity)
  let γ₀ := min (min γD γC) (min δ (min γG (sf / 64)))
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγD.1 hγC.1) (lt_min hδ (lt_min hγG.1 (by positivity)))
  refine ⟨B * (2 * CC), γ₀, by positivity, hγ₀, ?_⟩
  intro γ hγ hsmall M hM hR n r b hb m L L' hm hL hL' hs i hS a e
  have hγD' := (le_min_iff.1 (le_min_iff.1 hsmall).1).1
  have hγC' := (le_min_iff.1 (le_min_iff.1 hsmall).1).2
  have hδ' := (le_min_iff.1 (le_min_iff.1 hsmall).2).1
  have hγG' := (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hsmall).2).2).1
  have hsγ := (le_min_iff.1 (le_min_iff.1 (le_min_iff.1 hsmall).2).2).2
  let h := (blockLength κ M.gamma).toNat
  have hhM : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by unfold blockLength; exact Int.ceil_nonneg (by positivity))
  have hh : (h : ℤ) = blockLength κ γ := hhM.trans (congrArg (blockLength κ) hM.1)
  have h4 : 4 ≤ h := Range.four_le_block_length hγ (hδ'.trans hδ256) hκ.1 hh
  have hhpos : 0 < blockLength κ γ := hh ▸ (by omega : 0 < (h : ℤ))
  have hthreshold := (Hδ γ hγ hδ' h hh).2
  have hrange : γ * blockLength κ γ ≤ (c / 2) ^ 2 := by
    rw [← hh, Int.cast_natCast]
    simpa only [Real.rpow_one] using hthreshold
  have hrD := mean_two_mem_range hγ hγD' hc hhpos hrange
  have hrC := mean_two_mem_range hγ hγC' hc hhpos hrange
  have hmL : m - L = h := by
    calc
      _ = blockLength κ M.gamma := by rw [hm, hL]; unfold residueScale; ring
      _ = _ := hhM.symm
  have hLL : L - L' = (j : ℤ) * h := by
    calc
      _ = (j : ℤ) * blockLength κ M.gamma := by rw [hL, hL']; unfold residueScale; ring
      _ = _ := congrArg ((j : ℤ) * ·) hhM.symm
  have hmL' : m - L' = ((j : ℤ) + 1) * h := by
    calc
      _ = (m - L) + (L - L') := by ring
      _ = _ := by rw [hmL, hLL]; ring
  have hjz : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hconf : IsTwoScales n h J₀ Nstar 0 L' L m := by
    have hhj := mul_le_mul_of_nonneg_right hjz (show 0 ≤ (h : ℤ) by omega)
    have hJ' : (j : ℤ) + 1 ≤ J₀ := by exact_mod_cast (show j + 1 ≤ J₀ by omega)
    have hN' : (j : ℤ) + 1 ≤ Nstar := by dsimp [Nstar]; omega
    refine ⟨by omega, by omega, hmL.ge, ?_, by simpa only [one_mul, hLL] using hhj,
      ?_, Or.inl rfl, by simpa only [Nat.cast_zero, sub_zero] using hs.1, ?_⟩
    · rw [hmL]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ J₀ by omega)
        (show 0 ≤ (h : ℤ) by omega)
    · rw [hLL]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    · rw [Nat.cast_zero, sub_zero, hmL']
      exact mul_le_mul_of_nonneg_right hN' (by omega)
  obtain ⟨hweak, Y, hroot, hsize⟩ := HC γ 2 hrC M hM hR n 0 L' L m hconf i
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n ((L' - (0 : ℕ)) - 2) (L' - 2) := by
    simp only [Nat.cast_zero, sub_zero, sub_self]
    exact ⟨fun _ ↦ dvd_zero _, AnomalousScaling.Proof.recurrence_zero_mem_cellIndex _ _ _⟩
  let V := configWindow hconf i i.1.2 hv
  have hV : V.scale = L' := sub_zero _
  let b' := b - 1 - j
  have hb' : 1 ≤ b' := by dsimp [b']; omega
  have hbcast : (b' : ℤ) = (b : ℤ) - 1 - j := by dsimp [b']; omega
  have hVr : V.scale = residueScale n h r b' := by
    rw [hV, hL', hbcast]
    exact congrArg (fun H ↦ residueScale n H r ((b : ℤ) - 1 - j)) hhM.symm
  obtain ⟨T, hT, hVT, hmarked⟩ := mean_marked_residue n h r b' hb'
  have hIsRoot : IsRoot h Nstar V L T :=
    ⟨hV ▸ hs.2.1, by
      rw [hV]
      have hN' : (j : ℤ) ≤ Nstar := by dsimp [Nstar]; omega
      have hh' := mul_le_mul_of_nonneg_right hN' (show 0 ≤ (h : ℤ) by omega)
      omega, hVr ▸ hVT, hmarked⟩
  obtain ⟨b₁, b₂, hbsum, hY⟩ := (hroot V T rfl rfl hV hIsRoot).1
  let qs : ℝ := 16 * ((D : ℝ) + 3)
  have hq : (4 : ℝ≥0∞) ≤ ENNReal.ofReal (qs * 2) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by dsimp [qs]; linarith only [Nat.cast_nonneg (α := ℝ) D])
  have hY₂ := admissibleAtRoot_eLpNorm_two_le M hIsRoot.1 hY (q := ENNReal.ofReal (qs * 2)) hq (fun ι hι ↦ by
    have Hp := HD γ 2 hrD M hM hR n r b' hb' V (hVr.trans (congrArg (fun H ↦ residueScale n H r b') hhM))
      T L hT hIsRoot ι hι.1 hι.2.1
    exact (eLpNorm_le_eLpNorm_of_exponent_le (μ := completedLaw M)
      (show (4 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * 2) by norm_num)).trans Hp)
  have hYbound : eLpNorm Y 2 M.P.toMeasure ≤ ENNReal.ofReal (CC * 2 * γ) := by
    have H : eLpNorm Y 2 M.P.toMeasure ≤ b₁ := by simpa [qs] using hY₂
    exact H.trans (le_self_add.trans hbsum)
  refine (HG γ M hM hR hγG' (by linarith only [hsγ]) hs i 1 le_rfl
    Y hY.1 (CC * 2 * γ) (by positivity) hYbound hS ?_ a e).imp id ?_
  · filter_upwards [hweak, hsize] with ω hw hz
    exact fun ξ ↦ ⟨(hw ξ).2.2.2, hz ξ⟩
  · intro h
    convert h using 1
    ring

end AnomalousScaling.FirstOrder
