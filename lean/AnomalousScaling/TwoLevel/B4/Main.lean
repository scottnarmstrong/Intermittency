module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.Interfaces.TwoLevelChain
import AnomalousScaling.TwoLevel.WindowCD.Window
import AnomalousScaling.TwoLevel.Descent.Main
import AnomalousScaling.TwoLevel.A1.FreshMoments
import AnomalousScaling.TwoLevel.A1.FreshExpansion
import AnomalousScaling.TwoLevel.B12.Moments
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.B4.Linear
import AnomalousScaling.TwoLevel.B4.Psi
import AnomalousScaling.TwoLevel.B4.Geometry
import AnomalousScaling.TwoLevel.B4.ErrorExpansion
import AnomalousScaling.TwoLevel.B4.Parameters
import AnomalousScaling.TwoLevel.B4.OrderRoom
import AnomalousScaling.TwoLevel.B4.AssemblyExpansion
import AnomalousScaling.TwoLevel.B4.AssemblyConfig

/-!
# Theorem 9.2(b) from Theorem 9.2(a)

AZ `09-two-levels.tex:65-75,550-571`. The window and descent estimates and part (a) are used at
the smaller powers `N / 8`, `D / 8`, and part (a) at the moment parameter `1024 p`, so that all
factors of Step 4 are available up to the order `8 M_* p`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Admissibility at the root window is monotone in the norm bounds. -/
private theorem twoRem_admissibleAtV_mono {d : ℕ} [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ s₀ rs Ct p : ℝ} {D a h J0 Nstar h3 : ℕ} {n L' L m : ℤ}
    {hs : IsTwoScales n h J0 Nstar h3 L' L m} {i : pairIndex d n L' L m} {v : Fin d → ℤ}
    {hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞} (hB : ∀ q, B q ≤ B' q)
    (H : IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D a hs i v hv Y B) :
    IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D a hs i v hv Y B' := by
  intro cV T hroot hsp
  obtain ⟨hm, ι, hι, E, h₁, h₂, h₃⟩ := H cV T hroot hsp
  exact ⟨hm, ι, hι, E, h₁, h₂, fun q ↦ (h₃ q).trans (hB q)⟩

/-- The moments of `1 + |T^f|` and of `Ψ` as expansions at a root of scale at most `L`. -/
private theorem twoRem_has_outside_real {d : ℕ} [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ}
    {L m : ℤ} (hV : V.scale ≤ L) {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : Measurable[sigmaIoc M L m] Y) {R : ℝ≥0∞} {q b : ℝ} (hR : R ≤ ENNReal.ofReal q)
    (hn : eLpNorm Y (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal b) :
    TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 0 0 R Y b := by
  have hm := hY.mono (sigmaIoc_le_outsideSigma M V hV) le_rfl
  refine TwoRemHas.outside hm (le_trans ?_ hn)
  exact eLpNorm_le_eLpNorm_of_exponent_le hR

private theorem twoRem_aemeasurable_band {d : ℕ} [NeZero d] {M : ABKModel d} {V : Window d}
    {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    {L m : ℤ} (hV : V.scale ≤ L) {Y : (ℤ → ShellField d) → α}
    (hY : Measurable[sigmaIoc M L m] Y) : AEMeasurable Y M.P.toMeasure :=
  NullMeasurable.aemeasurable (hY.mono
    ((sigmaIoc_le_outsideSigma M V hV).trans (outsideSigma_le_completedSigma M V)) le_rfl)

private theorem twoRem_one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le three_pos]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- **Theorem 9.2(b)** (`t.two.level(b)`), from part (a). -/
theorem two_level_b_of_if (hA : AnomalousScaling.Interfaces.TwoLevelAStmt) :
    AnomalousScaling.Interfaces.TwoLevelBStmt := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Chom₀, hChom₀, HE⟩ := exists_twoRem_cubeError_admissible d hd hcstar hκ
  refine ⟨Chom₀, hChom₀, fun Chom hChom cT hcT ε₀ δcnt CX hε₀ hδcnt hCX hreg J0 Nstar aStar sf
    s₀ haStar hsf hsf' hs₀ hs₀' ↦ ?_⟩
  have hNstar : 1 ≤ Nstar := by
    rcases Nat.eq_zero_or_pos Nstar with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero, inv_zero] at hsf'
      exact absurd hsf (not_lt.2 hsf')
    · exact h0
  have hN1r : (1 : ℝ) ≤ Nstar := by exact_mod_cast hNstar
  have hsfN : sf * Nstar ≤ 1 / 128 := by
    have h := mul_le_mul_of_nonneg_right hsf' (Nat.cast_nonneg (α := ℝ) Nstar)
    have h0 : (Nstar : ℝ) ≠ 0 := (zero_lt_one.trans_le hN1r).ne'
    refine h.trans_eq ?_
    field_simp
  have hsf128 : sf ≤ 1 / 128 := (le_mul_of_one_le_right hsf.le hN1r).trans hsfN
  have hs32 : s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32) := ⟨hs₀, (hs₀'.trans_le (min_le_left _ _)).le⟩
  have hs8 : s₀ < sf / 8 := hs₀'.trans_le (min_le_right _ _)
  obtain ⟨EW, HW⟩ := two_window d hd hcstar hκ hε₀ hδcnt hCX Nstar hNstar hs32 hcT
  obtain ⟨ED, HD⟩ := two_descent d hd hcstar hκ hε₀ hδcnt hCX J0 Nstar hNstar hs32 hcT
  obtain ⟨EA, HA⟩ := hA d hd cstar κ hcstar hκ 1 le_rfl cT hcT ε₀ δcnt CX hε₀ hδcnt hCX hreg J0
    Nstar 32 sf s₀ le_rfl hsf hsf' hs₀ hs₀'
  set E := max EW (max ED EA) with hEdef
  obtain ⟨E₀, HB⟩ := exists_twoRem_reduced_parameters (κ := κ) hs₀ E
  refine ⟨E₀, fun Estar N D hE hN1 _ hD ↦ ?_⟩
  obtain ⟨hN16, h1, h2, h3⟩ := HB Estar N D hE hN1 hD
  obtain ⟨CfrW, hCfrW, HW⟩ := HW E (N / 8) (D / 8) (le_max_left _ _) h1 h2 h3
  obtain ⟨CfrD, -, HD⟩ := HD E (N / 8) (D / 8)
    ((le_max_left _ _).trans (le_max_right _ _)) h1 h2 h3
  obtain ⟨CtA, -, HA⟩ := HA E (N / 8) (D / 8)
    ((le_max_right _ _).trans (le_max_right _ _)) h1 h2 h3
  refine ⟨max (max CfrW CfrD) CtA,
    hCfrW.trans ((le_max_left _ _).trans (le_max_left _ _)), fun Ct hCt ↦ ?_⟩
  have hCtW : CfrW ≤ Ct := ((le_max_left _ _).trans (le_max_left _ _)).trans hCt
  have hCtD : CfrD ≤ Ct := ((le_max_right _ _).trans (le_max_left _ _)).trans hCt
  have hCt1 : 1 ≤ Ct := hCfrW.trans hCtW
  set Msr : ℝ := 2 ^ 14 * N * (16 * ((D : ℝ) + 3)) with hMsr
  have hMs1 : 1 ≤ Msr := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hDr : (1 : ℝ) ≤ 16 * ((D : ℝ) + 3) := by
      have := Nat.cast_nonneg (α := ℝ) D
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hNr) hDr
  have hMs0 : 0 ≤ Msr := zero_le_one.trans hMs1
  set Q : ℝ := 8 * Msr with hQ
  have hQ1 : 1 ≤ Q := by linarith only [hQ, hMs1]
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW hCtW hQ1
  obtain ⟨CD, cD, hCD, hcD, HD⟩ := HD hCtD hQ1
  obtain ⟨CA, cA, hCA, hcA, HA⟩ := HA Ct ((le_max_right _ _).trans hCt)
  obtain ⟨Ce, ce, hCe, hce, HE⟩ := HE Chom hChom Nstar s₀ cT Ct hs32 hcT hCt1
  have hcstar0 := hcstar.1
  obtain ⟨CT, γT, hCT, hγT, HT⟩ := exists_eLpNorm_one_add_blockFresh_le d (B := (J0 : ℝ)) hcstar0
  obtain ⟨CΨ, γΨ, hCΨ, hγΨ, HΨ⟩ := exists_twoRem_upperBandGradientSup_moment d hcstar0
  obtain ⟨CL, γL, hCL, hγL, HL⟩ := exists_eLpNorm'_twoLinearSlope_le d J0 Nstar hcstar0
  obtain ⟨γB, hγB, HBp⟩ := exists_twoRem_base_profile_le hκ.1 hcstar0
  have hlog := twoRem_one_le_log_three
  have hChom8 : 8 ≤ Chom := hChom₀.trans hChom
  have hden : 16 ≤ 2 * Chom * Real.log 3 := by
    have := mul_le_mul (show (16 : ℝ) ≤ 2 * Chom by linarith only [hChom8]) hlog zero_le_one
      (show (0 : ℝ) ≤ 2 * Chom by linarith only [hChom8])
    rwa [mul_one] at this
  have hcH : 0 < (2 * Chom * Real.log 3)⁻¹ := inv_pos.2 (lt_of_lt_of_le (by norm_num) hden)
  have hcH16 : (2 * Chom * Real.log 3)⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hden
  have hJ0 : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
  set AΨ := CΨ * Real.sqrt (2 * Msr) * J0 * Real.sqrt (1 + J0) with hAΨ
  obtain ⟨Cc, γC, hCc, hγC, HC⟩ := exists_twoRem_remainder_family d hd hcstar0 hκ Nstar
    (sf := sf) (cH := (2 * Chom * Real.log 3)⁻¹) ⟨hsf, hsf128⟩ hsfN hcH
    (An := CW) (A0 := CW) (Af := CD) (AA := 32 * CA) (Ae := Ce * Real.sqrt Q) (AT := CT)
    (AΨ := AΨ) (zero_le_one.trans hCW) (zero_le_one.trans hCW) (zero_le_one.trans hCD)
    (mul_nonneg (by norm_num) (zero_le_one.trans hCA))
    (mul_nonneg (zero_le_one.trans hCe) (Real.sqrt_nonneg _)) (zero_le_one.trans hCT)
    (mul_nonneg (mul_nonneg (mul_nonneg hCΨ.le (Real.sqrt_nonneg _)) hJ0) (Real.sqrt_nonneg _))
  set C := max Cc CL with hC
  set η := min (min 1 ce) (1 / (1 + (J0 : ℝ))) with hη
  have hη0 : 0 < η := lt_min (lt_min one_pos hce.1)
    (div_pos one_pos (by linarith only [hJ0]))
  obtain ⟨γR, hγR, HR⟩ := exists_twoRem_order_room hκ.1 (zero_lt_one.trans_le hQ1) hη0
  set c₀ := min (min cW cD) (min (cA / 1024) ce) with hc₀
  have hc₀0 : 0 < c₀ :=
    lt_min (lt_min hcW.1 hcD.1) (lt_min (div_pos hcA.1 (by norm_num)) hce.1)
  refine ⟨C, c₀, hCc.trans (le_max_left _ _),
    ⟨hc₀0, ((min_le_left _ _).trans (min_le_left _ _)).trans hcW.2⟩, fun c hc ↦ ?_⟩
  have hccW : c ≤ cW := hc.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hccD : c ≤ cD := hc.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hccA : 1024 * c ≤ cA := by
    have := hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hcce : c ≤ ce := hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨hc.1, hccW.trans hcW.2⟩
  obtain ⟨γW, hγW, HW⟩ := HW c ⟨hc.1, hccW⟩
  obtain ⟨γD, hγD, HD⟩ := HD c ⟨hc.1, hccD⟩
  obtain ⟨γA, hγA, HA⟩ := HA (1024 * c) ⟨mul_pos (by norm_num) hc.1, hccA⟩
  obtain ⟨γE, hγE, HE⟩ := HE c ⟨hc.1, hcce⟩
  set γ₀ := min (min (min γW γD) (min γA γE)) (min (min (min γT γΨ) (min γL γB)) (min γR γC))
    with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (lt_min hγW.1 hγD.1) (lt_min hγA.1 hγE.1))
    (lt_min (lt_min (lt_min hγT hγΨ) (lt_min hγL hγB)) (lt_min hγR.1 hγC.1))
  refine ⟨γ₀, ⟨hγ₀0, ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))).trans hγW.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs qs Ms inOrders B cH n h3 L' L m hs i v hv cr Slin
  have hMγ : M.gamma = γ := hM.1
  subst hMγ
  have hγle : M.gamma ≤ γ₀ := hr.2.1
  have hlW : M.gamma ≤ γW :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlD : M.gamma ≤ γD :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlA : M.gamma ≤ γA :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlE : M.gamma ≤ γE :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ' := hγle.trans (min_le_right _ _)
  have hlT : M.gamma ≤ γT := hγ'.trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlΨ : M.gamma ≤ γΨ := hγ'.trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlL : M.gamma ≤ γL := hγ'.trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlB : M.gamma ≤ γB := hγ'.trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlR : M.gamma ≤ γR := hγ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlC : M.gamma ≤ γC := hγ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ0 : 0 < M.gamma := hr.1
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hrange : ∀ γ' : ℝ, M.gamma ≤ γ' → (M.gamma, p) ∈ admissibleRange κ c γ' :=
    fun _ h' ↦ ⟨hr.1, h', hr.2.2⟩
  obtain ⟨hh6, hroom⟩ := HR hc1 (hrange γR hlR) h hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : (0 : ℝ) ≤ h := zero_le_one.trans hh1
  have hQp1 : 1 ≤ Q * p := one_le_mul_of_one_le_of_one_le hQ1 hp1
  have hroom1 : Q * p * M.gamma * (h : ℝ) ^ 4 ≤ 1 :=
    hroom.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγh4 : M.gamma * (h : ℝ) ^ 4 ≤ η := by
    refine le_trans ?_ hroom
    rw [mul_assoc (Q * p)]
    exact le_mul_of_one_le_left (mul_nonneg hγ0.le (pow_nonneg hh0 _)) hQp1
  have hγh : M.gamma * (h : ℝ) ≤ η :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hh1 (by norm_num)) hγ0.le).trans hγh4
  have hpγh4 : p * M.gamma * (h : ℝ) ^ 4 ≤ 1 := by
    refine le_trans ?_ hroom1
    rw [mul_assoc Q, mul_assoc Q]
    exact le_mul_of_one_le_left
      (mul_nonneg (mul_nonneg hp0 hγ0.le) (pow_nonneg hh0 _)) hQ1
  have hsc' := hs
  obtain ⟨hL'L, hLm, -, hmL, hLL, -, -, hnc, hmc⟩ := hsc'
  have hcr : cr ≤ L' := sub_le_self _ (Int.natCast_nonneg _)
  have hcL : cr ≤ L := hcr.trans hL'L.le
  have hcrL : cr < L := by omega
  have hcrm : cr < m := hcrL.trans hLm
  have hmc' : m - cr ≤ (Nstar : ℤ) * h := hmc
  have hLc : L - cr ≤ (Nstar : ℤ) * h := by omega
  have hmL0 : (0 : ℝ) ≤ ((m - L : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ m - L by omega)
  have hmLJ : ((m - L : ℤ) : ℝ) ≤ J0 * h := by exact_mod_cast hmL
  have hγmL : M.gamma * ((m - L : ℤ) : ℝ) * J0 ≤ J0 ∧
      M.gamma * ((m - L : ℤ) : ℝ) ≤ 1 := by
    have h1 : M.gamma * ((m - L : ℤ) : ℝ) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hmLJ hγ0.le).trans ?_
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (hγh.trans (min_le_right _ _)) hJ0).trans ?_
      rw [mul_one_div, div_le_one (by linarith only [hJ0])]
      linarith only
    exact ⟨mul_le_of_le_one_left hJ0 h1, h1⟩
  refine ⟨exists_twoLinearSlope_centered_shells M hM hs.order hcL i, ?_, ?_⟩
  · intro q' hq' hq'h
    obtain ⟨hmem, hle⟩ := HL M M.gamma hM hlL h h3 (by omega) hs i q' hq' hq'h
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq')).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
      ENNReal.toReal_ofReal (zero_le_one.trans hq')]
    exact hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  -- the window estimates, the descent and part (a)
  set b := latticePt n (0 : Fin d → ℤ) with hb
  set y := latticePt n i.1.1 with hy
  set x := latticePt n i.1.2 with hx
  obtain ⟨wy, wx, hwy, hwx⟩ := twoRem_pair_lattice_centres hs i
  have hwb : b = latticePt (cr - 2) (0 : Fin d → ℤ) :=
    (twoLevel_latticePt_zero n).trans (twoLevel_latticePt_zero (cr - 2)).symm
  have hW := HW (hrange γW hlW) M hM hrot h hh n cr cr
  obtain ⟨_χ₁, _N₁, _T₁, Yn₁, Y₁, -, -, hYn₁, hY₁, hle₁, hwin₁⟩ :=
    hW m b hnc le_rfl hcrm hmc' ⟨0, hwb⟩
  obtain ⟨_χ₂, _N₂, _T₂, Yn₂, Y₂, -, -, hYn₂, hY₂, hle₂, hwin₂⟩ :=
    hW L y hnc le_rfl hcrL hLc ⟨wy, hwy⟩
  obtain ⟨Yf, _Ysharp, hYf, -, hdesc⟩ :=
    HD (hrange γD hlD) M hM hrot h hh n L' L m h3 hs i.1 i.2
  obtain ⟨⟨Y, DD, _Y₀, _Yosc, hY, hDD, -, -, hae⟩, -⟩ :=
    HA M.gamma (1024 * p) (twoRem_scaled_range (hrange γA hlA)) M hM hrot n h3 L' L m hs i v hv
  have hΨm := measurable_upperBandGradientSup M b L m
  have hΨn : ∀ q : ℝ, 1 ≤ q →
      eLpNorm (upperBandGradientSup M b L m) (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal (CΨ * Real.sqrt (q * M.gamma) *
          ((m - L : ℤ) : ℝ) * Real.sqrt (1 + ((m - L : ℤ) : ℝ))) :=
    HΨ M hM hlΨ b L m hLm.le hγmL.2
  have hΨfin : ∀ᵐ ω ∂M.P.toMeasure, upperBandGradientSup M b L m ω ≠ ⊤ := by
    have hm := twoRem_aemeasurable_band (V := configWindow hs i v hv) hcL hΨm
    have h1 := (hΨn 1 le_rfl).trans_lt ENNReal.ofReal_lt_top
    rw [eLpNorm_completedLaw M hm, ENNReal.ofReal_one,
      eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable] at h1
    simp only [enorm_eq_self] at h1
    exact (ae_lt_top' hm h1.ne).mono fun _ h ↦ h.ne
  have hHC := HC M hM hlC h hh hh6 p hp hpγh4 CX δcnt ε₀ s₀ rs Ct D (D / 8 / 16) aStar
    (by omega) (by omega) qs Ms
    (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hMs1 hp1))
    n J0 h3 L' L m hs i v hv Yn₁ Y₁ Yn₂ Y₂ Yf Y DD hle₁ hle₂
    (fun ω zΞ mΞ Yn Y0 hcase e he u hu hbc ↦ by
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact (hwin₁ ω e he u hu hbc).2.2
      · exact (hwin₂ ω e he u hu hbc).2.2)
    (fun ω f g₀ 𝔡 h₁ h₂ h₃ ↦ (hdesc ω f g₀ 𝔡 h₁ h₂ h₃).1)
    (hae.mono fun ω h ξ ↦ ⟨(h ξ).1, (h ξ).2.1⟩) hΨfin
    (fun cV T hroot hspec R hR1 hR8 ↦ by
      set V := configWindow hs i v hv with hV
      have hVc : V.scale = cr := rfl
      have hVr : (V.rot : Mat d) = 1 := rfl
      have hVL : V.scale ≤ L := hcL
      set q := Real.sqrt (p * M.gamma) with hq
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hMsr' : Ms = Msr := rfl
      have h8r : 8 * ENNReal.ofReal (Ms * p) = ENNReal.ofReal (Q * p) := by
        rw [hMsr', hQ, mul_assoc 8, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num),
          ENNReal.ofReal_ofNat]
      rw [h8r] at hR8
      have horder : ∀ bd : ℝ, orderBound Q p bd R ≤ ENNReal.ofReal bd := fun bd ↦ by
        rw [orderBound, ite_eq_left (show R ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)) from
          ⟨hR1, hR8⟩)]
      -- the window and descent variables
      have hwvar : ∀ (Z : (ℤ → ShellField d) → ℝ≥0∞) (bd : ℝ),
          IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p (D / 8) cr Z
            (orderBound Q p bd) →
          TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (D / 8 / 16) 0 R Z bd :=
        fun Z bd H ↦ TwoRemHas.of_admissible (H V hVc hVr cV T hroot) (horder bd)
      have hYnb : CW * h * Real.sqrt (M.gamma * (p + h)) ≤ CW * (h : ℝ) ^ 2 * q := by
        have hph : p + h ≤ p * h := by
          have h6 : (6 : ℝ) ≤ h := by exact_mod_cast hh6
          have := mul_le_mul (show (1 : ℝ) ≤ p - 1 by linarith only [hp])
            (show (2 : ℝ) ≤ h - 1 by linarith only [h6]) zero_le_two
            (show (0 : ℝ) ≤ p - 1 by linarith only [hp])
          linarith only [this]
        have hsq : Real.sqrt (M.gamma * (p + h)) ≤ q * h := by
          refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hph hγ0.le)).trans ?_
          rw [← mul_assoc, mul_comm M.gamma p, Real.sqrt_mul (mul_nonneg hp0 hγ0.le)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
            ⟨hh0, le_self_pow₀ hh1 two_ne_zero⟩) hq0
        refine (mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (zero_le_one.trans hCW) hh0)).trans_eq ?_
        ring
      -- the variables of part (a)
      have hprof := HBp hγ0 hlB hh (cT := cT) (Ct := Ct) (p := p) hcT
        (zero_le_one.trans hCt1) hp
      have hsqrt : CA * Real.sqrt (1024 * p * M.gamma) = 32 * CA * q := by
        rw [mul_assoc (1024 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1024), ← hq,
          show Real.sqrt 1024 = 32 by
            rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      have hred := twoRem_reduced_orders (N := N) (D := D) hN16 hp0
      have haA : ∀ Z : (ℤ → ShellField d) → ℝ≥0∞,
          IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct (1024 * p) (D / 8) 16 hs i v hv Z
            (fun o ↦ if ENNReal.ofReal (16 * (((D / 8 : ℕ) : ℝ) + 3) * (1024 * p)) ≤ o ∧
                o ≤ ENNReal.ofReal (2 ^ 14 * ((N / 8 : ℕ) : ℝ) *
                  (16 * (((D / 8 : ℕ) : ℝ) + 3)) * (1024 * p))
              then ENNReal.ofReal (CA * Real.sqrt (1024 * p * M.gamma)) else ⊤) →
          TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p (D / 8 / 16) 1 R Z (32 * CA * q) := by
        intro Z hZ
        have H := hZ.1 cV T hroot (Or.inl hspec)
        have H' := twoRem_admissible_at_scaled_order (p := p)
          (B' := fun o ↦ if o ≤ ENNReal.ofReal (Q * p)
            then ENNReal.ofReal (CA * Real.sqrt (1024 * p * M.gamma)) else ⊤)
          (r := ENNReal.ofReal (Q * p)) hprof H (fun o ↦ by
            by_cases ho : o ≤ ENNReal.ofReal (Q * p)
            · refine Or.inr ⟨ho, ?_⟩
              rw [ite_eq_left ho, ite_eq_left]
              rw [hQ, hMsr]
              exact ⟨ENNReal.ofReal_le_ofReal hred.1, ENNReal.ofReal_le_ofReal hred.2⟩
            · exact Or.inl (ite_eq_right ho))
        exact (TwoRemHas.of_admissible H' (R := R) (b := 32 * CA * q)
          (by rw [ite_eq_left hR8, hsqrt]))
      -- the cube errors
      have herr : ∀ (z : Vec d) (j : ℤ), z = b ∨ z = y ∨ z = x → cr < j → j ≤ m →
          ∀ s : ℝ, s ∈ Set.Icc s₀ (1 / 4) →
          TwoRemHas M CX δcnt ε₀ h T V cV s₀ rs Ct p 3 0 R
            (fun ω ↦ ENNReal.ofReal (cubeError M s z j cr ω))
            (Ce * Real.sqrt Q * q * twoRemProfile (min s cH) M.gamma cr j) := by
        intro z j hz hcj hjm s hs'
        have hlat : ∃ w : Fin d → ℤ, z = (3 : ℝ) ^ (cr - 2) • fun a ↦ (w a : ℝ) := by
          rcases hz with rfl | rfl | rfl
          exacts [⟨0, hwb⟩, ⟨wy, hwy⟩, ⟨wx, hwx⟩]
        have hQc : Q * p ≤ ce / (M.gamma * (h : ℝ) ^ 2) := by
          rw [le_div_iff₀ (mul_pos hγ0 (pow_pos (zero_lt_one.trans_le hh1) _)), ← mul_assoc]
          refine le_trans ?_ (hroom.trans ((min_le_left _ _).trans (min_le_right _ _)))
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by norm_num))
            (mul_nonneg (mul_nonneg hQ0 hp0) hγ0.le)
        have H := HE M.gamma p (hrange γE hlE) M hM hrot Q hQ1 hQc cr j z hcj
          (by linarith only [hjm, hmc']) hlat s
          hs' CX δcnt ε₀ 48 le_rfl V hVc hVr cV T hroot
        refine TwoRemHas.of_admissible H ((horder _).trans (le_of_eq ?_))
        congr 1
        rw [mul_assoc Q, Real.sqrt_mul hQ0, ← hq, twoRemProfile]
        rw [← mul_assoc Ce]
      refine ⟨(hwvar _ _ hYn₁).mono le_rfl le_rfl le_rfl hYnb,
        (hwvar _ _ hYn₂).mono le_rfl le_rfl le_rfl hYnb, hwvar _ _ hY₁, hwvar _ _ hY₂,
        hwvar _ _ hYf.1, haA Y hY, haA DD hDD, fun z j hz hcj hjm ↦ ⟨?_, ?_⟩, fun hR2 ↦ ?_⟩
      · have H := herr z j hz hcj hjm (1 / 16)
          ⟨hs32.2.trans (by norm_num), by norm_num⟩
        rwa [min_eq_right hcH16] at H
      · exact herr z j hz hcj hjm (sf / 8) ⟨hs8.le, by linarith only [hsf128]⟩
      -- `1 + |T^f|` and `Ψ`, at the order `2 M_* p`
      set q2 : ℝ := 2 * Msr * p with hq2
      have hq21 : 1 ≤ q2 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hMs1]) hp1
      have hR2' : R ≤ ENNReal.ofReal q2 := by
        refine hR2.trans_eq ?_
        rw [hMsr', hq2, mul_assoc 2, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ENNReal.ofReal_ofNat]
      have hq2h : q2 * M.gamma * h ≤ 1 := by
        refine le_trans ?_ hroom1
        have h2Q : q2 ≤ Q * p := mul_le_mul_of_nonneg_right
          (by linarith only [hQ, hMs0]) hp0
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2Q hγ0.le)
          (le_self_pow₀ hh1 (by norm_num)) hh0
          (mul_nonneg (mul_nonneg hQ0 hp0) hγ0.le)
      constructor
      · have hTm : Measurable[sigmaIoc M L m] (fun ω ↦ ENNReal.ofReal
            (1 + matrixOperatorNorm (blockFresh M hs.order i ω))) :=
          ((ShellField.continuous_matrixOperatorNorm.measurable.comp
            (measurable_blockFresh M hs.order i)).const_add 1).ennreal_ofReal
        refine twoRem_has_outside_real hVL hTm hR2' ?_
        rw [eLpNorm_completedLaw M (twoRem_aemeasurable_band hVL hTm)]
        have hfm : AEStronglyMeasurable
            (fun ω ↦ 1 + matrixOperatorNorm (blockFresh M hs.order i ω)) M.P.toMeasure :=
          (twoRem_aemeasurable_band (V := V) hVL
            ((ShellField.continuous_matrixOperatorNorm.measurable.comp
              (measurable_blockFresh M hs.order i)).const_add 1)).aestronglyMeasurable
        refine le_of_eq_of_le (eLpNorm_congr_enorm_ae
          (twoRem_aemeasurable_band (V := V) hVL hTm).aestronglyMeasurable hfm
          (Filter.Eventually.of_forall fun ω ↦ ?_)) (HT hγ0 hlT M hM hs.order i q2 hq21 ?_)
        · rw [enorm_eq_self, Real.enorm_of_nonneg
            (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _))]
        · refine (mul_le_mul_of_nonneg_left hmLJ
            (mul_nonneg (zero_le_one.trans hq21) hγ0.le)).trans ?_
          rw [mul_left_comm]
          exact mul_le_of_le_one_right hJ0 hq2h
      · refine twoRem_has_outside_real hVL hΨm hR2' ((hΨn q2 hq21).trans
          (ENNReal.ofReal_le_ofReal ?_))
        have hsq : Real.sqrt (q2 * M.gamma) = Real.sqrt (2 * Msr) * q := by
          rw [hq2, mul_assoc (2 * Msr), Real.sqrt_mul (mul_nonneg zero_le_two hMs0)]
        have hsq2 : Real.sqrt (1 + ((m - L : ℤ) : ℝ)) ≤ Real.sqrt (1 + J0) * h := by
          have h1 : 1 + ((m - L : ℤ) : ℝ) ≤ (1 + J0) * (h : ℝ) ^ 2 := by
            have h2 : (h : ℝ) ≤ (h : ℝ) ^ 2 := le_self_pow₀ hh1 two_ne_zero
            rw [add_mul, one_mul]
            exact add_le_add (one_le_pow₀ hh1) (hmLJ.trans (mul_le_mul_of_nonneg_left h2 hJ0))
          refine (Real.sqrt_le_sqrt h1).trans_eq ?_
          rw [Real.sqrt_mul (by linarith only [hJ0]), Real.sqrt_sq hh0]
        have h1 : CΨ * (Real.sqrt (2 * Msr) * q) * ((m - L : ℤ) : ℝ) *
              Real.sqrt (1 + ((m - L : ℤ) : ℝ)) ≤
            CΨ * (Real.sqrt (2 * Msr) * q) * (J0 * h) * (Real.sqrt (1 + J0) * h) := by
          have h0 : 0 ≤ CΨ * (Real.sqrt (2 * Msr) * q) :=
            mul_nonneg hCΨ.le (mul_nonneg (Real.sqrt_nonneg _) hq0)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmLJ h0) hsq2 (Real.sqrt_nonneg _)
            (mul_nonneg h0 (mul_nonneg hJ0 hh0))
        rw [hsq]
        refine h1.trans_eq ?_
        rw [hAΨ]
        ring)
  obtain ⟨K, G, W, bnd, W₂, hK, hG, hWa, hsum, hW₂, hbound⟩ := hHC
  have hCcC : Cc ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans (hCc.trans hCcC)
  refine ⟨K, G, W, bnd, W₂, ?_, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_, hbound⟩
  · exact hK.trans (mul_le_mul_of_nonneg_right hCcC (sq_nonneg _))
  · exact ⟨(hG a).1, fun q' hq' ↦ ((hG a).2 q' hq').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCcC (Real.sqrt_nonneg _)))⟩
  · refine twoRem_admissibleAtV_mono (fun o ↦ le_of_eq ?_) (hWa a)
    congr
  · refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (h : ℝ) ^ Cc ≤ (h : ℝ) ^ C := Real.rpow_le_rpow_of_exponent_le hh1 hCcC
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hCcC
      (Real.sqrt_nonneg _)) h1 (Real.rpow_nonneg hh0 _)
      (mul_nonneg hC0 (Real.sqrt_nonneg _))) (Real.rpow_nonneg hγ0.le _)
  · have hLc0 : (0 : ℝ) ≤ ((L - cr : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ L - cr by omega)
    have h1 : 0 ≤ Real.sqrt (p * M.gamma) *
        ((1 + ((L - cr : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - cr : ℤ) : ℝ))) +
          h * Real.sqrt M.gamma) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (by linarith only [hLc0])
        (Real.rpow_nonneg zero_le_three _)) (mul_nonneg hh0 (Real.sqrt_nonneg _)))
    have h2 := add_le_add (mul_le_mul_of_nonneg_right hCcC h1)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCcC hp0) hγ0.le)
    rw [← mul_assoc, ← mul_assoc] at h2
    refine twoRem_admissibleAtV_mono (fun o ↦ ?_) hW₂
    change (if inOrders o then _ else ⊤) ≤ if inOrders o then _ else ⊤
    split_ifs
    exacts [ENNReal.ofReal_le_ofReal h2, le_rfl]

end AnomalousScaling.TwoLevel
