module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.TwoLevel.A2.ChildDefect
import AnomalousScaling.TwoLevel.A2.GrandchildDrift
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.A2.ReadoutScaling
import AnomalousScaling.TwoLevel.A2.RootMoments
import AnomalousScaling.TwoLevel.A2.FreshFactors
import AnomalousScaling.TwoLevel.A2.Size
import AnomalousScaling.TwoLevel.A2.Scaling
import AnomalousScaling.TwoLevel.A1.Slope
import AnomalousScaling.TwoLevel.A1.FreshExpansion
import AnomalousScaling.TwoLevel.A1.FreshMoments
import AnomalousScaling.TwoLevel.A1.ChainRange
import AnomalousScaling.TwoLevel.B4.Parameters
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.Faces
import AnomalousScaling.TwoLevel.WindowCD.Window
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.RegAB.Size
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddCompose
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Comparison on two levels, part (a)

The bounds on the normalized size, the drift, and the oscillation and
gradient of the parent are those of AZ 09:59–67 and 09:436–480.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

private theorem twoLevel_single_moment_bound {Q p b : ℝ} {q : ℝ≥0∞}
    (hq : q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))) :
    orderBound Q p b q = ENNReal.ofReal b := ite_eq_left hq

private theorem twoLevel_rescale_order {Q p : ℝ} (hQp : 0 ≤ Q * p) :
    2 * ENNReal.ofReal (Q * p) = ENNReal.ofReal (2 * Q * p) ∧
    2 * (2 * ENNReal.ofReal (Q * p)) = ENNReal.ofReal (4 * Q * p) := by
  have h (r : ℝ) (hr : 0 ≤ r) : 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine ⟨(h _ hQp).trans (congrArg ENNReal.ofReal (by ring)), ?_⟩
  rw [h _ hQp, h _ (mul_nonneg zero_le_two hQp)]
  congr 1
  ring

private theorem twoLevel_widen_bound {d : ℕ} [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p : ℝ} {D D' a a' : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    (hD : D ≤ D') (ha : a ≤ a') (hB : ∀ q, B q ≤ B' q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D' a' Y B' := by
  obtain ⟨hm, ι, hι, E, hE, hP, hn⟩ := H
  exact ⟨hm, ι, hι, E, fun j ↦ ⟨(hE j).1.trans hD, (hE j).2.1.trans ha, (hE j).2.2⟩,
    fun j ↦ ⟨(hP j).1.trans hD, (hP j).2.1.trans ha, (hP j).2.2⟩, fun q ↦ (hn q).trans (hB q)⟩

/-- Theorem 9.2(a), with the rate-one count bounds supplied by its construction. -/
theorem two_level_a : TwoLevelAStmt := by
  intro d _ hd cstar κ hcstar hκ Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX htriple
    J0 Nstar aStar sf s₀ haStar hsf hsfN hs₀ hs₀f
  classical
  by_cases hNstar : 1 ≤ Nstar
  swap
  · have hN0 : Nstar = 0 := by omega
    refine ⟨0, fun _ _ _ _ _ _ _ ↦ ⟨1, le_rfl, fun _ _ ↦ ⟨1, 1, le_rfl, ⟨zero_lt_one, le_rfl⟩, ?_⟩⟩⟩
    intro c hc
    refine ⟨1 / 256, by norm_num, ?_⟩
    intro γ p hr M hM hrot h rs qs Ms inOrders B n h3 L' L m hs
    have hspan := hs.2.2.2.2.2.2.2.2
    rw [hN0] at hspan
    have := hs.1
    have := hs.2.1
    omega
  have hs₀' : s₀ ∈ Set.Ioc 0 (1 / 32) := ⟨hs₀, (hs₀f.trans_le (min_le_left _ _)).le⟩
  obtain ⟨EW, HW⟩ := two_window d hd hcstar hκ hε hδ hCX Nstar hNstar hs₀' hcT
  obtain ⟨ES, HS⟩ := exists_twoLevel_slope d hd hcstar hκ hcT hε hδ hCX J0 Nstar 0 hNstar
    hsf hsfN hs₀ hs₀f
  let E := max EW ES
  obtain ⟨ER, HR⟩ := exists_twoRem_reduced_parameters (κ := κ) hs₀ E
  obtain ⟨γD, hγD, HD, Cdr, hHD, hCdr, Hdr⟩ := exists_twoLevel_child_drift_pointwise d hcstar hCX htriple
  obtain ⟨γD', hγD', HD', CD', _, hCD', HD'point⟩ := exists_twoLevel_grandchild_drift d hcstar hCX htriple
  obtain ⟨Cmom, hCmom, Hmom⟩ := exists_eLpNorm_leafDriftCoeff_le d
  obtain ⟨CT, γT, hCT, hγT, HT⟩ :=
    exists_eLpNorm_one_add_blockFresh_le d (B := J0) hcstar.1
  obtain ⟨γh, hγh, _, Hh⟩ := Range.exists_block_length_threshold hκ.1 (max HD HD')
    (a := 1) zero_lt_one 0 zero_lt_one
  refine ⟨max ER ((Nstar : ℝ) * CX), ?_⟩
  intro Estar N D hE hNs hN4 hD
  obtain ⟨hN16, hfs, hf4, hfD⟩ := HR Estar N D ((le_max_left _ _).trans hE) hNs hD
  let Dw := D / 8
  let Q : ℝ := 2 ^ 14 * N * (16 * ((D : ℝ) + 3))
  have hQ : 1 ≤ Q := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    dsimp only [Q]
    exact (by norm_num : (1 : ℝ) ≤ 2 ^ 14 * 1 * (16 * (0 + 3))).trans (by gcongr; positivity)
  have hQ4 : 1 ≤ 4 * Q := by linarith only [hQ]
  have hDw : 96 ≤ Dw := by dsimp only [Dw]; omega
  have hDroom : 16 * (3 * N + Dw / 16) ≤ D := by dsimp only [Dw]; omega
  obtain ⟨CtW, hCtW, HW⟩ := HW E (N / 8) Dw (le_max_left _ _) hfs hf4 hfD
  obtain ⟨CtS, hCtS, HS⟩ := HS E (N / 8) Dw (le_max_right _ _) hfs hf4 hfD
  refine ⟨max CtW CtS, hCtW.trans (le_max_left _ _), ?_⟩
  intro Ct hCt
  have hCt1 := hCtW.trans ((le_max_left _ _).trans hCt)
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW ((le_max_left _ _).trans hCt) hQ4
  obtain ⟨CS, cS, hCS, hcS, HS⟩ := HS ((le_max_right _ _).trans hCt) hQ4
  obtain ⟨Cχ, cχ, hCχ, hcχ, Hχ⟩ := exists_twoLevel_child_defect d hd hcstar hκ Nstar hs₀'
    hcT hCt1 (Q := 4 * Q) hQ4
  obtain ⟨CC, hCC, cC, hcC, HC⟩ := exists_twoLevel_count_transfer d hd hcstar hκ hε hδ hCX Nstar
    hs₀' ((le_max_right _ _).trans hE) hNs hN4 (by omega : 3 * N ≤ D) (Q := 4 * Q) hQ4 hcT hCt1
  obtain ⟨γR, hγR, HR⟩ := exists_parentChain_smallness hκ.1
    (Q := 4 * Q) (A := 1) (zero_lt_one.trans_le hQ4) zero_lt_one
  let CF := Cmom * Cdr * Real.sqrt (2 * Q)
  let CG := 2 * CS * Real.sqrt Q
  let CK := max CC (4 * Real.exp CX)
  let CD := CF * (CK * (1 + 2 * CW))
  let C₁ := CW + CG + CS + CT * Cχ + Cδ * CD
  let Co := CW * (1 + Nstar)
  let C := max CD' (max CW (max Co (max CD C₁)))
  have hC : 1 ≤ C := hCD'.trans (le_max_left _ _)
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  have hCK : 0 ≤ CK := (zero_le_one.trans hCC).trans (le_max_left _ _)
  have hCD : 0 ≤ CD := by dsimp [CD]; positivity
  let c₀ := min cW (min cS (min cχ cC))
  refine ⟨C, c₀, hC, ⟨lt_min hcW.1 (lt_min hcS.1 (lt_min hcχ.1 hcC.1)),
    (min_le_left _ _).trans hcW.2⟩, ?_⟩
  intro c hc
  obtain ⟨hcw, hcs, hcχ', hcc⟩ : c ≤ cW ∧ c ≤ cS ∧ c ≤ cχ ∧ c ≤ cC := by
    simpa only [c₀, le_min_iff] using hc.2
  obtain ⟨γW, hγW, HW⟩ := HW c ⟨hc.1, hcw⟩
  obtain ⟨γS, hγS, HS⟩ := HS c ⟨hc.1, hcs⟩
  obtain ⟨γχ, hγχ, Hχ⟩ := Hχ c ⟨hc.1, hcχ'⟩
  obtain ⟨γC, hγC, HC⟩ := HC c ⟨hc.1, hcc⟩
  let γ₀ := min γW (min γS (min γχ (min γC (min γD (min γD' (min γh (min γR γT)))))))
  refine ⟨γ₀, ⟨lt_min hγW.1 (lt_min hγS.1 (lt_min hγχ.1 (lt_min hγC.1 (lt_min hγD.1
    (lt_min hγD'.1 (lt_min hγh (lt_min hγR.1 hγT))))))), (min_le_left _ _).trans hγW.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs qs Ms inOrders B n h3 L' L m hs i v hv cr Wz W' Um avgL2 decay
  have hγeq := hM.1
  subst γ
  let γ := M.gamma
  have hγ : 0 < γ := hr.1
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have ⟨hgw, hgs, hgχ, hgc, hgd, hgd', hgh, hgr, hgt⟩ :
      γ ≤ γW ∧ γ ≤ γS ∧ γ ≤ γχ ∧ γ ≤ γC ∧ γ ≤ γD ∧ γ ≤ γD' ∧ γ ≤ γh ∧ γ ≤ γR ∧ γ ≤ γT := by
    simpa only [γ₀, le_min_iff] using hr.2.1
  have hrw : (γ, p) ∈ admissibleRange κ c γW := ⟨hγ, hgw, hr.2.2⟩
  have hrs : (γ, p) ∈ admissibleRange κ c γS := ⟨hγ, hgs, hr.2.2⟩
  have hg256 := hgw.trans hγW.2
  have hκ0 : 0 < κ := (by norm_num : (0 : ℝ) < 2 / 3).trans hκ.1
  have hh : (h : ℤ) = blockLength κ γ := by
    apply Int.toNat_of_nonneg
    unfold blockLength
    exact Int.ceil_nonneg (mul_nonneg hκ0.le (abs_nonneg _))
  have hlen := (Hh γ hγ hgh h hh).1
  have hh8 : (8 : ℝ) ≤ h := (hHD.trans (le_max_left _ _)).trans hlen
  have hhn : 0 < h := by exact_mod_cast ((by norm_num : (0 : ℝ) < 8).trans_le hh8)
  have hh1 : (1 : ℝ) ≤ h := (by norm_num : (1 : ℝ) ≤ 8).trans hh8
  have ⟨_, hsm, horder, _⟩ := HR ⟨hγ, hgr, hr.2.2⟩ ⟨hc.1, hcw.trans hcW.2⟩ h hh
  have hsm' : (h : ℝ) * Real.sqrt (γ * (p + h)) ≤ 2 := by
    have hpow : (h : ℝ) ≤ (h : ℝ) ^ 4 := by
      exact (le_mul_of_one_le_right (show (0 : ℝ) ≤ h by positivity)
        (one_le_pow₀ hh1 (n := 3))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans
      (hsm.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hγ.le (hg256.trans (by norm_num))
        (by norm_num)) two_pos.le).trans_eq (mul_one _)))
  let q := ENNReal.ofReal (Q * p)
  let s := Real.sqrt (p * γ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hQp : 1 ≤ Q * p := one_le_mul_of_one_le_of_one_le hQ (by linarith only [hp])
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hQp
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨q₂, q₄⟩ := twoLevel_rescale_order (Q := Q) (p := p) (zero_le_one.trans hQp)
  have hqo (r : ℝ≥0∞) (hr1 : 1 ≤ r) (hr4 : r ≤ 2 * (2 * q)) :
      r ∈ Set.Icc 1 (ENNReal.ofReal (4 * Q * p)) := ⟨hr1, hr4.trans_eq q₄⟩
  have hq2 : q ≤ 2 * q := le_mul_of_one_le_left' one_le_two
  have hq4 : 2 * q ≤ 2 * (2 * q) := le_mul_of_one_le_left' one_le_two
  have hqOrd := hqo q hq (hq2.trans hq4)
  have h2Ord := hqo (2 * q) (hq.trans hq2) hq4
  have h4Ord := hqo (2 * (2 * q)) (hq.trans (hq2.trans hq4)) le_rfl
  have hqin (r : ℝ≥0∞) (hr : inOrders r) : 1 ≤ r ∧ r ≤ q := by
    refine ⟨(ENNReal.one_le_ofReal.2 ?_).trans hr.1, hr.2⟩
    have hqs : (1 : ℝ) ≤ qs := by dsimp [qs]; linarith only [Nat.cast_nonneg (α := ℝ) D]
    exact one_le_mul_of_one_le_of_one_le hqs (by linarith only [hp])
  let W := childWindow hs.order i
  let V := configWindow hs i v hv
  let y := latticePt n i.1.1
  let z := latticePt n i.1.2
  have hcr : n + 2 ≤ cr := hs.2.2.2.2.2.2.2.1
  have hcr' : cr ≤ L' := sub_le_self _ (Int.natCast_nonneg _)
  have hcrL := hcr'.trans hs.order.2.1
  have hspan := hs.2.2.2.2.2.2.2.2
  have hgeomc := parentChain_config_geometry hs.order i hcrL
  have hgeomL := parentChain_config_geometry hs.order i (c' := L) le_rfl
  have hgeom' := twoLevel_grandchild_geometry hcr hcr' hs.order.2.1 hs.2.1 i
  obtain ⟨jc, hjc⟩ := hgeomc.1
  obtain ⟨jL, hjL⟩ := hgeomL.1
  obtain ⟨j', hj'⟩ := hgeom'.1
  have hg0 (a : ℤ) : ∃ j : Fin d → ℤ, latticePt n (0 : Fin d → ℤ) = latticePt (a - 2) j :=
    ⟨0, (twoLevel_latticePt_zero n).trans (twoLevel_latticePt_zero _).symm⟩
  obtain ⟨_, Ynatc, Yθc, Ync, Y0, _, hnatc, hnc, hY0, _, hpointc⟩ :=
    HW hrw M hM hrot h hh n cr cr m _ hcr le_rfl (hcrL.trans_lt hs.2.1) hspan (hg0 cr)
  obtain ⟨_, _, YθL, YnL, _, _, hnatL, hnL, _, _, hpointL⟩ :=
    HW hrw M hM hrot h hh n cr L m _ hcr hcrL hs.2.1 hspan (hg0 L)
  obtain ⟨G, Ych, hG, hG₀, hψ, hYch, hfit⟩ := HS hrs M hM hrot n h3 L' L m hs i v hv
  obtain ⟨χ, hχm, hχpoint, hχ⟩ :=
    Hχ ⟨hγ, hgχ, hr.2.2⟩ M hM hrot y L
  let F := leafDriftCoeff Cdr 1 γ cT cstar h W m
  let X := twoLevel_countInf M CX δcnt ε₀ h W m
  let Ffit := fun ω ↦ ENNReal.ofReal (G ω)
  let Tf := fun ω ↦ 1 + matrixOperatorNorm (blockFresh M hs.order i ω)
  let P := fun ω ↦ ENNReal.ofReal (Tf ω)
  let DD := fun ω ↦ F ω * (X ω * (1 + min (Ync ω) (YnL ω)))
  let Y₁ := fun ω ↦ min (Yθc L jc ω) (YθL L jL ω) + Ffit ω + Ych ω + P ω * χ ω +
    ENNReal.ofReal Cδ * DD ω
  let Yosc := fun ω ↦ (h : ℝ≥0∞)⁻¹ * Ynatc j' ω
  have hσF : Measurable[sigmaIoc M L m] F :=
    twoLevel_measurable_leafDriftCoeff_band M Cdr 1 γ cT cstar h W m
  have hσG : Measurable[sigmaIoc M L m] Ffit := ENNReal.measurable_ofReal.comp hG
  have hσTf : Measurable[sigmaIoc M L m] Tf := Measurable.const_add
    (ShellField.continuous_matrixOperatorNorm.measurable.comp (measurable_blockFresh M hs.order i)) 1
  have hσP : Measurable[sigmaIoc M L m] P := ENNReal.measurable_ofReal.comp hσTf
  have haemeas {f : (ℤ → ShellField d) → ℝ≥0∞}
      (hf : Measurable[sigmaIoc M L m] f) : AEMeasurable f M.P.toMeasure :=
    NullMeasurable.aemeasurable (hf.mono
      ((sigmaIoc_le_outsideSigma M W (le_rfl : W.scale ≤ L)).trans
        (outsideSigma_le_completedSigma M W)) le_rfl)
  have hFm := haemeas hσF
  have hGm := haemeas hσG
  have hPm := haemeas hσP
  have hXm : AEMeasurable X M.P.toMeasure :=
    NullMeasurable.aemeasurable (measurable_twoLevel_countInf M CX δcnt ε₀ h W hs.order.2.2)
  have hFn : eLpNorm F (2 * q) (completedLaw M) ≤ ENNReal.ofReal (CF * s) := by
    have H := Hmom hκ ⟨hγ, hg256⟩ hcstar hcT M hM hh (zero_le_one.trans hCdr) zero_le_one
      (show 1 ≤ 2 * Q * p by linarith only [hQp]) W m
    rw [← q₂] at H
    refine H.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [CF, s]
    rw [mul_one, mul_assoc (2 * Q), Real.sqrt_mul (by positivity)]
    ring
  have hGn : eLpNorm Ffit q (completedLaw M) ≤ ENNReal.ofReal (CG * s) := by
    have H := twoLevel_fresh_fit_moment M W (le_rfl : W.scale ≤ L) hG hG₀ hQp hψ
    refine H.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [CG, s]
    rw [Real.sqrt_mul (zero_le_one.trans hQ), Real.sqrt_mul hp0]
    ring
  have hPn : eLpNorm P (2 * q) (completedLaw M) ≤ ENNReal.ofReal CT := by
    have hm : 0 ≤ᵐ[M.P.toMeasure] Tf := Filter.Eventually.of_forall fun ω ↦
      add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)
    rw [eLpNorm_completedLaw M hPm, q₂]
    change eLpNorm (ENNReal.ofReal ∘ Tf) _ _ ≤ _
    rw [eLpNorm_ofReal _ hm]
    refine HT hγ hgt M hM hs.order i _ (by linarith only [hQp]) ?_
    have hsmall : (4 * Q * p) * (γ * (h : ℝ) ^ 2) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 horder
    have hmul : (2 * Q * p) * γ * (h : ℝ) ≤ 1 := by
      have hA : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith only [sq_nonneg ((h : ℝ) - 1), hh1]
      calc
        _ ≤ (2 * Q * p) * γ * (h : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ (4 * Q * p) * (γ * (h : ℝ) ^ 2) := by
          have hn : 0 ≤ (2 * Q * p) * (γ * (h : ℝ) ^ 2) := by positivity
          linarith only [hn]
        _ ≤ 1 := hsmall
    have hspan' : ((m - L : ℤ) : ℝ) ≤ (J0 : ℝ) * h := by exact_mod_cast hs.2.2.2.1
    calc
      _ ≤ (2 * Q * p) * γ * ((J0 : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hspan' (by positivity)
      _ = ((2 * Q * p) * γ * (h : ℝ)) * J0 := by ring
      _ ≤ (1 : ℝ) * J0 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
      _ = _ := one_mul _
  have hjcU : latticePt (cr - 2) jc ∈ Um := hjc ▸ hgeomc.2.1
  have hjLU : latticePt (L - 2) jL ∈ Um := hjL ▸ hgeomL.2.1
  have hj'U : latticePt (cr - 2) j' ∈ Um := hj' ▸ hgeom'.2.1
  have hθc := (hnatc jc hjcU).2 L ⟨hcrL, hs.order.2.2⟩
  have hθL := (hnatL jL hjLU).2 L ⟨le_rfl, hs.order.2.2⟩
  have hnat' := (hnatc j' hj'U).1
  have hsingleton (R : Window d) : IsRoot h Nstar R R.scale {R.scale} := by
    refine ⟨le_rfl, le_add_of_nonneg_right (by positivity), Finset.mem_singleton_self _, ?_⟩
    intro l hl k hk hne
    exact (hne ((Finset.mem_singleton.1 hl).trans (Finset.mem_singleton.1 hk).symm)).elim
  have hVrot : (V.rot : Mat d) = 1 := rfl
  have hWrot : (W.rot : Mat d) = 1 := rfl
  have hVc : V.scale = cr := rfl
  have hWL : W.scale = L := rfl
  have hncm := (hnc V hVc hVrot V.scale _ (hsingleton V)).1
  have hnLm := (hnL W hWL hWrot W.scale _ (hsingleton W)).1
  have hθcm := (hθc V hVc hVrot V.scale _ (hsingleton V)).1
  have hθLm := (hθL W hWL hWrot W.scale _ (hsingleton W)).1
  have hYchm := (hYch.1 V.scale _ (hsingleton V) (.inr rfl)).1
  have hYm : AEMeasurable Y₁ M.P.toMeasure := by
    dsimp only [Y₁, DD]
    exact (((((hθcm.min hθLm).add hGm).add hYchm).add (hPm.mul hχm.aemeasurable)).add
      ((hFm.mul (hXm.mul (aemeasurable_const.add (hncm.min hnLm)))).const_mul _))
  have hDm : AEMeasurable DD M.P.toMeasure :=
    hFm.mul (hXm.mul (aemeasurable_const.add (hncm.min hnLm)))
  have heD : ENNReal.ofReal (CF * s) * (ENNReal.ofReal CK * (1 + ENNReal.ofReal (2 * CW))) =
      ENNReal.ofReal (CD * s) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul hCK, ← ENNReal.ofReal_mul (mul_nonneg hCF hs0)]
    congr 1
    dsimp only [CD]
    ring
  have heY : ENNReal.ofReal (CW * s) + ENNReal.ofReal (CG * s) + ENNReal.ofReal (CS * s) +
      ENNReal.ofReal CT * ENNReal.ofReal (Cχ * s) +
      ENNReal.ofReal Cδ * ENNReal.ofReal (CD * s) = ENNReal.ofReal (C₁ * s) := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hCT), ← ENNReal.ofReal_mul (zero_le_one.trans hCδ)]
    rw [← ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hCW) hs0) (mul_nonneg hCG hs0),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (zero_le_one.trans hCS) hs0),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C₁]
    ring
  have hCDle : CD ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hC₁le : C₁ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have htop (b : ℝ) (r : ℝ≥0∞) (hr : q < r) : B b r = ⊤ := by
    exact ite_eq_right fun ht ↦ (not_le_of_gt hr) (hqin r ht).2
  have hb (b : ℝ) (hb : b ≤ C) (r : ℝ≥0∞) :
      ENNReal.ofReal (b * s) ≤ B (C * s) r := by
    by_cases h : inOrders r
    · rw [show B (C * s) r = _ from ite_eq_left h]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb hs0)
    · rw [show B (C * s) r = _ from ite_eq_right h]
      exact le_top
  have hwiden (b b' : ℝ) (hbb : b ≤ b') (r : ℝ≥0∞) :
      orderBound (4 * Q) p b r ≤ B b' r := by
    by_cases h : inOrders r
    · have hq' := hqin r h
      rw [twoLevel_single_moment_bound (hqo r hq'.1 (hq'.2.trans (hq2.trans hq4))),
        show B b' r = _ from ite_eq_left h]
      exact ENNReal.ofReal_le_ofReal hbb
    · rw [show B b' r = _ from ite_eq_right h]
      exact le_top
  have hpack (R : Window d) (k : ℤ) (T : Finset ℤ)
      (hR : R.scale ≤ L) {Yn Yθ : (ℤ → ShellField d) → ℝ≥0∞}
      (hYn : IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p Dw 0 Yn
        (orderBound (4 * Q) p (CW * h * Real.sqrt (γ * (p + h)))))
      (hYθ : IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p Dw 0 Yθ
        (orderBound (4 * Q) p (CW * s)))
      (hYch : IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p Dw 0 Ych
        (orderBound (4 * Q) p (CS * s)))
      (hχ : IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p 96 0 χ
        (orderBound (4 * Q) p (Cχ * s)))
      (hn : ∀ ω, min (Ync ω) (YnL ω) ≤ Yn ω)
      (hθ : ∀ ω, min (Yθc L jc ω) (YθL L jL ω) ≤ Yθ ω)
      {ι : Type} [Countable ι]
      (EX : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T R k s₀ rs ι X)
      (hEX : ∀ j, (EX.index j).Admissible (3 * N) 1)
      (nEX : EX.norm CX (radiusProfile Ct p M.gamma rs) (2 * (2 * q)) ≤ ENNReal.ofReal CK) :
      IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p D 16 Y₁ (B (C * s)) ∧
      IsAdmissibleAtRoot M CX δcnt ε₀ h T R k s₀ rs Ct p D 16 DD (B (C * s)) := by
    have hσ := sigmaIoc_le_outsideSigma M R (L := L) (m := m) hR
    have hnd : ∀ ω, DD ω ≤ F ω * (X ω * (1 + Yn ω)) := fun ω ↦
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add_right (hn ω) _))
    have hny : ∀ ω, Y₁ ω ≤ Yθ ω + Ffit ω + Ych ω + P ω * χ ω + ENNReal.ofReal Cδ * DD ω :=
      fun ω ↦ add_le_add (add_le_add (add_le_add (add_le_add (hθ ω) le_rfl) le_rfl) le_rfl) le_rfl
    have hnb : orderBound (4 * Q) p (CW * h * Real.sqrt (γ * (p + h))) (2 * (2 * q)) ≤
        ENNReal.ofReal (2 * CW) := by
      rw [twoLevel_single_moment_bound h4Ord]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, mul_comm 2 CW]
      exact mul_le_mul_of_nonneg_left hsm' (zero_le_one.trans hCW)
    refine twoLevel_admissible_size_drift_at_root M hDroom hDw hq hqt (hσF.mono hσ le_rfl)
      (hσG.mono hσ le_rfl) (hσP.mono hσ le_rfl) EX hEX hYn hYθ hχ hYch hYm hDm hnd hny
      hFn hGn hPn nEX hnb (twoLevel_single_moment_bound hqOrd).le
      (twoLevel_single_moment_bound h2Ord).le (twoLevel_single_moment_bound hqOrd).le ?_ ?_ (htop _) (htop _)
    · intro r _
      rw [heD]
      exact hb CD hCDle r
    · intro r _
      rw [heD, heY]
      exact hb C₁ hC₁le r
  have hrootV (cV : ℤ) (T : Finset ℤ) (hrV : IsRoot h Nstar V cV T)
      (hcut : IsSpecifiedCutoff n h L cr i.1.1 v cV) :
      IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 16 Y₁ (B (C * s)) ∧
      IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 16 DD (B (C * s)) := by
    obtain ⟨ι, hι, EX, hEX, nEX⟩ :=
      HC ⟨hγ, hgc, hr.2.2⟩ M hM hrot hh hs i v hv cV T hrV hcut
    let : Countable ι := hι
    exact hpack V cV T hcrL (hnc V hVc hVrot cV T hrV) (hθc V hVc hVrot cV T hrV)
      (hYch.1 cV T hrV (.inr rfl))
      (hχ V hVrot hcrL (by
        change L ≤ cr + (Nstar : ℤ) * h
        have := hs.2.1
        omega) hgeomc.1 cV T hrV CX δcnt ε₀)
      (fun _ ↦ min_le_left _ _) (fun _ ↦ min_le_left _ _) EX hEX
      ((nEX _ h4Ord).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hrootW (T : Finset ℤ) (hrW : IsRoot h Nstar W m T) :
      IsAdmissibleAtRoot M CX δcnt ε₀ h T W m s₀ rs Ct p D 16 Y₁ (B (C * s)) ∧
      IsAdmissibleAtRoot M CX δcnt ε₀ h T W m s₀ rs Ct p D 16 DD (B (C * s)) := by
    have hdomX : ∀ ω, X ω ≤ rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T W m ω := by
      intro ω
      let S := {T' : Finset ℤ // W.scale ∈ T' ∧ IsMarkedScales h T'}
      change (⨅ T' : S, rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T' W m ω) ≤ _
      exact iInf_le (fun T' : S ↦ rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T' W m ω)
        ⟨T, hrW.2.2.1, hrW.2.2.2⟩
    have hEX0 := Expansion.exists_twoLevel_pure_count (μ := completedLaw M) (out := outsideSigma M W)
      (error := rootError M.nu M.gamma (sigmaBar M) W m s₀ rs) (Filter.Eventually.of_forall hdomX)
    obtain ⟨EX, hEX, nEX⟩ := hEX0
    exact hpack W m T le_rfl (hnL W hWL hWrot m T hrW) (hθL W hWL hWrot m T hrW)
      (hYch.2 T hrW) (hχ W hWrot le_rfl (le_add_of_nonneg_right (by positivity)) hgeomL.1 m T hrW CX δcnt ε₀)
      (fun _ ↦ min_le_right _ _) (fun _ ↦ min_le_right _ _) EX
      (fun j ↦ ⟨(hEX j).1.trans (Nat.zero_le _), (hEX j).2⟩) (by
        rw [nEX CX _ _ (zero_lt_one.trans_le h4Ord.1).ne']
        rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hIs1 : IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv Y₁ (B (C * s)) := by
    refine ⟨?_, fun T hT ↦ (hrootW T hT).1⟩
    intro cV T hrV hcV
    exact (hrootV cV T hrV (hcV.resolve_right (by decide))).1
  have hIsD : IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv DD (B (C * s)) := by
    refine ⟨?_, fun T hT ↦ (hrootW T hT).2⟩
    intro cV T hrV hcV
    exact (hrootV cV T hrV (hcV.resolve_right (by decide))).2
  have hIs0 : IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Y0 (B C) := by
    intro cV T hrV _
    exact twoLevel_widen_bound (hY0 V hVc hVrot cV T hrV) (Nat.div_le_self _ _) (Nat.zero_le _)
      (hwiden CW C ((le_max_left _ _).trans (le_max_right _ _)))
  have hIsosc : IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Yosc (B (C * s)) := by
    intro cV T hrV _
    obtain ⟨hm, ι, hι, EO, hEO, hEO', nEO⟩ := hnat' V hVc hVrot cV T hrV
    let : Countable ι := hι
    let EO' := EO.mulOutside (Z := fun _ ↦ (h : ℝ≥0∞)⁻¹) measurable_const
    refine ⟨hm.const_mul _, ι, hι, EO', fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hj := hEO j
      exact ⟨hj.1.trans (Nat.div_le_self _ _), hj.2.1.trans (Nat.zero_le _), hj.2.2⟩
    · have hj := hEO' j
      exact ⟨hj.1.trans (Nat.div_le_self _ _), hj.2.1.trans (Nat.zero_le _), hj.2.2⟩
    · intro r
      by_cases hin : inOrders r
      · have ho := hqin r hin
        have hn := (nEO r).trans (twoLevel_single_moment_bound (hqo r ho.1 (ho.2.trans (hq2.trans hq4)))).le
        refine ((EO.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) _ _ _ _).trans
          (mul_le_mul' le_rfl hn)).trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hh1),
          ← ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_one.trans hh1))]
        refine (ENNReal.ofReal_le_ofReal ?_).trans (hb Co (by
          exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) r)
        have hspanR : (m : ℝ) - cr ≤ (Nstar : ℝ) * h := by exact_mod_cast hspan
        dsimp only [Co]
        apply (inv_mul_le_iff₀ (zero_lt_one.trans_le hh1)).2
        have hle : 1 + ((m : ℝ) - cr) ≤ (h : ℝ) * (1 + Nstar) := by linarith only [hspanR, hh1]
        have := mul_le_mul_of_nonneg_right hle (mul_nonneg (zero_le_one.trans hCW) hs0)
        nlinarith only [this]
      · rw [show B (C * s) r = _ from ite_eq_right hin]
        exact le_top
  obtain ⟨DD', hD'adm, hD'pt⟩ := HD'point hκ hγ hgd' hcT M hM
    ((le_max_right HD HD').trans hlen) hh hs i
  refine ⟨⟨Y₁, DD, Y0, Yosc, hIs1, hIsD, hIs0, hIsosc, ?_⟩, DD', ?_, Filter.Eventually.of_forall hD'pt⟩
  · -- The deterministic readout of the parent and child.
    filter_upwards [hfit] with ω hfitω
    intro ξ
    obtain ⟨e, he, hξ⟩ := exists_twoLevel_unit_direction ξ
    let t := vecNorm ξ
    have ht : 0 ≤ t := vecNorm_nonneg _
    have hta : |t| = t := abs_of_nonneg ht
    let a := coeffField M.nu m ω
    let hU := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
    let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
    obtain ⟨u, huf, hug, hu, hbc⟩ := exists_twoLevel_affine_h1 (isBox_cube _ m).isDomain hU a ha e
    change u.toFun =ᵐ[volume.restrict Um] twoU M n m ω e at huf
    let f := fun x ↦ u.toFun x - vecDot e x
    let f₀ := fun x ↦ twoU M n m ω e x - vecDot e x
    have hff : f =ᵐ[volume.restrict Um] f₀ := huf.mono fun _ hx ↦ congrArg (· - _) hx
    have hptc := hpointc ω e he u hu hbc
    have hptL := hpointL ω e he u hu hbc
    have hL1m : L + 1 ≤ m - 1 := by
      have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 8).trans hh8)
      have := hs.2.2.1
      omega
    let Bz := cube y (L + 1)
    have hBz : Bz ⊆ Um := (chainA_cube_subset y hL1m).trans hgeomL.2.2.1
    have hWz : Wz ⊆ Um := (chainA_cube_subset y (show L ≤ m - 1 by omega)).trans hgeomL.2.2.1
    have hfLp {U : Set (Vec d)} (hsub : U ⊆ Um) : MemLp f 2 (volume.restrict U) :=
      (memLp_twoU_sub_affine M n m ω e hsub).ae_eq
        (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hff))
    have hEx : ENNReal.ofReal (affineExcessScaled L Wz f₀) ≤
        min (Yθc L jc ω) (YθL L jL ω) := by
      have hexc := hptc.2.1 jc hjcU L ⟨hcrL, hs.order.2.2⟩
      have hexL := hptL.2.1 jL hjLU L ⟨le_rfl, hs.order.2.2⟩
      rw [← hjc, Set.inter_eq_left.2 hWz] at hexc
      rw [← hjL, Set.inter_eq_left.2 hWz] at hexL
      have hExeq : affineExcessScaled L Wz f = affineExcessScaled L Wz f₀ := by
        rw [affineExcessScaled, affineExcessScaled,
          affineExcessRaw_congr_ae (ae_restrict_of_ae_restrict_of_subset hWz hff)]
      rw [← hExeq]
      exact le_min (hexc (isBox_cube y L) (hfLp hWz)).2 (hexL (isBox_cube y L) (hfLp hWz)).2
    have hoscB : ENNReal.ofReal (cubeOscillation Bz (L + 1) (twoU M n m ω e)) ≤
        1 + min (Ync ω) (YnL ω) := by
      have H := two_window_oscillation_add_datum (isBox_cube y (L + 1)) (hfLp hBz) e he
      simp only [f, sub_add_cancel] at H
      rw [← twoLevel_cubeOscillation_congr _ (ae_restrict_of_ae_restrict_of_subset hBz huf)]
      refine (ENNReal.ofReal_le_ofReal H).trans ?_
      have hnon : 0 ≤ cubeOscillation Bz (L + 1) f :=
        mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
      rw [ENNReal.ofReal_add zero_le_one hnon, ENNReal.ofReal_one]
      exact add_le_add_right (le_min
        (hptc.2.2.1 Bz (L + 1) (isBox_cube y (L + 1)) hBz (by omega))
        (hptL.2.2.1 Bz (L + 1) (isBox_cube y (L + 1)) hBz (by omega))) _
    have hδunit (x : Vec d) (l : ℤ) (hl : l ≤ L) (hx : cube x l ⊆ Wz) :
        sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω e) ≤ DD ω * decay L l := by
      have H := Hdr hκ hγ hgd hcT M hM ((le_max_left _ _).trans hlen) hh hs i ω e x l hl hx
      exact H.trans (mul_le_mul' (by dsimp only [DD]; rw [mul_assoc]; gcongr) le_rfl)
    let e' := matVecMul (1 + blockFresh M hs.order i ω) e
    have he' : vecNorm e' ≤ Tf ω := by
      have heq : e' = e + matVecMul (blockFresh M hs.order i ω) e :=
        (Matrix.add_mulVec _ _ _).trans (congrArg (· + _) (Matrix.one_mulVec _))
      rw [heq]
      refine (norm_add_le (WithLp.toLp 2 e) (WithLp.toLp 2 (matVecMul (blockFresh M hs.order i ω) e))).trans ?_
      change vecNorm e + vecNorm (matVecMul (blockFresh M hs.order i ω) e) ≤ _
      rw [he]
      have := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (blockFresh M hs.order i ω) e
      rw [he, mul_one] at this
      exact add_le_add_right this _
    have hSize : normalizedSize (sigmaBar M) Cδ L Wz (twoW M hs.order i ω e)
        (twoG M n L m i.1.1 ω e) ≤ Y₁ ω := by
      have H := ENNReal.ofReal_le_ofReal (twoLevel_child_oscillation_le M hs.order i ω e)
      have hfit' := hfitω e he
      have hχ' := hχpoint ω e'
      have hδ_L := hδunit y L le_rfl (subset_refl _)
      have hdec : decay L L = 1 := by simp [decay]
      rw [hdec, mul_one] at hδ_L
      simp only [normalizedSize, Y₁]
      refine add_le_add ?_ (mul_le_mul' le_rfl hδ_L)
      refine H.trans ?_
      have hex0 : 0 ≤ affineExcessScaled L Wz f₀ :=
        mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
      have hnorm0 (g : Vec d → ℝ) : 0 ≤ (3 : ℝ) ^ (-L) * normalizedL2On Wz g :=
        mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
      rw [ENNReal.ofReal_add (add_nonneg hex0 (vecNorm_nonneg _)) (hnorm0 _),
        ENNReal.ofReal_add hex0 (vecNorm_nonneg _)]
      have hcχ := hχ'.trans ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal he')).trans_eq
        (mul_comm _ _))
      exact (add_le_add (add_le_add hEx hfit') hcχ).trans_eq (by ac_rfl)
    have hOscUnit (l : ℤ) (hl : cr < l) (hlm : l < m) :
        ENNReal.ofReal (cubeOscillation (cube z l) l f₀) ≤ Ynatc j' ω := by
      have hUsub := hgeom'.2.2.1 l hlm
      have H := hptc.2.1 j' hj'U l ⟨hl.le, hlm.le⟩
      rw [← hj', Set.inter_eq_left.2 hUsub] at H
      rw [← twoLevel_cubeOscillation_congr _ (ae_restrict_of_ae_restrict_of_subset hUsub hff)]
      exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (vecNorm_nonneg _))).trans
        (H (isBox_cube z l) (hfLp hUsub)).1
    let gradE := solutionGrad Um hU a ha e 0
    have hEnergyUnit (U : Set (Vec d)) (hUd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (hUs : U ⊆ Um) (l : ℤ) (hl : cr < l) (hlm : l ≤ m + 1)
        (heU : cube z l ∩ Um = U) :
        ENNReal.ofReal ((sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu) * avgL2 U gradE ≤ Y0 ω := by
      have H := hptc.2.2.2.2.1 j' hj'U l hl hlm
      rw [← hj', heU] at H
      have heg : MemVectorL2 U gradE :=
        (u.grad_memVectorL2.mono_measure (Measure.restrict_mono hUs le_rfl)).ae_eq
          (ae_restrict_of_ae_restrict_of_subset hUs hug)
      change _ * (((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (gradE x) ^ 2)) ^
        (1 / 2 : ℝ)) ≤ _
      have hpref : 0 ≤ (sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu :=
        mul_nonneg (Real.rpow_nonneg (Annealed.sigmaBar M cr).2.le _) (Real.sqrt_nonneg _)
      rw [← twoLevel_normalizedL2_eq hUd heg, ← ENNReal.ofReal_mul hpref]
      rw [normalizedL2On_congr_ae ((Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset hUs hug)).mono fun x hx ↦ congrArg vecNorm hx)]
      exact H
    have hξ' : t • e = ξ := hξ.symm
    obtain ⟨hUξ, hWξ, hGξ⟩ := twoLevel_remainder_smul M hs.order i ω t e
    rw [hξ'] at hUξ hWξ hGξ
    have hgradξ := (twoLevel_solution_smul hU a ha t e).2
    rw [hξ'] at hgradξ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [twoLevel_normalizedSize_congr _ _ _ hWξ hGξ]
      change normalizedSize _ _ _ _ (t • twoW M hs.order i ω e) (t • twoG M n L m i.1.1 ω e) ≤ _
      rw [AnomalousScaling.Prelim.normalizedSize_smul_abs, hta, mul_comm]
      exact mul_le_mul' hSize le_rfl
    · intro x l hl hx
      rw [AnomalousScaling.TwoLevel.twoLevel_sizeDelta_congr_ae _ _ (ae_restrict_of_ae_restrict_of_subset hx hGξ)]
      change sizeDelta _ _ _ (t • twoG M n L m i.1.1 ω e) ≤ _
      rw [AnomalousScaling.Prelim.sizeDelta_smul, hta]
      exact (mul_le_mul' le_rfl (hδunit x l hl hx)).trans_eq (by ac_rfl)
    · intro l hl hlm
      have hsub := hgeom'.2.2.1 l hlm
      have heq : (fun x ↦ twoU M n m ω ξ x - vecDot ξ x) =ᵐ[volume.restrict (cube z l)]
          fun x ↦ t * f₀ x := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hUξ] with x hx
        have hdot : vecDot ξ x = t * vecDot e x := (congrArg (fun r ↦ vecDot r x) hξ).trans (vecDot_smul_left ..)
        rw [hx, hdot, mul_sub]
      rw [twoLevel_cubeOscillation_congr _ heq, twoLevel_cubeOscillation_smul, hta]
      have hh0 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hhn.ne'
      have hhf : (h : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      dsimp only [Yosc]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hh0 hhf, one_mul, mul_comm]
      exact mul_le_mul' (hOscUnit l hl hlm) le_rfl
    · dsimp only [avgL2]
      rw [twoLevel_gradient_readout_smul t hgradξ, hta]
      refine (by
        rw [mul_left_comm, mul_comm (ENNReal.ofReal t)]
        exact mul_le_mul' (hEnergyUnit Um hU (subset_refl _) (m + 1) (by have := hs.1; have := hs.2.1; omega)
          le_rfl (Set.inter_eq_right.2 hgeom'.2.2.2)) le_rfl)
    · intro l hl hlm
      dsimp only [avgL2]
      have hsub := hgeom'.2.2.1 l hlm
      rw [twoLevel_gradient_readout_smul t (ae_restrict_of_ae_restrict_of_subset hsub hgradξ), hta,
        mul_left_comm, mul_comm (ENNReal.ofReal t)]
      exact mul_le_mul' (hEnergyUnit (cube z l) (cube_isDomain z l) hsub l hl (by omega)
        (Set.inter_eq_left.2 hsub)) le_rfl
  · intro Wr T hR hz hl hrW
    refine twoLevel_widen_bound (hD'adm Wr T hR hz hl hrW s₀ rs Ct p D) le_rfl le_rfl ?_
    intro r
    by_cases hin : inOrders r
    · have hr' := hqin r hin
      have hrt : r ≠ ⊤ := ne_top_of_le_ne_top hqt hr'.2
      rw [ite_eq_left ⟨hr'.1, hrt⟩, ite_eq_left hin]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · rw [ite_eq_right hin]
      exact le_top

end AnomalousScaling.TwoLevel
