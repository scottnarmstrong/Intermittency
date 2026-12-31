module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Weighted.Defs.Bad
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.Moments_cubeOscAvg
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import QuenchedIntermittency.Ext.Range.Numerics
import QuenchedIntermittency.Frozen.structureFn_scale_comparison
import QuenchedIntermittency.Frozen.spatialAvg_second_moment_le
import AnomalousScaling.Ext.Readout.Homogenization
import IntermittentField.Frozen.structureFn_almost_monotone
import IntermittentField.Frozen.inviscidStructureFn_joining
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import QuenchedIntermittency.Moments.Window.Max.Window
import QuenchedIntermittency.Moments.Window.Spatial.WindowMoment
import QuenchedIntermittency.Lower.Energy.SmallCube
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The common range in Definition 5.1

The AZ order coefficient is supplied from Appendix A. All order coefficients
are fixed before the molecular ceiling and its AZ disorder threshold.
Both window bounds and the scale comparisons apply throughout the window
range, while the second moment uses the final, smaller order cap.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- Definition 5.1. The common threshold applies to the homogenization moments, window estimates
(including the supremum over tops), structure function comparisons, and second moment estimate. -/
theorem exists_quenched_window_range (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {cAZ₀ cT csg Csl Cex Cbw : ℝ} (hAZ : 0 < cAZ₀)
    (hcT : 0 < cT) (hcsg : 0 < csg) (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (jd kb : ℕ) (cAZ cx chat crg Hx Hhat C Ch Cδ W A S B cflat : ℝ)
      (γhom γx γhat γSS γB : ℝ),
      IsLeast {j : ℕ | 4 ≤ j ∧ 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2} jd ∧
      4 ≤ kb ∧ cAZ ∈ Set.Ioc 0 cAZ₀ ∧ 1 ≤ C ∧ 144 * Cex ≤ Cδ ∧
      1 ≤ Cδ ∧ 1 ≤ W ∧ 1 ≤ A ∧ 1 ≤ S ∧ 1 ≤ B ∧
      let cw := min (cAZ / 2) (min (7 / 20 * cx) (min (chat / 2) crg))
      let Hstar := max Hx (max Hhat 2)
      cflat ∈ Set.Ioc 0 cw ∧
      ∀ Cmol ≥ (0 : ℝ), ∀ γAZ > (0 : ℝ), ∃ γflat ∈ Set.Ioc 0 (min γAZ (min γhom (min γx
          (min γhat (min γSS (min γB (1 / 256))))))),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γflat,
      let h := blockLength κ γ
      let pw := cw * (γ * h) ^ (-(1 / 2 : ℝ))
      let pflat := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      let CΦ := 4 * (1 + Csl * chiConstant d + 2 * badConstant d h.toNat)
      let θ₁ := thetaOne cT cstar γ h.toNat
      max (Hstar * (1 + max Cmol 1)) (max (jd + kb + 10 : ℕ) 32) ≤ (h : ℝ) ∧
      γ * (h : ℝ) ^ 9 ≤ 1 ∧ 3 ≤ pflat ∧ pflat ≤ pw ∧ 120 * pw ≤ (C * γ)⁻¹ ∧
      (∀ q ∈ Set.Icc 1 (120 * pw), q ∈ Set.Icc 1 (C * γ)⁻¹) ∧
      CΦ ^ (20 * pw) * Real.exp (-csg * θ₁ ^ 2 / 2) ≤ 1 ∧
      Real.exp (Ch * pw * Real.sqrt γ) ≤ 3 / 2 ∧
      4 ≤ crg * (γ * h) ^ (-(1 / 2 : ℝ)) ∧
      (∀ p ∈ Set.Icc 2 pw, (γ, p) ∈ admissibleRange κ cAZ γAZ ∧
        20 / 7 * p ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) ∧
        p ≤ chat * (γ * h) ^ (-(1 / 2 : ℝ)) ∧
        p ≤ crg * (γ * h) ^ (-(1 / 2 : ℝ))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ (m : ℤ) (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
        ∀ s ∈ Set.Icc (8 * γ) 1, ∀ q ∈ Set.Icc 1 (120 * pw),
        ∫⁻ ω, ENNReal.ofReal (homogErrorS s R x m (coeffField M.nu m ω).toFun (sigmaBar M m)) ^ q
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * s⁻¹ * Real.sqrt (q * γ)) ^ q) ∧
      ∀ p ∈ Set.Icc 2 pw, ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      ∀ e : Vec d, vecNorm e = 1 →
      (∀ w : Window d, w.rot = 1 → ∀ hl : n + 2 ≤ w.scale, ∀ e'' : Vec d, vecNorm e'' = 1 →
        (∫⁻ ω, ⨆ k : ℕ, flatObservable (sigmaBar M) Cδ M.nu n e'' p (w.scale + k) w ω ∂M.P.toMeasure)
          ≤ ENNReal.ofReal (W ^ p) * structureFn M e'' p w.scale n hl) ∧
      (PointRangeDependence M →
        ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m → ∀ r : ℕ, 0 < r → r ≤ 2 →
        ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
        ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
        (∀ a, ‖(w a).centre - x a‖ ≤ (3 : ℝ) ^ l / 2) →
        Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
        ∀ hcl : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
        ∀ hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m,
        ∀ ξ : Vec d, vecNorm ξ = 1 →
        (∫⁻ ω, ∏ a, Moments.windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω
          ∂M.P.toMeasure) ≤
          ENNReal.ofReal (A ^ p) * structureFn M e p l n hn ^ r *
            ∑ b, (∫⁻ ω, Moments.cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hcl b)) ω ^
              (10 / 7 * ((r : ℝ) * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ)) ∧
      (∀ r : ℕ, (r : ℤ) < h → ∀ b₁ b : ℕ, b₁ ≤ b →
        let m₁ := residueScale n h r b₁
        let m := residueScale n h r b
        ∀ (hm₁ : n + 2 ≤ m₁) (hm : n + 2 ≤ m),
          0 < structureFn M e p m₁ n hm₁ ∧ structureFn M e p m₁ n hm₁ < ⊤ ∧
          0 < structureFn M e p m n hm ∧ structureFn M e p m n hm < ⊤ ∧
          |Real.log ((structureFn M e p m n hm).toReal / (structureFn M e p m₁ n hm₁).toReal) -
              growthExponent d p * tau M.nu γ cstar m₁ (m - m₁).toNat| ≤
            S * p * Real.sqrt γ + S * ((b : ℝ) - b₁) * p ^ 2 * γ) ∧
      (∀ (s s' : ℤ) (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s'), |s - s'| ≤ h →
        ENNReal.ofReal (S ^ (-p)) * structureFn M e p s' n hs' ≤ structureFn M e p s n hs ∧
        structureFn M e p s n hs ≤ ENNReal.ofReal (S ^ p) * structureFn M e p s' n hs') ∧
      (∀ (s₁ s₂ : ℤ) (h₁ : n + 2 ≤ s₁) (h₂ : s₁ ≤ s₂),
        structureFn M e p s₁ n h₁ ≤ 2 * ENNReal.ofReal (S ^ p) * structureFn M e p s₂ n (h₁.trans h₂)) ∧
      (∀ (s s' : ℤ) (hs' : n + 2 ≤ s') (hss' : s' ≤ s), h ∣ s - s' ∨ s' = n + 2 →
        structureFn M e p s' n hs' ≤ ENNReal.ofReal (3 / 2) * structureFn M e p s n (hs'.trans hss')) ∧
      (p ≤ pflat → ∀ (m : ℤ) (hm : n + 2 ≤ m) (ξ : Vec d), vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hm ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (B ^ p) * structureFn M e p m n hm ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  classical
  have hexj : ∃ j : ℕ, 4 ≤ j ∧ 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (1 + (rhoC d + 4) * Real.sqrt d))
      (by norm_num : (1 : ℝ) < 3)
    refine ⟨k + 4, by omega, ?_⟩
    have H := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show k ≤ k + 4 by omega)
    linarith only [hk, H]
  let jd := Nat.find hexj
  have hjd : IsLeast {j : ℕ | 4 ≤ j ∧ 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2} jd :=
    ⟨Nat.find_spec hexj, fun _ hj ↦ Nat.find_min' hexj hj⟩
  obtain ⟨kb, hkb, HX⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γx, _, Hx, hcx, -, hγx, -, hHx, _⟩ := HX cstar hcstar κ hκ
  obtain ⟨chat, γhat, Ch, Hhat, hchat, -, hγhat, -, hCh, hHhat, Hhat'⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  obtain ⟨γB, crg, hγB, hcrg, Hinv⟩ := inviscidStructureFn_joining d hd cstar hcstar κ hκ
  obtain ⟨_, _, _, _, γSS, _, _, _, _, hγSS, _, _, _⟩ := qienergy_small_cube d cstar hcstar.1
  obtain ⟨C, _, γhom, hC, -, hγhom, Hhom⟩ := Readout.exists_homogenization_rotCube d cstar hcstar.1
  obtain ⟨δW, _, HW⟩ := qiwinA_window_max d hd cstar hcstar κ hκ
  obtain ⟨δA, _, HA⟩ := Moments.qiwinB2_multi d hd hcstar hκ hjd.1.2
  let Cδ := max (144 * Cex) (max δW δA)
  obtain ⟨cW, W, hcW, hw1, hW, HW⟩ := HW Cδ ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨A, hA, cA, hcA, HA⟩ := HA Cδ ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨S, cS, hS, hcS, HS⟩ := structureFn_scale_comparison d hd cstar hcstar κ hκ
  obtain ⟨B, cB, hB, hcB, HB⟩ := spatialAvg_second_moment_le d hd cstar hcstar κ hκ
  let cAZ := min cAZ₀ (min cW (min cA cS))
  have hcAZ : 0 < cAZ := lt_min hAZ (lt_min hcW (lt_min hcA.1 hcS.1))
  have hcAZ1 : cAZ ≤ 1 := ((min_le_right ..).trans (min_le_left ..)).trans hw1
  let cw := min (cAZ / 2) (min (7 / 20 * cx) (min (chat / 2) crg))
  have hcw : 0 < cw := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) hcrg))
  have hcwAZ : cw ≤ cAZ := (min_le_left ..).trans (half_le_self hcAZ.le)
  let cflat := min cw cB
  have hcf : 0 < cflat := lt_min hcw hcB.1
  refine ⟨jd, kb, cAZ, cx, chat, crg, Hx, Hhat, C, Ch, Cδ, W, A, S, B, cflat,
    γhom, γx, γhat, γSS, γB, hjd, hkb, ⟨hcAZ, min_le_left ..⟩, hC, le_max_left ..,
    (show 1 ≤ Cδ from (show 1 ≤ 144 * Cex by linarith only [hex]).trans (le_max_left ..)),
    hW, hA, hS, hB, ⟨hcf, min_le_left ..⟩, ?_⟩
  intro Cmol hmol γAZ hγAZ
  obtain ⟨γW, hγW, hγWmax, HW⟩ := HW cw hcw (hcwAZ.trans ((min_le_right ..).trans (min_le_left ..))) Cmol hmol
  obtain ⟨γA, hγA, HA⟩ := HA cw ⟨hcw, hcwAZ.trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..)))⟩ Cmol hmol
  obtain ⟨γS, hγS, HS⟩ := HS Cmol hmol
  obtain ⟨γB', hγB', HB⟩ := HB Cmol hmol
  let Hstar := max Hx (max Hhat 2)
  let H := max (Hstar * (1 + max Cmol 1)) (jd + kb + 10 : ℕ)
  obtain ⟨γN, hγN, HN⟩ := exists_quenched_window_numerics d hκ.1 hcstar.1 hcf (min_le_left cw cB)
    ((min_le_left ..).trans (by linarith only [hcAZ1])) hC (zero_le_one.trans hCh)
    hcT hcsg hsl hex hbw (le_max_left (144 * Cex) (max δW δA)) H
  let G := min γAZ (min γhom (min γx (min γhat (min γSS (min γB (1 / 256))))))
  let γflat := min G (min γN (min γW (min γA (min γS γB'))))
  have hG : 0 < G :=
    lt_min hγAZ (lt_min hγhom.1 (lt_min hγx (lt_min hγhat (lt_min hγSS (lt_min hγB (by norm_num))))))
  refine ⟨γflat, ⟨lt_min hG (lt_min hγN.1 (lt_min hγW (lt_min hγA.1 (lt_min hγS.1 hγB'.1)))),
    min_le_left ..⟩, ?_⟩
  intro γ hγ h pw pflat CΦ θ₁
  have hh0 : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hh : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh0
  have hhR : (h.toNat : ℝ) = h := by exact_mod_cast hh
  have hgs := hγ.2
  dsimp only [γflat, G] at hgs
  simp only [le_min_iff] at hgs
  obtain ⟨⟨hgAZ, hghom, _hgx, hghat, _hgSS, hgB, _hg256⟩, hgN, hgW, hgA, hgS, hgB'⟩ := hgs
  obtain ⟨hheight, h9, h3, hpfw, h120, hroom, htail, hcomp⟩ := HN γ ⟨hγ.1, hgN⟩ h.toNat hh
  rw [hhR] at hheight h9 h3 hpfw h120 hroom htail hcomp
  have hheight' : max (Hstar * (1 + max Cmol 1)) (max (jd + kb + 10 : ℕ) 32) ≤ (h : ℝ) := by
    simpa only [H, max_assoc] using hheight
  have hΦ : CΦ ≤ 4 * (1 + Csl * chiConstant d + 5 * badConstant d h.toNat) := by
    dsimp only [CΦ]
    linarith only [(badConstant_pos d h.toNat).le]
  have hΦ0 : 0 ≤ CΦ := by
    have := zero_le_one.trans hsl
    have := (badConstant_pos d h.toNat).le
    dsimp only [CΦ, chiConstant]
    positivity
  have h3w : 3 ≤ pw := h3.trans hpfw
  have htail' : CΦ ^ (20 * pw) * Real.exp (-csg * θ₁ ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΦ0 hΦ (by positivity)) (Real.exp_pos _).le).trans htail
  have hbase : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (mul_nonneg hγ.1.le (by exact_mod_cast hh0)) _
  have hcap {a p : ℝ} (hp : p ≤ pw) (ha : cw ≤ a) : p ≤ a * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hp.trans (mul_le_mul_of_nonneg_right ha hbase)
  have hcS' : cw ≤ cS := hcwAZ.trans (by simp [cAZ])
  refine ⟨hheight', h9, h3, hpfw, h120, hroom, htail', hcomp, (Hinv γ hγ.1 hgB).1, ?_, ?_⟩
  · intro p hp
    have hcx' : cw ≤ 7 / 20 * cx := (min_le_right ..).trans (min_le_left ..)
    have hcxp := hcap hp.2 hcx'
    exact ⟨⟨hγ.1, hgAZ, hp.1, hcap hp.2 hcwAZ⟩, by linarith only [hcxp],
      hcap hp.2 ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_left ..).trans (half_le_self hchat.le)))),
      hcap hp.2 ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  intro M hM hrot
  refine ⟨?_, ?_⟩
  · intro m R hR x s hs q hq
    exact (((Hhom γ M hM hrot hghom).2.2 m R hR x).1 s hs).2 q (hroom q hq)
  intro p hp n hρ e he
  have hΓ : (γ, p) ∈ admissibleRange κ cw γA := ⟨hγ.1, hgA, hp.1, hp.2⟩
  have hcmp := HS cw ⟨hcw, hcS'⟩ γ p ⟨hγ.1, hgS, hp.1, hp.2⟩ M hM hrot n hρ e he
  have hHhat' : Hhat * (1 + Cmol) ≤ (h : ℝ) := by
    refine le_trans ?_ ((le_max_left ..).trans hheight')
    dsimp only [Hstar]
    gcongr
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact le_max_left ..
  have hh1 : (1 : ℝ) ≤ h := (by norm_num : (1 : ℝ) ≤ 32).trans ((le_max_right ..).trans
    ((le_max_right ..).trans hheight'))
  have hρ' := hρ.trans (div_le_self hmol hh1)
  have hhcap : cw ≤ chat := (min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_left ..).trans (half_le_self hchat.le)))
  have hnear := (Hhat' Cmol hmol γ hγ.1 hghat hHhat' M hM hrot n hρ' p hp.1 (hcap hp.2 hhcap) e he).2.1
  refine ⟨?_, ?_, hcmp.1, hcmp.2.1, hcmp.2.2, ?_, ?_⟩
  · intro w hw hl e'' he''
    have H := HW γ hγ.1 hgW M hM hrot p hp.1 hp.2 n hρ e'' he'' w hl
    have hmono : Monotone fun k : ℕ ↦
        flatObservable (sigmaBar M) Cδ M.nu n e'' p (w.scale + k) w := by
      intro i j hij ω
      have ht : w.scale + (i : ℤ) ≤ w.scale + j := by omega
      exact Finset.sup_mono (Finset.Icc_subset_Icc le_rfl ht)
    rw [lintegral_iSup (fun k ↦ wtChildren_measurable_flatObservable M Cδ e'' _ hl (by linarith only [hp.1]))
      hmono]
    apply iSup_le
    intro k
    exact H (w.scale + k) (le_add_of_nonneg_right (Int.natCast_nonneg k))
  · intro hrd m l hn hm r hr hr' w x hw hx hsep hcl hI ξ hξ
    exact HA hΓ M hM hrot hrd n hρ e he m l hn hm r hr hr' w x hw hx hsep hcl ξ hξ
  · intro s s' hs' hss' hsteps
    have hExp : Real.exp (Ch * p * Real.sqrt γ) ≤ 3 / 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans hCh)) (Real.sqrt_nonneg _))).trans hcomp
    exact (hnear s s' hs' hss' hsteps).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hExp) le_rfl)
  · intro hpf m hm ξ hξ
    exact (HB γ hγ.1 hgB').2 M hM hrot p hp.1
      (hpf.trans (mul_le_mul_of_nonneg_right (min_le_right cw cB) hbase)) n hρ m hm e ξ he hξ

end QuenchedIntermittency
