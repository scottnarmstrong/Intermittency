module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegC.Representative
import AnomalousScaling.TwoLevel.A2.LocalizedDrift
import AnomalousScaling.TwoLevel.A2.SkewDrift
import AnomalousScaling.TwoLevel.ChainA.Cubes
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Increments.Viscous.Skew

/-! # The band forcing on a far window, with a load (Lemma 13.5(a))

Source: `sections/14-forced.tex:156`, the paragraph "The comparison on a cell". On the window
`W = x_Q + □_{l+2}` of a good cell let `-∇·a_m∇u = ∇·F` with a load of size at most `Φ`. The shells
above the scale `l + 2` are moved to the right-hand side: on a far window `x + □_{l-3}` they give
the forcing `(u - (u)_V) ∇·(k_m - k_{l+2})`. Its size is at most `C γ^{1/4} (M(W; u) + Φ)`, by the
localized regularity estimate for the field with top `l + 2`, which allows a load. With `F = 0`,
`Φ = 0` this is `QuenchedIntermittency.qilowC_actual_forcing`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- (T2) bounds the band of the shells above `l + 2` on the window: its size is
`3^{γ(l+2)} γ^{-1/8}`. -/
private theorem band_size [NeZero d] {M : ABKModel d} {ω : ℤ → ShellField d} {m l : ℤ}
    {z : Fin d → ℤ}
    (h : LowTopSkew M ω m l z) :
    skewSize 1 (l + 2) (cube (latticePt l z) (l + 2)) (shellBand ω (l + 2) m) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (M.gamma * ((l + 2 : ℤ) : ℝ)) * M.gamma ^ (-(1 / 8) : ℝ)) := by
  set t := M.gamma * ((l + 2 : ℤ) : ℝ) with ht
  have hd : 1 ≤ (d : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 (Nat.pos_of_neZero d)) (by norm_num)
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-t)) *
      skewSize 1 (l + 2) (cube (latticePt l z) (l + 2)) (shellBand ω (l + 2) m) ≤
        ENNReal.ofReal (M.gamma ^ (-(1 / 8) : ℝ)) := by
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) h
    rw [neg_mul]
    exact le_mul_of_one_le_left (by positivity) hd
  calc _ = ENNReal.ofReal ((3 : ℝ) ^ t) * (ENNReal.ofReal ((3 : ℝ) ^ (-t)) *
        skewSize 1 (l + 2) (cube (latticePt l z) (l + 2)) (shellBand ω (l + 2) m)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add three_pos,
          add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' le_rfl h1

/-- (B3): the count of bad scales costs at most a factor `γ^{-1/8}`. -/
private theorem exp_count_le {γ CX : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hCX : 1 ≤ CX) {X : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (|Real.log γ| / (8 * CX))) :
    (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) ≤
      ENNReal.ofReal (Real.exp CX * γ ^ (-(1 / 8) : ℝ)) := by
  rw [ite_eq_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)]
  have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hX
  rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ1), le_div_iff₀ (by linarith only [hCX])] at h
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos hγ, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

/-- **The band forcing with a load.** Conditions (T2) and (B3) give, on a far window of the cell, a
forcing of size at most `C γ^{1/4} (M(W; u) + Φ)` for every solution `u` on `W = x_Q + □_{l+2}` with
a load `F` whose size on the cube `x + □_{l-1}` is at most `Φ`. -/
theorem loadedCell_band_forcing (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ Γ H C : ℝ, 0 < Γ ∧ 8 ≤ H ∧ 0 < C ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) {m l : ℤ} {z j J : Fin d → ℤ},
      j ∈ lowFarIndex l z J → LowTopSkew M ω m l z → LowBottomThree M ω ε₀ δcnt h CX l z J →
      let W := cube (latticePt l z) (l + 2)
      let x := latticePt (l - 5) j
      ∀ (u : H1Function W) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 W F →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) W u F →
      sizeDelta (sigmaBar M) (l - 1) (cube x (l - 1)) F ≤ ENNReal.ofReal Φ →
      sizeDelta (sigmaBar M) (l - 3) (cube x (l - 3))
        (fun p ↦ (u.toFun p - volumeAverage (cube x (l - 2)) u.toFun) • bandForcing ω m (l + 2) p) ≤
          ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * (cubeOscillation W (l + 2) u.toFun + Φ)) := by
  obtain ⟨γ₁, hγ₁, t₀, H, Cr, ht₀, hH, hCr, Hreg⟩ := htriple
  obtain ⟨γ₂, hγ₂, Cd, hCd, Hdrift⟩ := exists_twoLevel_skew_drift d hc
  obtain ⟨A, γ₃, hA, hγ₃, -, Hsize⟩ := Viscous.exists_band_size_le d hc
  let D : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 3)
  have hD : 1 ≤ D := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨min γ₁ (min γ₂ (min γ₃ ((t₀ / A) ^ (8 : ℕ)))), H, Cd * (Cr * (Real.exp CX * D)),
    lt_min hγ₁.1 (lt_min hγ₂.1 (lt_min hγ₃ (pow_pos (div_pos ht₀.1 hA) _))), hH, by positivity, ?_⟩
  intro γ M hM hγ h hh ω m l z j J hj hT hB W x u F Φ hΦ hF hu hload
  simp only [le_min_iff] at hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.1.trans (hγ₁.2.trans (by norm_num))
  let Y := γ ^ (-(1 / 8) : ℝ)
  have hY : 0 < Y := Real.rpow_pos_of_pos hγ0 _
  have hXW : cube x (l - 1) ⊆ W := (chainA_cube_subset x (by omega)).trans
    (Increments.cube_subset_of_mem_cell le_rfl hj.1).2
  have hopen := (compare_cube_domain x (l - 1)).1.isOpen
  -- the band is small in the units of the diffusivity
  have hband := band_size hT
  rw [hM.1] at hband
  have hsmall : skewSize (sigmaBar M (l + 2)) (l + 2) (cube x (l - 1)) (shellBand ω (l + 2) m) ≤
      ENNReal.ofReal t₀ := by
    refine (Hsize γ M hM hγ.2.2.1 (l +
      2) _ _ ((Viscous.skewSize_descend hγ1 hY.le le_rfl hXW hband).trans
      (ENNReal.ofReal_le_ofReal ?_))).trans (ENNReal.ofReal_le_ofReal ?_)
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (by norm_num))
        (by positivity)
    · have h8 := Real.rpow_le_rpow hγ0.le hγ.2.2.2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht₀.1 hA).le] at h8
      norm_num at h8
      exact (le_div_iff₀' hA).1 (by simpa only [one_div] using h8)
  -- the localized regularity estimate for the field with top `l + 2`
  have key := Hreg γ M hM hγ.1 h hh ∅ (by simp) (l₁ := l - 2) (m := l + 2)
    (by omega) 1 (one_mem _) x
    {p | ∀ i, |p i - x i| < 2 / 3 * (3 : ℝ) ^ (l - 2)}
    (fun p hp i ↦ (norm_le_pi_norm (p - x) i).trans_lt hp) ω
  rw [compare_rotCube_one, show l - 2 + 1 = l - 1 by ring] at key
  have hu' : IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu (l + 2) ω y + shellBand ω (l + 2) m y)
      (cube x (l - 1)) (u.restrict hopen hXW) F := by
    rw [show (fun y ↦ coeffField M.nu (l + 2) ω y + shellBand ω (l + 2) m y) =
      ⇑(coeffField M.nu m ω) from
      funext fun y ↦ (coeffField_eq_add_shellBand M.nu ω (l + 2) m y).symm]
    exact isDivFormWeakSolutionOn_restrict hopen hXW hu
  have hloc := (key _ (Viscous.isSkewW2Infty_shellBand ω (l + 2) m x (l - 1)) (.inr hsmall) F
    (hF.mono_measure (Measure.restrict_mono hXW le_rfl)) (u.restrict hopen hXW) hu' 1 le_rfl).2
  let B := lowCount M ω ε₀ δcnt h l j
  let O := cubeOscillation W (l + 2) u.toFun
  have hO : 0 ≤ O := mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hosc : cubeOscillation (cube x (l - 1)) (l - 1) u.toFun ≤ D * O := by
    refine (LocalStability.collar_cubeOscillation_le hXW u.memL2).trans_eq ?_
    rw [show ((l + 2 : ℤ) : ℝ) - ((l - 1 : ℤ) : ℝ) = 3 by push_cast; ring]
  -- the constant of the estimate
  have hN : (if B = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (B.toReal + 1)))) *
      normalizedSize (fun k ↦ (Annealed.sigmaBar M k : ℝ)) 1 (l - 1) (cube x (l - 1)) u.toFun F ≤
        ENNReal.ofReal (Real.exp CX * Y * (D * (O + Φ))) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (exp_count_le hγ0 hγ1 hCX (hM.1 ▸ hB j hj)) ?_
    rw [normalizedSize, ENNReal.ofReal_one, one_mul, mul_add,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal hosc)
      (hload.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hΦ hD)))
  obtain ⟨v, hcont, hae, hhol, hbdd⟩ := hloc (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN)
  have hN' := ENNReal.toReal_le_of_le_ofReal (by positivity) hN
  set N := ((if B = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (B.toReal + 1)))) *
      normalizedSize (fun k ↦ (Annealed.sigmaBar M k : ℝ)) 1 (l - 1)
        (cube x (l - 1)) u.toFun F).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  obtain ⟨hv, haeV, hhV, hbV⟩ := regularity_representative_on_topCube (one_mem _) x (l - 2)
    u.toFun v (Cr * N)
    hcont hae hhol hbdd
  -- the drift estimate on the far window
  have h := Hdrift M hM hγ.2.1 1 (one_mem _) x (l - 2) v hv (shellBand ω (l + 2) m)
    ((compare_rotCube_one x (l - 2)).symm ▸ Viscous.isSkewW2Infty_shellBand ω (l + 2) m x (l - 2))
    (by positivity) hY.le hhV hbV (by
      rw [compare_rotCube_one]
      exact Viscous.skewSize_descend hγ1 hY.le (by omega)
        ((chainA_cube_subset x (by omega)).trans hXW) hband)
    1 (one_mem _) x (l - 3) (by omega)
    (by simpa only [compare_rotCube_one] using chainA_cube_subset x (by omega : l - 3 ≤ l - 2))
  rw [compare_rotCube_one] at haeV
  simp only [compare_rotCube_one] at h
  have havg : volumeAverage (cube x (l - 2)) v = volumeAverage (cube x (l - 2)) u.toFun := by
    rw [volumeAverage, volumeAverage, integral_congr_ae haeV]
  rw [twoLevel_sizeDelta_congr_ae (sigmaBar M) (l - 3) (v := fun p ↦
    (u.toFun p - volumeAverage (cube x (l - 2)) u.toFun) • bandForcing ω m (l + 2) p) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (chainA_cube_subset x (by omega : l - 3 ≤ l - 2)) haeV] with p hp
      rw [havg, hp]
      rfl)] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : (3 : ℝ) ^ (-((7 / 8 - γ) * (((l - 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ)))) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    rw [show ((l - 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ) = 1 by push_cast; ring]
    linarith only [hγ.1, hγ₁.2]
  have hYY : Real.sqrt γ * Y * Y = γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0, ← Real.rpow_add hγ0]
    norm_num
  calc _ ≤ Cd * Real.sqrt γ * Y * (Cr * N) := mul_le_of_le_one_right (by positivity) h3
    _ ≤ Cd * Real.sqrt γ * Y * (Cr * (Real.exp CX * Y * (D * (O + Φ)))) := by gcongr
    _ = Cd * (Cr * (Real.exp CX * D)) * (Real.sqrt γ * Y * Y) * (O + Φ) := by ring
    _ = _ := by rw [hYY]

end ScalarMultifractal.Forced
