module

public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.RegAB.Triple
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.RegAB.Skew
import AnomalousScaling.Prelim.RegC.Representative
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.TwoLevel.A2.LocalizedDrift
import AnomalousScaling.TwoLevel.A2.SkewDrift
import AnomalousScaling.TwoLevel.ChainA.Cubes
/-! # The forcing from the omitted shells

Localized regularity treats the omitted shells as a small skew perturbation
and uses the count (B3) of the truncated field (`05-lower.tex:40`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency

/-- Conditions (T2) and (B3) give a forcing budget of order `γ^(1/4)`
for the actual solution restricted to a far window. -/
theorem qilowC_actual_forcing (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ Γ H C : ℝ, 0 < Γ ∧ 8 ≤ H ∧ 0 < C ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) {m l : ℤ} {z j J : Fin d → ℤ},
      j ∈ lowFarIndex l z J → LowTopSkew M ω m l z →
      LowBottomThree M ω ε₀ δcnt h CX l z J →
      let W := cube (latticePt l z) (l + 2)
      let x := latticePt (l - 5) j
      let V := cube x (l - 2)
      ∀ u : H1Function W, IsDivFormWeakSolutionOn (coeffField M.nu m ω) W u 0 →
      sizeDelta (sigmaBar M) (l - 3) (cube x (l - 3))
        (fun p ↦ (u p - volumeAverage V u) • bandForcing ω m (l + 2) p) ≤
          ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * cubeOscillation W (l + 2) u.toFun) := by
  obtain ⟨γ₀, hγ₀, t₀, H, Cr, ht₀, hH, hCr, Hreg⟩ := htriple
  obtain ⟨γd, hγd, Cd, hCd, Hdrift⟩ := exists_twoLevel_skew_drift d hc
  obtain ⟨_, _, Hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γe, hγe, Hdiff⟩ := Hdiff cstar hc
  let A : ℝ := 3 / 2 * cstar ^ (-(1 / 2 : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  let Γ := min γ₀ (min γd (min γe ((t₀ / A) ^ (8 / 3 : ℝ))))
  let D : ℝ := (3 : ℝ) ^ (3 * (1 + (d : ℝ) / 2))
  let C := Cd * (Cr * Real.exp CX * D)
  refine ⟨Γ, H, C, lt_min hγ₀.1 (lt_min hγd.1 (lt_min hγe.1 (by have := ht₀.1; positivity))),
    hH, by dsimp [C, D]; positivity, ?_⟩
  intro γ M hM hγ h hh ω m l z j J hj hT hB W x V u hu
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₀' := hγ.trans (min_le_left ..)
  have hγd' := (hγ.trans (min_le_right ..)).trans (min_le_left ..)
  have hγe' := ((hγ.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have hγt : γ ≤ (t₀ / A) ^ (8 / 3 : ℝ) :=
    ((hγ.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  have hγ1 : γ ≤ 1 := hγ₀'.trans (hγ₀.2.trans (by norm_num))
  let q := shellBand ω (l + 2) m
  let σ := sigmaBar M
  let Y := γ ^ (-(1 / 8 : ℝ))
  have hY : 0 < Y := Real.rpow_pos_of_pos hγp _
  have hx : x ∈ cube (latticePt l z) l := hj.1
  let X := rotCube (1 : Mat d) x (l - 2 + 1)
  have hX : X = cube x (l - 1) := by dsimp [X]; rw [compare_rotCube_one, show l - 2 + 1 = l - 1 by omega]
  have hXW : X ⊆ W := by
    intro p hp
    rw [hX] at hp
    have h₁ := mem_cube_iff_norm_sub_lt.1 hp
    have h₂ := mem_cube_iff_norm_sub_lt.1 hx
    have h₃ := norm_sub_le_norm_sub_add_norm_sub p x (latticePt l z)
    refine mem_cube_iff_norm_sub_lt.2 ?_
    have hle : (3 : ℝ) ^ (l - 1) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ three_ne_zero]
    norm_num
    linarith only [h₁, h₂, h₃, hle, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  have hVX : V ⊆ X := hX ▸ chainA_cube_subset x (by omega)
  have hqEq : q = fun y ↦ coeffField M.nu m ω y - coeffField M.nu (l + 2) ω y := by
    funext y
    rw [coeffField_eq_add_shellBand M.nu ω (l + 2) m y, add_sub_cancel_left]
  have hq (s : ℤ) : IsSkewW2Infty (cube x s) q := by
    rw [hqEq]
    exact Root.rootNear_isSkewW2Infty M.nu m (l + 2) ω (isBox_cube x s).isDomain.2.2
      (cube_isDomain x s).2.1
  have hpow (r : ℤ) : (3 : ℝ) ^ (γ * (r : ℝ)) * (3 : ℝ) ^ (-γ * (r : ℝ)) = 1 := by
    rw [← Real.rpow_add three_pos, neg_mul, add_neg_cancel, Real.rpow_zero]
  have hd : 1 ≤ (d : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Nat.pos_of_neZero d) (by norm_num)
  have hsizeW : skewSize 1 (l + 2) W q ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * Y) := by
    have hT' := hT
    unfold LowTopSkew lowSkewTop at hT'
    rw [hM.1] at hT'
    have hfac : 0 < (3 : ℝ) ^ (-γ * ((l + 2 : ℤ) : ℝ)) := Real.rpow_pos_of_pos three_pos _
    have hm : ENNReal.ofReal ((3 : ℝ) ^ (-γ * ((l + 2 : ℤ) : ℝ))) * skewSize 1 (l + 2) W q ≤
        ENNReal.ofReal Y :=
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hfac.le hd)) le_rfl).trans hT'
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hfac).ne' ENNReal.ofReal_ne_top).1
    rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm, hpow, one_mul]
    simpa only [mul_comm (skewSize 1 (l + 2) W q)] using hm
  have hσ : 0 < σ (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hsizeX : skewSize (σ (l + 2)) (l + 2) X q ≤ ENNReal.ofReal t₀ := by
    have h₁ := (regSkewSize_le_of_subset hσ one_pos hXW (le_rfl : l + 2 ≤ l + 2)).trans
      (mul_le_mul' le_rfl hsizeW)
    rw [sub_self, zpow_zero, mul_one, one_div, ← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ← mul_assoc] at h₁
    have h₂ := ((Hdiff γ M hM).2 hγe' (l + 2) (l + 2) le_rfl).2.2
    have h₃ : γ ^ (3 / 8 : ℝ) ≤ t₀ / A := by
      refine (Real.rpow_le_rpow hγp.le hγt (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul (by have := ht₀.1; positivity : 0 ≤ t₀ / A), show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num,
        Real.rpow_one]
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (A * Real.sqrt γ) * Y := mul_le_mul_of_nonneg_right h₂ hY.le
      _ = A * γ ^ (3 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_assoc]
        change A * (γ ^ (1 / 2 : ℝ) * γ ^ (-(1 / 8 : ℝ))) = _
        rw [← Real.rpow_add hγp]
        norm_num
      _ ≤ t₀ := (le_div_iff₀' hA).1 h₃
  have hsizeV : skewSize 1 (l - 2) V q ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * ((l - 2 : ℤ) : ℝ)) * Y) := by
    have h₁ := (regSkewSize_le_of_subset one_pos one_pos (hVX.trans hXW)
      (show l - 2 ≤ l + 2 by omega)).trans (mul_le_mul' le_rfl hsizeW)
    rw [div_self one_ne_zero, one_mul, ← ENNReal.ofReal_mul (zpow_nonneg three_pos.le _), ← mul_assoc,
      ← Real.rpow_intCast, ← Real.rpow_add three_pos] at h₁
    refine h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hY.le))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hγ1]
  let Z := {p : Vec d | ‖p - x‖ < 2 / 3 * (3 : ℝ) ^ (l - 2)}
  have hZ : {p : Vec d | ∀ i, |p i - x i| < 2 / 3 * (3 : ℝ) ^ (l - 2)} = Z := by
    ext p
    have hp : (0 : ℝ) < 2 / 3 * (3 : ℝ) ^ (l - 2) := by positivity
    simp only [Z, Set.mem_ofPred_eq, pi_norm_lt_iff hp, Pi.sub_apply, Real.norm_eq_abs]
  let v := u.restrict (rotCube_isDomain (one_mem _) x (l - 2 + 1)).1 hXW
  have hv := isDivFormWeakSolutionOn_restrict (rotCube_isDomain (one_mem _) x (l - 2 + 1)).1 hXW hu
  have hvc : IsDivFormWeakSolutionOn (fun p ↦ coeffField M.nu (l + 2) ω p + q p) X v 0 := by
    have he : (fun p ↦ coeffField M.nu (l + 2) ω p + q p) = coeffField M.nu m ω :=
      funext fun p ↦ (coeffField_eq_add_shellBand M.nu ω (l + 2) m p).symm
    exact he.symm ▸ hv
  have hqr : IsSkewW2Infty X q := hX.symm ▸ hq (l - 1)
  have hloc := (Hreg γ M hM hγ₀' h hh ∅ (by simp) (show l - 2 ≤ l + 2 by omega)
    1 (one_mem _) x Z subset_rfl ω q hqr (.inr hsizeX) 0 MemLp.zero v hvc 1 le_rfl).2
  let B := lowCount M ω ε₀ δcnt h l j
  have hBcap : B ≤ ENNReal.ofReal (|Real.log γ| / (8 * CX)) := by
    simpa only [hM.1] using hB j hj
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBcap
  have heq : badScaleCount M.nu σ ∅ 1 ω (l - 2) (l + 2) Z δcnt
      (regularityThreshold ∅ (l - 2) h ε₀) = B := by rw [← hZ]; rfl
  have hzero : sizeDelta σ (l - 2 + 1) (rotCube 1 x (l - 2 + 1)) (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (sizeDelta_smul σ (l - 2 + 1) (rotCube 1 x (l - 2 + 1)) 0 (0 : Vec d → Vec d))
  rw [show (fun k ↦ (Annealed.sigmaBar M k : ℝ)) = σ from rfl, heq] at hloc
  simp only [normalizedSize, hzero, ENNReal.ofReal_one,
    hBtop, ite_false, mul_zero, add_zero, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hloc
  obtain ⟨w, hw, hae, hholder, hbounded⟩ := hloc ENNReal.ofReal_ne_top
  have hA₀ : 0 ≤ cubeOscillation X (l - 2 + 1) u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hAn : 0 ≤ Real.exp (CX * (B.toReal + 1)) * cubeOscillation (rotCube 1 x (l - 2 + 1)) (l - 2 + 1) v.toFun :=
    mul_nonneg (Real.exp_nonneg _) hA₀
  simp only [ENNReal.toReal_ofReal hAn] at hholder hbounded
  obtain ⟨hw', hae', hholder', hbounded'⟩ := regularity_representative_on_topCube
    (one_mem _) x (l - 2) v.toFun w _ hw hae hholder hbounded
  let S := cube x (l - 3)
  have hSV : S ⊆ V := chainA_cube_subset x (by omega)
  have hCr₀ : 0 ≤ Cr := zero_le_one.trans hCr
  have hforce := Hdrift M hM hγd' 1 (one_mem _) x (l - 2) w hw'
    q ((compare_rotCube_one x (l - 2)).symm ▸ hq (l - 2))
    (mul_nonneg hCr₀ (mul_nonneg (Real.exp_nonneg _) hA₀))
    hY.le hholder' hbounded' ((compare_rotCube_one x (l - 2)).symm ▸ hsizeV)
    1 (one_mem _) x (l - 3) (by omega)
    (by simpa only [compare_rotCube_one] using hSV)
  simp only [compare_rotCube_one] at hforce
  have haeV : w =ᵐ[volume.restrict V] u.toFun := by
    change w =ᵐ[volume.restrict (cube x (l - 2))] v.toFun
    simpa only [compare_rotCube_one] using hae'
  have havg : volumeAverage V w = volumeAverage V u := by
    simp only [volumeAverage, integral_congr_ae haeV]
  have hfun : (fun p ↦ (w p - volumeAverage V w) • skewFieldDiv q p)
      =ᵐ[volume.restrict S] (fun p ↦ (u p - volumeAverage V u) • bandForcing ω m (l + 2) p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSV haeV] with p hp
    rw [havg, hp]
    rfl
  rw [← twoLevel_sizeDelta_congr_ae σ (l - 3) hfun]
  have hlog : Real.exp (CX * (B.toReal + 1)) ≤ Real.exp CX * Y := by
    have hX' := ENNReal.toReal_le_of_le_ofReal (by positivity) hBcap
    rw [abs_of_nonpos (Real.log_nonpos hγp.le hγ1)] at hX'
    rw [show Y = γ ^ (-(1 / 8 : ℝ)) from rfl, Real.rpow_def_of_pos hγp, ← Real.exp_add, Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left (add_le_add hX' le_rfl) (zero_le_one.trans hCX)).trans_eq ?_
    field_simp [show CX ≠ 0 by linarith only [hCX]]
    ring
  have hos := LocalStability.collar_cubeOscillation_le (hX ▸ hXW) u.memL2
  rw [show (1 + (d : ℝ) / 2) * (((l + 2 : ℤ) : ℝ) - ((l - 1 : ℤ) : ℝ)) =
    3 * (1 + (d : ℝ) / 2) by push_cast; ring] at hos
  have hCd₀ : 0 ≤ Cd := zero_le_one.trans hCd
  have hp : (3 : ℝ) ^ (-((7 / 8 - γ) * (((l - 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ)))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have hgap : (((l - 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ)) = 1 := by push_cast; ring
    rw [hgap, mul_one]
    linarith only [hγ₀', hγ₀.2]
  have hO : 0 ≤ cubeOscillation W (l + 2) u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  refine hforce.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hX] at hos
  rw [← show l - 2 + 1 = l - 1 by omega] at hos
  calc
    _ ≤ (Cd * Real.sqrt γ * Y * (Cr * (Real.exp CX * Y * (D * cubeOscillation W (l + 2) u.toFun)))) * 1 := by
      have h := mul_le_mul hlog hos hA₀ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hCr₀) (by positivity))
        hp (by positivity) (by positivity)
    _ = _ := by
      rw [mul_one, Real.sqrt_eq_rpow]
      have hYγ : γ ^ (1 / 2 : ℝ) * Y * Y = γ ^ (1 / 4 : ℝ) := by
        dsimp only [Y]
        rw [← Real.rpow_add hγp, ← Real.rpow_add hγp]
        norm_num
      rw [← hYγ]
      dsimp only [C]
      ring

end QuenchedIntermittency
