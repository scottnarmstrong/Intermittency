module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Two.Main
import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.LocalStability.Collar.LowOrder
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Collar.Inputs
import AnomalousScaling.LocalStability.Collar.Pointwise
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau

/-!
# The collar bounds

AZ Lemma `l.loc.collar` (`sections/12-local-stability.tex:417-453`), from Theorem
`t.two.level`(a). The window is `V = (I, z', L')` of the grandchild, the roots are `(v, L')` for
the children `v` of `V`, and the marked scales `T` contain `L'` and `L' - h`.

The variables are those of the source,
`R_F = C e^{C_X (𝒳 + 1)} (M(U_{L^♯}; F) + 𝔇)` with `M(U_{L^♯}; F)` replaced by its bound of
Step 2, so that `R_w`, `R_u` and `𝔇` do not depend on the slope `ξ`:
`R_w = C e^{C_X 𝒳} (Y₁ + 𝔇 + ∑_l Υ_l)` and `R_u = C e^{C_X 𝒳} (1 + h Y_osc + 𝔇)`.
Step 1 and the expansions are here; Steps 2 and 3 are `exists_collar_pointwise_le`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- **AZ Lemma `l.loc.collar`** (`12:417-423`), from Theorem `t.two.level`(a), at any constants
of Lemma `l.pre.regularity`. -/
theorem exists_loc_collar_of_regularity (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {ε₀ δcnt CX₀ : ℝ}
    (hε : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hδ : δcnt ∈ Set.Ioc 0 1) (hCXr : 1 ≤ CX₀)
    (hreg : Prelim.IsRegularityTriple d cstar ε₀ δcnt CX₀) :
    ∀ CX : ℝ, CX₀ ≤ CX → ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (j J0 Nstar : ℕ) (sf s₀ : ℝ), 1 ≤ j → j ≤ J0 → j + 2 ≤ Nstar → 0 < sf →
      sf ≤ (128 * (Nstar : ℝ))⁻¹ → 0 < s₀ → s₀ < min (1 / 32) (sf / 8) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ Ct : ℝ, Ct₀ ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
    ∀ (n L' L m : ℤ), n + 2 + h ≤ L' → L - L' = j * h → m - L = h →
    ∀ (hord : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
      (hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k),
      let V := rootWindow n L' i.1.2 hord.1 hz
    ∀ T : Finset ℤ, IsMarkedScales h T → L' ∈ T → L' - h ∈ T →
    ∃ Rw Ru 𝔇 : (ℤ → ShellField d) → ℝ≥0∞,
      AEMeasurable Rw M.P.toMeasure ∧ AEMeasurable Ru M.P.toMeasure ∧
      AEMeasurable 𝔇 M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        ∀ Q ∈ whitneyCubes (cube (latticePt n i.1.2) L') L',
          let U := cube (cubeCenter Q) (Q.scale + 4)
          let growth := ENNReal.ofReal ((3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16))
          ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoW M hord i ω ξ)) ≤
              Rw ω * ENNReal.ofReal (vecNorm ξ) * growth ∧
            ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoU M n m ω ξ)) ≤
              Ru ω * ENNReal.ofReal (vecNorm ξ) * growth ∧
            sizeDelta (sigmaBar M) (Q.scale + 4) U (twoG M n L m i.1.1 ω ξ) ≤
              𝔇 ω * ENNReal.ofReal (vecNorm ξ) *
                ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L - (Q.scale + 4) : ℤ) : ℝ))))) ∧
      ∀ y ∈ cellIndex d 0 h,
        let v := Weighted.childWindow h V y
        let X := HasLocExpansion (completedLaw M) (outsideSigma M v)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v L')
          (rootError M.nu M.gamma (sigmaBar M) v L' s₀ rs) CX (radiusProfile Ct p M.gamma rs)
          (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p))
        X Rw (ENNReal.ofReal (C * Real.sqrt (p * γ))) ∧ X Ru (ENNReal.ofReal C) ∧
          X 𝔇 (ENNReal.ofReal (C * Real.sqrt (p * γ))) := by
  obtain ⟨γp, h₀, Kw, ca, Kc, hγp, hKw, hca, hKc, HP⟩ :=
    exists_collar_pointwise_le d hd hcstar.1 hCXr hreg
  intro CX hCX Cδ hCδ cT hcT j J0 Nstar sf s₀ hj hjJ hjN hsf hsf' hs₀ hs₀'
  have hCX1 : 1 ≤ CX := hCXr.trans hCX
  have hs32 : s₀ ∈ Set.Ioc 0 (1 / 32) := ⟨hs₀, (hs₀'.trans_le (min_le_left _ _)).le⟩
  obtain ⟨Chom₀, _, Htwo⟩ := two_level_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨Et, HT⟩ := Htwo Chom₀ le_rfl Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX1
    (hreg.mono_CX hCX) J0 Nstar 32 sf s₀ le_rfl hsf hsf' hs₀ hs₀'
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Ex : ℝ := (1 + (d : ℝ) / 2) * j * Real.log 3 with hEx
  have hEx0 : 0 ≤ Ex := mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hlog.le
  refine ⟨max Et (max ((Nstar : ℝ) * CX) Ex), fun Estar N D hE h1 h2 hD ↦ ?_⟩
  obtain ⟨Ct₀, hCt₀, HT⟩ := HT Estar N D ((le_max_left _ _).trans hE) h1 h2 hD
  refine ⟨Ct₀, hCt₀, fun Ct hCt ↦ ?_⟩
  have hCt1 : 1 ≤ Ct := hCt₀.trans hCt
  obtain ⟨Ctl, ct, hCtl, hct, HT⟩ := HT Ct hCt
  obtain ⟨Ce, ce, hCe, hce, He⟩ :=
    exists_loc_window_error_of_one_le d hd hcstar hκ Nstar hs32 hcT hCt1
  have hNstar : 1 ≤ Nstar := by omega
  have hNX : (Nstar : ℝ) * CX ≤ Estar := (le_max_left _ _).trans ((le_max_right _ _).trans hE)
  have hExE : Ex ≤ Estar := (le_max_right _ _).trans ((le_max_right _ _).trans hE)
  have hN1 : 1 ≤ N := by
    have h3 := (le_max_right _ _).trans_lt h2
    have h4 : 0 ≤ Estar / Real.log 3 := div_nonneg (hEx0.trans hExE) hlog.le
    have h5 : (0 : ℝ) < N := by linarith only [h3, h4]
    exact_mod_cast h5
  have hND : N ≤ D := by omega
  obtain ⟨cn, hcn, HN⟩ := exists_collar_count_of_one_le d hd hcstar hκ hε hδ hCX1 Nstar hNstar hNX h1 h2
    hND hcT hCt1
  set Cth : ℝ := max (max 2 Ctl) (Ce * √(2 ^ 12 * N)) with hCth
  have hCth2 : 2 ≤ Cth := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨γr, hγr, -, HR⟩ := exists_threshold_rare (s₀ := s₀) (Estar := Estar) hκ.1 h1 h2
    (C := Cth) (one_le_two.trans hCth2)
  set KX : ℝ := 4 * Real.exp CX * (1 + 4 * Real.exp CX) with hKX
  set KW : ℝ := Kw * Real.exp CX * (Kc + Cδ) with hKW
  set KU : ℝ := Kw * Real.exp CX * Cδ with hKU
  have hKX0 : 0 ≤ KX := by positivity
  have hKW0 : 0 ≤ KW := mul_nonneg (mul_nonneg (zero_le_one.trans hKw) (Real.exp_nonneg _))
    (add_nonneg (zero_le_one.trans hKc) (zero_le_one.trans hCδ))
  have hKU0 : 0 ≤ KU := mul_nonneg (mul_nonneg (zero_le_one.trans hKw) (Real.exp_nonneg _))
    (zero_le_one.trans hCδ)
  have hCtl0 : 0 ≤ Ctl := zero_le_one.trans hCtl
  set C : ℝ := max Ctl (max (KW * (KX * (2 * Ctl + 1))) (KU * (KX * (1 + 2 * Ctl)))) with hC
  set c₀ : ℝ := min ct (min ce cn) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hct.1 (lt_min hce.1 hcn.1)
  refine ⟨C, c₀, hCtl.trans (le_max_left _ _), ⟨hc₀0, (min_le_left _ _).trans hct.2⟩,
    fun c hc ↦ ?_⟩
  have hcct : c ≤ ct := hc.2.trans (min_le_left _ _)
  have hcce : c ≤ ce := hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hccn : c ≤ cn := hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 : c ≤ 1 := hcct.trans hct.2
  obtain ⟨γt, hγt, HT⟩ := HT c ⟨hc.1, hcct⟩
  obtain ⟨γe, hγe, He⟩ := He c ⟨hc.1, hcce⟩
  obtain ⟨γn, hγn, HN⟩ := HN c ⟨hc.1, hccn⟩
  have hN0 : (0 : ℝ) < 2 ^ 13 * N := mul_pos (by norm_num) (by exact_mod_cast hN1)
  set c' : ℝ := min cn ce / (2 ^ 13 * N) with hc'
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨γa, hγa, -, Ha⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1
    (max (max 4 h₀) (max (j / ca) ((farOffset d : ℝ) + 3))) (a := 1 / 2) (by norm_num) (3 / 2)
    (c' := c') (div_pos (lt_min hcn.1 hce.1) hN0)
  obtain ⟨γb, hγb, -, Hb⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0 (a := 19 / 2)
    (by norm_num) 1 (c' := (j : ℝ)⁻¹) (inv_pos.2 hj0)
  obtain ⟨γo, hγo, Ho⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc.1
  set γ₀ : ℝ := min (min (min γt γe) (min γn γp)) (min (min γr γa) (min γb γo)) with hγ₀
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (lt_min hγt.1 hγe.1) (lt_min hγn.1 hγp))
    (lt_min (lt_min hγr hγa) (lt_min hγb hγo))
  have hγ₀t : γ₀ ≤ γt := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₀e : γ₀ ≤ γe := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₀n : γ₀ ≤ γn := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₀p : γ₀ ≤ γp := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ₀r : γ₀ ≤ γr := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₀a : γ₀ ≤ γa := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₀b : γ₀ ≤ γb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₀o : γ₀ ≤ γo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨γ₀, ⟨hγ₀0, hγ₀t.trans hγt.2⟩, ?_⟩
  intro γ p hr M hM hR h rs n L' L m hnL hLL hmL hord i hz V T hT hL'T hvT
  have hγM : M.gamma = γ := hM.1
  subst hγM
  have hrange : ∀ γ₁, γ₀ ≤ γ₁ → (M.gamma, p) ∈ pressureRange κ c γ₁ := fun γ₁ h₁ ↦
    ⟨hr.1, hr.2.1.trans h₁, hr.2.2⟩
  have hγ0 : 0 < M.gamma := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- The rare-event estimate only uses the larger order through its upper cap.
  have hrareRange : (M.gamma, max p 2) ∈ admissibleRange κ c γr :=
    ⟨hγ0, hr.2.1.trans hγ₀r, le_max_right _ _,
      max_le hr.2.2.2 (Ho M.gamma p hγ0 (hr.2.1.trans hγ₀o) hp).1⟩
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨hB, hthr⟩ := Ha M.gamma hγ0 (hr.2.1.trans hγ₀a) h hh
  have hthr' := (Hb M.gamma hγ0 (hr.2.1.trans hγ₀b) h hh).2
  have hh4 : (4 : ℝ) ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hhh₀ : h₀ ≤ (h : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hhca : (j : ℝ) / ca ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hhoff : (farOffset d : ℝ) + 3 ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hhR : (0 : ℝ) < h := by linarith only [hh4]
  have hoff : farOffset d + 3 ≤ (h : ℤ) := by exact_mod_cast hhoff
  have hoff0 : 0 < farOffset d := by
    have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (one_le_two.trans hd))
    have : (0 : ℤ) ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ :=
      Int.ceil_nonneg (Real.logb_nonneg (by norm_num) hsd)
    unfold farOffset
    omega
  -- `p γ h² ≤ γ^{1/2} h^{3/2} ≤ c'`
  have hpγh : p * M.gamma * (h : ℝ) ^ 2 ≤ c' := by
    refine le_trans ?_ hthr
    have hpc : p ≤ (M.gamma * h) ^ (-(1 / 2) : ℝ) := by
      have h3 : (blockLength κ M.gamma : ℝ) = (h : ℝ) := by exact_mod_cast hh.symm
      refine hr.2.2.2.trans ?_
      rw [h3]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ0.le hhR.le) _) hc1
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpc hγ0.le)
      (sq_nonneg _)).trans_eq ?_
    have e1 : M.gamma ^ (-(1 / 2) : ℝ) * M.gamma = M.gamma ^ (1 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one M.gamma]
      rw [← Real.rpow_add hγ0]
      norm_num
    have e2 : (h : ℝ) ^ (-(1 / 2) : ℝ) * (h : ℝ) ^ 2 = (h : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_add hhR]
      norm_num
    rw [Real.mul_rpow hγ0.le hhR.le, ← e1, ← e2]
    ring
  have hpγh' : p * M.gamma * (h : ℝ) ^ 2 * (2 ^ 13 * N) ≤ min cn ce :=
    (le_div_iff₀ hN0).1 hpγh
  have hX0 : 0 ≤ p * M.gamma * (h : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg hp0.le hγ0.le) (sq_nonneg _)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hcount : 4 * (2 ^ 11 * p) ≤ cn / (M.gamma * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ0 (pow_pos hhR 2))]
    have h3 := mul_le_mul_of_nonneg_left hN1R (mul_nonneg hX0 (by norm_num : (0 : ℝ) ≤ 2 ^ 13))
    have h4 := hpγh'.trans (min_le_left _ _)
    nlinarith only [h3, h4]
  have herrorder : 2 ^ 12 * N * p ≤ ce / (M.gamma * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ0 (pow_pos hhR 2))]
    have h3 := mul_nonneg hX0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 12)
      (zero_le_one.trans hN1R))
    have h4 := hpγh'.trans (min_le_right _ _)
    nlinarith only [h3, h4]
  have hXh : p * M.gamma * (h : ℝ) ^ 2 ≤ 1 := by
    have h3 : (1 : ℝ) ≤ 2 ^ 13 * N := one_le_mul_of_one_le_of_one_le (by norm_num) hN1R
    exact (le_mul_of_one_le_right hX0 h3).trans (hpγh'.trans ((min_le_left _ _).trans hcn.2))
  have hpγ : p * M.gamma ≤ 1 :=
    (le_mul_of_one_le_right (mul_nonneg hp0.le hγ0.le)
      (one_le_pow₀ (by linarith only [hh4]))).trans hXh
  set σ := √(p * M.gamma) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ1 : σ ≤ 1 := Real.sqrt_le_one.2 hpγ
  have hhσ : (h : ℝ) * σ ≤ 1 := by
    have h3 : (h : ℝ) * σ = √(p * M.gamma * (h : ℝ) ^ 2) := by
      rw [Real.sqrt_mul (mul_nonneg hp0.le hγ0.le), Real.sqrt_sq hhR.le, mul_comm]
    rw [h3]
    exact Real.sqrt_le_one.2 hXh
  have hjhγ : (j : ℝ) * h * M.gamma ^ 10 ≤ σ := by
    rw [Real.rpow_one] at hthr'
    have h3 : M.gamma ^ 10 = M.gamma ^ (19 / 2 : ℝ) * √M.gamma := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0, ← Real.rpow_natCast]
      norm_num
    have h4 : √M.gamma ≤ σ :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le (by linarith only [hp]))
    have h5 := mul_le_mul_of_nonneg_left hthr' hj0.le
    rw [mul_inv_cancel₀ hj0.ne'] at h5
    have h6 : (j : ℝ) * h * M.gamma ^ 10 = (j * (M.gamma ^ (19 / 2 : ℝ) * h)) * √M.gamma := by
      rw [h3]
      ring
    rw [h6]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) h5).trans h4
  -- the scales
  have hjh : (h : ℤ) ≤ (j : ℤ) * h :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hj)
  have hJh : (j : ℤ) * h ≤ (J0 : ℤ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) (Int.natCast_nonneg _)
  have hNh : ((j : ℤ) + 2) * h ≤ (Nstar : ℤ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (Int.natCast_nonneg _)
  rw [add_mul] at hNh
  have hhJ : (h : ℤ) ≤ (J0 : ℤ) * h := hjh.trans hJh
  have hs : IsTwoScales n h J0 Nstar h L' L m :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inr rfl, by omega, by omega⟩
  set l₀ := farScale d L' with hl₀
  have hl₀' : l₀ = L' + farOffset d := rfl
  set z := latticePt n i.1.1 with hzdef
  set z' := latticePt n i.1.2 with hz'def
  -- Step 1: the variables of Theorem `t.two.level`(a) at the roots `(v, L')`
  set qs : ℝ := 16 * ((D : ℝ) + 3) with hqs
  have hD12 : (2 : ℝ) ^ 12 ≤ D := by
    have h3 : 2 ^ 12 ≤ D := by omega
    exact_mod_cast h3
  have hqs16 : 2 ^ 16 ≤ qs := by
    rw [hqs]
    linarith only [hD12]
  have hqsp : ∀ a : ℝ, a ≤ 2 ^ 16 → ENNReal.ofReal (a * p) ≤ ENNReal.ofReal (qs * p) :=
    fun a ha ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha.trans hqs16) hp0.le)
  have : Finite (cellIndex d 0 h) := (finite_cellIndex d 0 h).to_subtype
  have : Nonempty (cellIndex d 0 h) := ⟨⟨0, by
    change ((3 : ℝ) ^ (0 : ℤ) • fun k : Fin d ↦ (((0 : Fin d → ℤ) k : ℤ) : ℝ)) ∈
      openCubeSet (originCube d h)
    rw [mem_openCubeSet_originCube_iff]
    intro k
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (h : ℤ) / 2 := div_pos (zpow_pos three_pos _) two_pos
    simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_zero]
    exact ⟨by linarith only [h3], by linarith only [h3]⟩⟩⟩
  let child : cellIndex d 0 h → Window d := fun y ↦ Weighted.childWindow h V y.1
  let X : cellIndex d 0 h → ℕ → ℕ → ℝ≥0∞ → ((ℤ → ShellField d) → ℝ≥0∞) → ℝ≥0∞ → Prop :=
    fun y deg rate q Y B ↦ HasLocExpansion (completedLaw M) (outsideSigma M (child y))
      (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (child y) L')
      (rootError M.nu M.gamma (sigmaBar M) (child y) L' s₀ rs) CX (radiusProfile Ct p M.gamma rs)
      deg rate q Y B
  have hroot : ∀ y, IsRoot h Nstar (child y) L' T := fun y ↦ by
    have h3 : (h : ℤ) ≤ (Nstar : ℤ) * h :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hNstar)
    exact ⟨show L' - h ≤ L' by omega, show L' ≤ L' - h + (Nstar : ℤ) * h by omega, hvT, hT⟩
  have hinput : ∀ y : cellIndex d 0 h, ∃ Y₁ Dv Yo : (ℤ → ShellField d) → ℝ≥0∞,
      (AEMeasurable Y₁ M.P.toMeasure ∧ AEMeasurable Dv M.P.toMeasure ∧
        AEMeasurable Yo M.P.toMeasure) ∧
      (X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Y₁ (ENNReal.ofReal (Ctl * σ)) ∧
        X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Dv (ENNReal.ofReal (Ctl * σ)) ∧
        X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Yo (ENNReal.ofReal (Ctl * σ))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ L (cube z L) (twoW M hord i ω ξ)
            (twoG M n L m i.1.1 ω ξ) ≤ Y₁ ω * ENNReal.ofReal (vecNorm ξ) ∧
          (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ cube z L →
            sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
              Dv ω * ENNReal.ofReal (vecNorm ξ) *
                ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) ∧
          ∀ l : ℤ, L' - h < l → l < m →
            ENNReal.ofReal (cubeOscillation (cube z' l) l
                fun x ↦ twoU M n m ω ξ x - vecDot ξ x) ≤
              (h : ℝ≥0∞) * Yo ω * ENNReal.ofReal (vecNorm ξ) := fun y ↦ by
    obtain ⟨hv, hcentre, -⟩ := collar_root_facts hnL i.1.2 y.1 y.2
    obtain ⟨Y₁, Dv, Y0, Yo, hY₁, hDv, -, hYo, hae⟩ :=
      ((HT M.gamma p hγ0 (hr.2.1.trans hγ₀t) hp hr.2.2.2 M hM hR n h L' L m hs i).2 _ hv).1.1
    have hwin : configWindow hs i _ hv = child y := by
      unfold configWindow rootWindow child Weighted.childWindow
      congr 1
    have hspec := isSpecifiedCutoff_grandchild hs i.2 hv
    have hat : ∀ (a : ℕ), a ≤ 32 → ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (b : ℝ),
        IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D a hs i _ hv Y
          (fun q ↦ if ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (2 ^ 14 * N * qs * p)
            then ENNReal.ofReal b else ⊤) →
        AEMeasurable Y M.P.toMeasure ∧
          X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Y (ENNReal.ofReal b) := fun a ha Y b hY ↦ by
      have h3 := hY L' T (hwin ▸ hroot y) (Or.inl hspec)
      refine ⟨h3.1, ?_⟩
      have h4 := collar_hasLocExpansion_of_admissible h3 ha (ENNReal.ofReal (qs * p))
      have hin : ENNReal.ofReal (qs * p) ≤ ENNReal.ofReal (2 ^ 14 * N * qs * p) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp0.le)
        exact le_mul_of_one_le_left (le_trans (by norm_num) hqs16)
          (one_le_mul_of_one_le_of_one_le (by norm_num) hN1R)
      rw [ite_eq_left ⟨le_rfl, hin⟩, hwin] at h4
      exact h4
    obtain ⟨hm1, hx1⟩ := hat _ (by norm_num) Y₁ _ hY₁.1
    obtain ⟨hm2, hx2⟩ := hat _ (by norm_num) Dv _ hDv.1
    obtain ⟨hm3, hx3⟩ := hat _ (by norm_num) Yo _ hYo
    exact ⟨Y₁, Dv, Yo, ⟨hm1, hm2, hm3⟩, ⟨hx1, hx2, hx3⟩,
      hae.mono fun ω h3 ξ ↦ ⟨(h3 ξ).1, (h3 ξ).2.1, (h3 ξ).2.2.1⟩⟩
  choose Y₁ Dv Yo hmeas hexp hae using hinput
  -- the minima over the children
  set Y1m : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ⨅ y, Y₁ y ω with hY1m
  set Dm : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ⨅ y, Dv y ω with hDm
  set Yom : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ⨅ y, Yo y ω with hYom
  have hY1meas : AEMeasurable Y1m M.P.toMeasure := AEMeasurable.iInf fun y ↦ (hmeas y).1
  have hDmeas : AEMeasurable Dm M.P.toMeasure := AEMeasurable.iInf fun y ↦ (hmeas y).2.1
  have hYomeas : AEMeasurable Yom M.P.toMeasure := AEMeasurable.iInf fun y ↦ (hmeas y).2.2
  -- the errors, the count and the rare events
  set e : ℤ → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun l ω ↦ ENNReal.ofReal (cubeError M (1 / 32) z' l L ω) with he
  set t : ℝ := ca / (j * h) with ht
  have ht0 : 0 < t := div_pos hca (mul_pos hj0 hhR)
  set Z : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Ex * h)) with hZ
  set Υ : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun l ω ↦
    ENNReal.ofReal (Real.exp (Ex * h) * (t ^ N)⁻¹) * (Y1m ω * e l ω ^ N) with hΥ
  set Xc : (ℤ → ShellField d) → ℝ≥0∞ :=
    rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L with hXc
  set I := Finset.Icc l₀ (L - 1) with hI
  set S : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ Y1m ω + Dm ω + ∑ l ∈ I, Υ l ω with hS
  set Rw : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal KW * (Xc ω * S ω) with hRw
  set Ru : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal KU * (Xc ω * (1 + (h : ℝ≥0∞) * Yom ω + Dm ω)) with hRu
  have hσbar : ∀ l, 0 < sigmaBar M l := fun l ↦
    M.nu_pos.trans_le (Algsuperdiff.Section3.Provider.Base.annealedPlateau M l).1
  have hXcm : AEMeasurable Xc M.P.toMeasure := by
    have h3 := measurable_windowCount M M.nu_pos hσbar δcnt ε₀ h T V (show L' ≤ L from hord.2.1)
    have h4 : Measurable (countExponential CX) := by
      unfold countExponential
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (ENNReal.measurable_toReal.const_mul CX)))
    exact NullMeasurable.aemeasurable
      ((h4.comp h3).mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  have hIL : ∀ l ∈ I, l₀ ≤ l ∧ l ≤ L - 1 := fun l hl ↦ Finset.mem_Icc.1 hl
  have heM : ∀ l ∈ I, Measurable (e l) := fun l hl ↦ by
    have h3 := (hIL l hl).2
    exact (two_window_cubeError_measurable M (by norm_num : (0 : ℝ) < 1 / 32) z' l L
      (by omega)).ennreal_ofReal
  have hΥm : ∀ l ∈ I, AEMeasurable (Υ l) M.P.toMeasure := fun l hl ↦
    (hY1meas.mul ((heM l hl).aemeasurable.pow_const N)).const_mul _
  have hSm : AEMeasurable S M.P.toMeasure :=
    (hY1meas.add hDmeas).add (Finset.aemeasurable_fun_sum I hΥm)
  have hRwm : AEMeasurable Rw M.P.toMeasure := (hXcm.mul hSm).const_mul _
  have hRum : AEMeasurable Ru M.P.toMeasure :=
    (hXcm.mul ((aemeasurable_const.add (hYomeas.const_mul _)).add hDmeas)).const_mul _
  have h2_11 : 2 * ENNReal.ofReal (2 ^ 10 * p) = ENNReal.ofReal (2 ^ 11 * p) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have hq10 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 10 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hq11 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 11 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hout : ∀ y, outsideSigma M (child y) ≤ completedSigma M := fun y ↦
    outsideSigma_le_completedSigma M _
  have hmin : ∀ y, X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Y1m (ENNReal.ofReal (Ctl * σ)) ∧
      X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Dm (ENNReal.ofReal (Ctl * σ)) ∧
      X y (D / 16) 2 (ENNReal.ofReal (qs * p)) Yom (ENNReal.ofReal (Ctl * σ)) := fun y ↦
    ⟨(hexp y).1.mono (ae_of_all _ fun ω ↦ iInf_le (fun y ↦ Y₁ y ω) y) le_rfl le_rfl le_rfl le_rfl,
      (hexp y).2.1.mono (ae_of_all _ fun ω ↦ iInf_le (fun y ↦ Dv y ω) y) le_rfl le_rfl le_rfl
        le_rfl,
      (hexp y).2.2.mono (ae_of_all _ fun ω ↦ iInf_le (fun y ↦ Yo y ω) y) le_rfl le_rfl le_rfl
        le_rfl⟩
  have hrare : ∀ y, ∀ l ∈ I, (∀ ω, ENNReal.ofReal t < e l ω → Z * Y1m ω ≤ Υ l ω) ∧
      X y (3 * N + D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) (Υ l)
        (ENNReal.ofReal (M.gamma ^ 10)) := fun y l hl ↦ by
    obtain ⟨hl1, hl2⟩ := hIL l hl
    have hx : ∃ w : Fin d → ℤ, z' = (3 : ℝ) ^ ((child y).scale - 2) • fun a ↦ (w a : ℝ) := by
      have hsc : (child y).scale = L' - h := rfl
      have h3 : ∀ k, (3 : ℤ) ^ (L' - h - 2 - n).toNat ∣ i.1.2 k := fun k ↦
        (pow_dvd_pow 3 (by omega)).trans (hz k)
      choose w hw using h3
      refine ⟨w, funext fun k ↦ ?_⟩
      have h4 : (3 : ℝ) ^ n * (3 : ℝ) ^ (L' - h - 2 - n).toNat = (3 : ℝ) ^ (L' - h - 2) := by
        rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ), Int.toNat_of_nonneg (by omega)]
        congr 1
        ring
      rw [hsc]
      simp only [hz'def, latticePt, Pi.smul_apply, smul_eq_mul, hw k]
      push_cast
      rw [← mul_assoc, h4]
    have hsc : (child y).scale = L' - h := rfl
    obtain ⟨ι, hι, Ee, hEe, hEn⟩ := He (hrange γe hγ₀e) M hM hR (child y) rfl L' T (hroot y) z' l
      L hx (by omega) (by change l ≤ L' - h + (Nstar : ℤ) * h + 10; omega) (by omega) (1 / 32)
      ⟨hs32.2, by norm_num⟩ CX δcnt ε₀
    obtain ⟨ιY, hιY, EY, hEY, hEYn⟩ := (hmin y).1
    have hZle : ∀ _ω : ℤ → ShellField d, Z ≤ ENNReal.ofReal (Real.exp (Ex * h)) :=
      fun _ ↦ le_rfl
    obtain ⟨hpt, E', hE', hEn'⟩ := HR c M.gamma (max p 2) hc1 hrareRange h hh
      (μ := completedLaw M) (hout y) Ee EY (fun a ↦ (hEe a).1) hEY Ex t hEx0 hExE ht0 hZle
    refine ⟨fun ω hlt ↦ ?_, _, inferInstance, E', fun a ↦ ?_, ?_⟩
    · have h3 := hpt Set.univ ω
      rwa [Set.indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal t < e l ω} ∩ Set.univ from
        ⟨hlt, Set.mem_univ _⟩)] at h3
    · obtain ⟨a1, a2, a3⟩ := hE' a
      exact ⟨by omega, a2, a3⟩
    refine hEn' CX _ _ hq11 ENNReal.ofReal_ne_top ?_ (Or.inl ⟨?_, ?_⟩)
    · have h2q : 2 * ENNReal.ofReal (2 ^ 11 * p) = ENNReal.ofReal (2 ^ 12 * p) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        ring
      rw [h2q]
      refine (EY.norm_mono CX _ (hqsp _ (by norm_num))).trans (hEYn.trans
        (ENNReal.ofReal_le_ofReal ?_))
      exact (mul_le_of_le_one_right hCtl0 hσ1).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have h2q : 2 * (N : ℝ≥0∞) * ENNReal.ofReal (2 ^ 11 * p) =
          ENNReal.ofReal (2 ^ 12 * N * p) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [h2q]
      have h3 : (1 : ℝ) ≤ 2 ^ 12 * N := one_le_mul_of_one_le_of_one_le (by norm_num) hN1R
      have h4 := hEn (2 ^ 12 * N * p) ⟨(show (2 : ℝ) ≤ 2 ^ 12 * N by linarith only [hN1R]).trans
        (le_mul_of_one_le_right (zero_le_one.trans h3) hp),
        herrorder⟩
      rw [max_eq_right (le_mul_of_one_le_left hp0.le h3)] at h4
      refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc (2 ^ 12 * (N : ℝ)), Real.sqrt_mul (zero_le_one.trans h3), ← mul_assoc]
      exact mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (le_max_left p 2) hγ0.le)) hσ0
        (zero_le_two.trans hCth2)
    · have h3 : (h : ℝ) ^ (-Cth) ≤ (h : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hh4]) (neg_le_neg hCth2)
      refine h3.trans ?_
      rw [Real.rpow_neg hhR.le, Real.rpow_two, ht, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos hhR 2) (mul_pos hj0 hhR), one_mul]
      have h4 := (div_le_iff₀ hca).1 hhca
      exact (mul_le_mul_of_nonneg_right h4 hhR.le).trans_eq (by ring)
  -- the expansions
  have hexpand : ∀ y, X y (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p)) Rw
        (ENNReal.ofReal (C * σ)) ∧
      X y (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p)) Ru (ENNReal.ofReal C) ∧
      X y (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p)) Dm (ENNReal.ofReal (C * σ)) := fun y ↦ by
    have h11 : ENNReal.ofReal (2 ^ 11 * p) ≤ ENNReal.ofReal (qs * p) := hqsp _ (by norm_num)
    have hq110 : ENNReal.ofReal (2 ^ 11 * p) ≠ 0 := (zero_lt_one.trans_le hq11).ne'
    obtain ⟨hv, hcentre, hmem⟩ := collar_root_facts hnL i.1.2 y.1 y.2
    have hcX : X y N 1 (ENNReal.ofReal (2 ^ 11 * p)) Xc (ENNReal.ofReal KX) :=
      HN M.gamma p (hrange γn hγ₀n) M hM hR h hh T hT V (child y) rfl hL'T hvT hmem rfl L
        hord.2.1 (2 ^ 11 * p) (by linarith only [hp]) hcount
    have hY1' : X y (3 * N + D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) Y1m
        (ENNReal.ofReal (Ctl * σ)) :=
      (hmin y).1.mono (ae_of_all _ fun _ ↦ le_rfl) (by omega) le_rfl h11 le_rfl
    have hD' : X y (3 * N + D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) Dm (ENNReal.ofReal (Ctl * σ)) :=
      (hmin y).2.1.mono (ae_of_all _ fun _ ↦ le_rfl) (by omega) le_rfl h11 le_rfl
    have hsum : X y (3 * N + D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) (fun ω ↦ ∑ l ∈ I, Υ l ω)
        (ENNReal.ofReal σ) := by
      refine (HasLocExpansion.sum I hq110 fun l hl ↦ (hrare y l hl).2).mono
        (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl le_rfl ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hjhγ)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ0.le _)
      have hcard : I.card ≤ j * h := by
        have h3 : (I.card : ℤ) ≤ (j : ℤ) * h := by
          rw [hI, Int.card_Icc]
          omega
        exact_mod_cast h3
      exact_mod_cast hcard
    have hS' : X y (3 * N + D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) S
        (ENNReal.ofReal ((2 * Ctl + 1) * σ)) := by
      refine ((hY1'.add hD').add hsum).mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl le_rfl
        (le_of_eq ?_)
      have h3 : 0 ≤ Ctl * σ := mul_nonneg hCtl0 hσ0
      rw [← ENNReal.ofReal_add h3 h3, ← ENNReal.ofReal_add (add_nonneg h3 h3) hσ0]
      congr 1
      ring
    have hone : X y (D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p)) (fun _ ↦ 1) 1 :=
      (HasLocExpansion.const 1 hq110).mono (ae_of_all _ fun _ ↦ le_rfl) (Nat.zero_le _)
        (Nat.zero_le _) le_rfl le_rfl
    have hSu : X y (D / 16) 2 (ENNReal.ofReal (2 ^ 11 * p))
        (fun ω ↦ 1 + (h : ℝ≥0∞) * Yom ω + Dm ω) (ENNReal.ofReal (1 + 2 * Ctl)) := by
      refine ((hone.add (((hmin y).2.2.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl h11
        le_rfl).const_mul (hout y) (h : ℝ≥0∞))).add ((hmin y).2.1.mono (ae_of_all _ fun _ ↦ le_rfl)
        le_rfl le_rfl h11 le_rfl)).mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl le_rfl ?_
      have h3 : 0 ≤ Ctl * σ := mul_nonneg hCtl0 hσ0
      have h4 : 0 ≤ (h : ℝ) * (Ctl * σ) := mul_nonneg hhR.le h3
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one h4, ← ENNReal.ofReal_add (add_nonneg zero_le_one h4) h3]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (h : ℝ) * (Ctl * σ) ≤ Ctl := by
        rw [mul_left_comm]
        exact mul_le_of_le_one_right hCtl0 hhσ
      have h6 := mul_le_of_le_one_right hCtl0 hσ1
      linarith only [h5, h6]
    refine ⟨?_, ?_, ?_⟩
    · have h3 := (HasLocExpansion.mul (hout y) hq10 ENNReal.ofReal_ne_top (h2_11.symm ▸ hcX)
        (h2_11.symm ▸ hS')).const_mul (hout y) (ENNReal.ofReal KW)
      refine h3.mono (ae_of_all _ fun _ ↦ le_rfl) (by omega) le_rfl le_rfl ?_
      rw [← ENNReal.ofReal_mul hKX0, ← ENNReal.ofReal_mul hKW0]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := KW * (KX * (2 * Ctl + 1)) * σ)
        (by ring) (mul_le_mul_of_nonneg_right ?_ hσ0))
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have h3 := (HasLocExpansion.mul (hout y) hq10 ENNReal.ofReal_ne_top (h2_11.symm ▸ hcX)
        (h2_11.symm ▸ hSu)).const_mul (hout y) (ENNReal.ofReal KU)
      refine h3.mono (ae_of_all _ fun _ ↦ le_rfl) (by omega) le_rfl le_rfl ?_
      rw [← ENNReal.ofReal_mul hKX0, ← ENNReal.ofReal_mul hKU0]
      exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
    · refine (hmin y).2.1.mono (ae_of_all _ fun _ ↦ le_rfl) (by omega) (by omega)
        (hqsp _ (by norm_num)) (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ0
  refine ⟨Rw, Ru, Dm, hRwm, hRum, hDmeas, ?_, fun y hy ↦ hexpand ⟨y, hy⟩⟩
  -- Steps 2 and 3
  filter_upwards [ae_all_iff.2 hae] with ω hω ξ Q hQ U growth
  obtain ⟨y1, hy1⟩ := exists_eq_ciInf_of_finite (f := fun y ↦ Y₁ y ω)
  obtain ⟨y2, hy2⟩ := exists_eq_ciInf_of_finite (f := fun y ↦ Dv y ω)
  obtain ⟨y3, hy3⟩ := exists_eq_ciInf_of_finite (f := fun y ↦ Yo y ω)
  have hlen : ((L - l₀ : ℤ) : ℝ) ≤ (j : ℝ) * h := by
    have h3 : L - l₀ ≤ (j : ℤ) * h := by omega
    exact_mod_cast h3
  have htca : t * ((L - l₀ : ℤ) : ℝ) ≤ ca := by
    refine (mul_le_mul_of_nonneg_left hlen ht0.le).trans_eq ?_
    rw [ht, div_mul_cancel₀ _ (mul_pos hj0 hhR).ne']
  have hZ3 : ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L - l₀ : ℤ) : ℝ))) ≤ Z := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos three_pos]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left hlen
      (mul_nonneg hlog.le (by positivity : (0 : ℝ) ≤ 1 + (d : ℝ) / 2))
    rw [hEx]
    exact (le_of_eq (by ring)).trans (h5.trans_eq (by ring))
  refine HP M.gamma M hM (hr.2.1.trans hγ₀p) h hhh₀ T hT CX hCX Cδ hCδ hord i (by omega) V rfl rfl
    rfl ω ξ (Y1m ω) (Dm ω) ((h : ℝ≥0∞) * Yom ω) (fun l ↦ Υ l ω) t htca ?_ ?_ ?_ ?_ Q hQ
  · have h3 := (hω y1 ξ).1
    rwa [hy1] at h3
  · intro x l hl hsub
    have h3 := (hω y2 ξ).2.1 x l hl hsub
    rwa [hy2] at h3
  · have h3 := (hω y3 ξ).2.2 l₀ (by omega) (by omega)
    rwa [hy3] at h3
  · intro l hl hlt
    exact (mul_le_mul' hZ3 le_rfl).trans ((hrare y1 l hl).1 ω
      ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans hlt)).2 hlt))

/-- Collar bounds in the original range. -/
theorem exists_loc_collar_of_if (htwo : Interfaces.TwoLevelAStmt) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
      κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ ε₀ δcnt CX₀ : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX₀ ∧
    ∀ CX : ℝ, CX₀ ≤ CX → ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (j J0 Nstar : ℕ) (sf s₀ : ℝ), 1 ≤ j → j ≤ J0 → j + 2 ≤ Nstar → 0 < sf →
      sf ≤ (128 * (Nstar : ℝ))⁻¹ → 0 < s₀ → s₀ < min (1 / 32) (sf / 8) →
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ Ct : ℝ, Ct₀ ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
    ∀ (n L' L m : ℤ), n + 2 + h ≤ L' → L - L' = j * h → m - L = h →
    ∀ (hord : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
      (hz : ∀ k, (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.2 k),
      let V := rootWindow n L' i.1.2 hord.1 hz
    ∀ T : Finset ℤ, IsMarkedScales h T → L' ∈ T → L' - h ∈ T →
    ∃ Rw Ru 𝔇 : (ℤ → ShellField d) → ℝ≥0∞,
      AEMeasurable Rw M.P.toMeasure ∧ AEMeasurable Ru M.P.toMeasure ∧
      AEMeasurable 𝔇 M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        ∀ Q ∈ whitneyCubes (cube (latticePt n i.1.2) L') L',
          let U := cube (cubeCenter Q) (Q.scale + 4)
          let growth := ENNReal.ofReal ((3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16))
          ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoW M hord i ω ξ)) ≤
              Rw ω * ENNReal.ofReal (vecNorm ξ) * growth ∧
            ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoU M n m ω ξ)) ≤
              Ru ω * ENNReal.ofReal (vecNorm ξ) * growth ∧
            sizeDelta (sigmaBar M) (Q.scale + 4) U (twoG M n L m i.1.1 ω ξ) ≤
              𝔇 ω * ENNReal.ofReal (vecNorm ξ) *
                ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L - (Q.scale + 4) : ℤ) : ℝ))))) ∧
      ∀ y ∈ cellIndex d 0 h,
        let v := Weighted.childWindow h V y
        let X := HasLocExpansion (completedLaw M) (outsideSigma M v)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v L')
          (rootError M.nu M.gamma (sigmaBar M) v L' s₀ rs) CX (radiusProfile Ct p M.gamma rs)
          (4 * N + D / 16) 3 (ENNReal.ofReal (2 ^ 10 * p))
        X Rw (ENNReal.ofReal (C * Real.sqrt (p * γ))) ∧ X Ru (ENNReal.ofReal C) ∧
          X 𝔇 (ENNReal.ofReal (C * Real.sqrt (p * γ))) := by
  have _ := htwo
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨ε₀, δcnt, CX₀, hε, hδ, hCX₀, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  have H := exists_loc_collar_of_regularity d hd cstar κ hcstar hκ hε hδ hCX₀ hreg
  refine ⟨ε₀, δcnt, CX₀, hε, hδ, hCX₀, fun CX hCX Cδ hCδ cT hcT j J0 Nstar sf s₀
    hj hjJ hjN hsf hsf' hs₀ hs₀' ↦ ?_⟩
  obtain ⟨E₀, H⟩ := H CX hCX Cδ hCδ cT hcT j J0 Nstar sf s₀ hj hjJ hjN hsf hsf' hs₀ hs₀'
  refine ⟨E₀, fun Estar N D hE h1 h2 hD ↦ ?_⟩
  obtain ⟨Ct₀, hCt₀, H⟩ := H Estar N D hE h1 h2 hD
  refine ⟨Ct₀, hCt₀, fun Ct hCt ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun γ p hr ↦ H γ p (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end AnomalousScaling.LocalStability
