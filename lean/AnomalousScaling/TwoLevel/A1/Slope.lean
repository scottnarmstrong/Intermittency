module

public import AnomalousScaling.TwoLevel.A1.ParentFit
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Interfaces.ChainDefs
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.TwoLevel.A1.ChainRoot
public import AnomalousScaling.TwoLevel.A1.ChainGeometry
public import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.A1.ChainRange
import AnomalousScaling.TwoLevel.A1.WindowFit
import AnomalousScaling.TwoLevel.A1.FreshFit
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.WindowCD.Window
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-!
# The slope comparison in the first two-level estimate

AZ 09:399–434. The fresh fit is estimated at both cubes. The
nonlinear correction uses the smaller of the two chain majorants.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Interfaces AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem parentChain_window_parameters {κ s₀ : ℝ} (hs₀ : 0 < s₀) (Ew : ℝ) :
    ∃ Nw : ℕ, Ew + max 1 (20 * Real.log 3 / κ) < Nw * s₀ * Real.log 3 ∧
      max (Ew * κ / Real.log 3 + 20) (Ew / Real.log 3 + 2) < (Nw : ℝ) / 4 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨Nw, hNw⟩ := exists_nat_gt
    (max ((Ew + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
      (4 * max (Ew * κ / Real.log 3 + 20) (Ew / Real.log 3 + 2)))
  refine ⟨Nw, ?_, ?_⟩
  · rw [mul_assoc, ← div_lt_iff₀ (mul_pos hs₀ hlog)]
    exact (le_max_left _ _).trans_lt hNw
  · exact (lt_div_iff₀ (by norm_num)).2
      ((mul_comm _ _).le.trans_lt ((le_max_right _ _).trans_lt hNw))

private theorem parentChain_measurable_at_scale [NeZero d] (M : ABKModel d)
    {CX δcnt ε₀ s₀ rs Ct p : ℝ} {h Nstar Dw : ℕ} {a : ℤ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (hY : IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p Dw a Y B) :
    AEMeasurable Y M.P.toMeasure := by
  let V : Window d := ⟨1, 0, a, ⟨0, (twoLevel_latticePt_zero _).symm⟩⟩
  have hV : IsRoot h Nstar V a {a} := by
    refine ⟨le_rfl, le_add_of_nonneg_right (by positivity), Finset.mem_singleton_self _, ?_⟩
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm)).elim
  exact (hY V rfl rfl a {a} hV).1

private theorem parentChain_ratio_le {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (J₀ : ℕ) {A γ₀ : ℝ} (hγ : 0 < γ) (hγ₀ : γ ≤ γ₀)
    (hRatio : ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (l : ℤ) (g : ℕ), γ * (g : ℝ) ≤ J₀ → ∀ k ∈ Finset.Ioc (l - g) l,
        (3 : ℝ) ^ (γ * (k : ℝ)) ≤ sigmaBar M (l - g) * (A * Real.sqrt γ))
    {L m : ℤ} (hLm : L ≤ m) (hspan : γ * ((m - L : ℤ) : ℝ) ≤ J₀)
    (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
    (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ A * Real.sqrt γ := by
  let g := (m - L).toNat
  have hg : (g : ℤ) = m - L := Int.toNat_of_nonneg (by omega)
  have he : m - (g : ℤ) = L := by omega
  have ht : (g : ℝ) = ((m - L : ℤ) : ℝ) := by exact_mod_cast hg
  have hk' : k ∈ Finset.Ioc (m - g) m := by rwa [he]
  have hb : γ * (g : ℝ) ≤ J₀ := by rwa [ht]
  have hu := hRatio γ hγ hγ₀ M hM m g hb k hk'
  rw [← hM.1, he] at hu
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  exact (mul_le_mul_of_nonneg_left hu (inv_nonneg.2 hσ.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, hM.1])

/-- Step 1 of Theorem 9 (a), uniformly in the configuration and the
unit direction. The admissibility norm bound holds throughout the
requested range of orders. -/
theorem exists_twoLevel_slope (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {cT ε₀ δcnt CX : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX) (J₀ Nstar aStar : ℕ) (hN : 1 ≤ Nstar)
    {s s₀ : ℝ} (hs : 0 < s) (hsN : s ≤ (128 * (Nstar : ℝ))⁻¹)
    (hs₀ : 0 < s₀) (hs₀s : s₀ < min (1 / 32) (s / 8)) :
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ {Ct Q : ℝ}, Ct₀ ≤ Ct → 1 ≤ Q →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
      ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hc : IsTwoScales n h J₀ Nstar h3 L' L m)
        (i : pairIndex d n L' L m) (v : Fin d → ℤ)
        (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)),
      let x := latticePt n (0 : Fin d → ℤ)
      let y := latticePt n i.1.1
      let W := cube y L
      let hW : W ⊆ cube x m :=
        (chainA_cube_subset y (by have := hc.2.1; omega)).trans
          (parentChain_config_geometry hc.order i (c' := L) le_rfl).2.2.1
      ∃ (G : (ℤ → ShellField d) → ℝ) (Y : (ℤ → ShellField d) → ℝ≥0∞),
        Measurable[sigmaIoc M L m] G ∧ (∀ ω, 0 ≤ G ω) ∧
        psi2Norm G M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) ∧
        IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D aStar hc i v hv Y
          (orderBound Q p (C * Real.sqrt (p * γ))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
          let f := fun z ↦ twoU M n m ω ξ z - vecDot ξ z
          let hf := memLp_twoU_sub_affine M n m ω ξ hW
          ENNReal.ofReal (vecNorm (affineSlope W (cube_isDomain y L) (hf.toLp f) -
            matVecMul (blockFresh M hc.order i ω) ξ)) ≤ ENNReal.ofReal (G ω) + Y ω := by
  have hs₀' : s₀ ∈ Set.Ioc 0 (1 / 32) := ⟨hs₀, (hs₀s.trans_le (min_le_left _ _)).le⟩
  have hs8 : s ≤ 1 / 8 := by
    refine hsN.trans (inv_le_of_inv_le₀ (by norm_num) ?_)
    have hN' : (1 : ℝ) ≤ Nstar := by exact_mod_cast hN
    norm_num
    linarith
  have hsr : s / 8 ∈ Set.Icc s₀ (1 / 16) :=
    ⟨(hs₀s.trans_le (min_le_right _ _)).le, by linarith⟩
  obtain ⟨Ew, HW⟩ := two_window d hd hcstar hκ hε₀ hδcnt hCX Nstar hN hs₀' hcT
  obtain ⟨Nw, hNw, hNw4⟩ := parentChain_window_parameters (κ := κ) hs₀ Ew
  let Dw := 2 ^ 12 * Nw
  obtain ⟨Ct₀, hCt₀, HW⟩ := HW Ew Nw Dw le_rfl hNw hNw4 le_rfl
  let E₀ : ℝ := ((16 * (Dw + 6) : ℕ) : ℝ) * s₀ * Real.log 3
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨E₀, fun Estar N D hE hNs _ hD ↦ ⟨Ct₀, hCt₀, ?_⟩⟩
  have hDeg : 16 * (Dw + 6) ≤ D := by
    have hN' : 16 * (Dw + 6) ≤ N := by
      by_contra! h'
      have hn : (N : ℝ) ≤ ((16 * (Dw + 6) : ℕ) : ℝ) := by exact_mod_cast h'.le
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hs₀.le) hlog.le
      linarith only [hNs, hE, hh, le_max_left (1 : ℝ) (20 * Real.log 3 / κ), show
        ((16 * (Dw + 6) : ℕ) : ℝ) * s₀ * Real.log 3 = E₀ by rfl]
    exact hN'.trans ((Nat.le_mul_of_pos_left N (by decide : 0 < 2 ^ 12)).trans hD)
  intro Ct Q hCt hQ
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW hCt (show 1 ≤ 4 * Q by linarith)
  obtain ⟨KR, cR, hKR, hcR, HR⟩ := exists_parentChain_rootExpansion_le d hd hcstar hκ J₀ Nstar
    hs₀' hsr hcT (hCt₀.trans hCt) hQ
  obtain ⟨CF, hCF, HF⟩ := exists_parentChain_window_fit d hd hs hs8
  obtain ⟨CG, γG, hCG, hγG, HG⟩ := exists_freshFit_majorant d (B := (J₀ : ℝ)) hcstar.1
  obtain ⟨CB, γB, -, hγB, HB⟩ := Fresh.exists_freshMatrix_shell_ratio d (B := (J₀ : ℝ)) hcstar.1
  obtain ⟨_, _, HD⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γD, hγD, HD⟩ := HD cstar hcstar.1
  obtain ⟨γS, hγS, HS⟩ := exists_parentChain_smallness hκ.1 (Q := 1) (A := 1) zero_lt_one zero_lt_one
  let K := max CW (max KR CB)
  have hK : 1 ≤ K := hCW.trans (le_max_left _ _)
  let A : ℝ := K ^ 3 + 6 * K ^ 5 * (1 + K ^ 2) + 2 * Nstar * K ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := max 1 (max CG (CF * A))
  let c₀ := min cW cR
  refine ⟨C, c₀, le_max_left _ _, ⟨lt_min hcW.1 hcR.1, (min_le_left _ _).trans hcW.2⟩, ?_⟩
  intro c hc
  obtain ⟨γW, hγW, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γR, hγR, HR⟩ := HR c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  let γ₀ := min γW (min γR (min γS (min γD (min γB γG))))
  refine ⟨γ₀, ⟨lt_min hγW.1 (lt_min hγR.1 (lt_min hγS.1 (lt_min hγD.1 (lt_min hγB hγG)))),
    (min_le_left _ _).trans hγW.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs n h3 L' L m hcfg i v hv x y W hW
  obtain ⟨hγw, hγr, hγs, hγd, hγb, hγg⟩ :
      γ ≤ γW ∧ γ ≤ γR ∧ γ ≤ γS ∧ γ ≤ γD ∧ γ ≤ γB ∧ γ ≤ γG := by
    simpa only [γ₀, le_min_iff] using hr.2.1
  have hrw : (γ, p) ∈ admissibleRange κ c γW := ⟨hr.1, hγw, hr.2.2⟩
  have hrr : (γ, p) ∈ admissibleRange κ c γR := ⟨hr.1, hγr, hr.2.2⟩
  have hrs : (γ, p) ∈ admissibleRange κ c γS := ⟨hr.1, hγs, hr.2.2⟩
  have hc' : c ∈ Set.Ioc 0 1 := ⟨hc.1, hc.2.trans ((min_le_left _ _).trans hcW.2)⟩
  have hγ := hr.1
  have hγ1 : γ ≤ 1 := hγw.trans (hγW.2.trans (by norm_num))
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg (by
    unfold blockLength
    exact Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨hh4, -, -, hhγ⟩ := HS hrs hc' h hh
  let cr := L' - h3
  have hcrL : cr ≤ L := by have := hcfg.1; dsimp [cr]; omega
  have hncr : n + 2 ≤ cr := hcfg.2.2.2.2.2.2.2.1
  have hSpan : m - cr ≤ (Nstar : ℤ) * h := hcfg.2.2.2.2.2.2.2.2
  have hJ : m - L ≤ (J₀ : ℤ) * h := hcfg.2.2.2.1
  have hLm : L < m := hcfg.2.1
  have hLm1 : L < m - 1 := by have := hcfg.2.2.1; omega
  have hx0 (a : ℤ) : ∃ j : Fin d → ℤ, x = latticePt (a - 2) j :=
    ⟨0, (twoLevel_latticePt_zero n).trans (twoLevel_latticePt_zero _).symm⟩
  have hgeom (a : ℤ) (ha : a ≤ L) :=
    parentChain_config_geometry hcfg.order i ha
  have hSpanγ : γ * ((m - L : ℤ) : ℝ) ≤ J₀ := by
    have hspanR : ((m - L : ℤ) : ℝ) ≤ (J₀ : ℝ) * h := by exact_mod_cast hJ
    have hsγ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    have hγh : γ * (h : ℝ) ≤ 1 := by
      calc
        _ = Real.sqrt γ * (Real.sqrt γ * h) := by rw [← mul_assoc, Real.mul_self_sqrt hγ.le]
        _ ≤ 1 * 1 := mul_le_mul hsγ hhγ (by positivity) zero_le_one
        _ = 1 := one_mul _
    exact (mul_le_mul_of_nonneg_left hspanR hγ.le).trans (by
      rw [mul_left_comm]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hγh)
  obtain ⟨G, hG, hG0, hGn, hGfit⟩ :=
    HG hγ hγg M hM ⟨hcfg.order.1, hcfg.order.2.1, hLm⟩ i hSpanγ
  let b := K * Real.sqrt γ
  let B := 3 * γ ^ (-(1 / 128 : ℝ))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRatio (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ b := by
    refine (parentChain_ratio_le M hM J₀ hγ hγb
      (fun a ha hsa M hM l g hg k hk ↦ (HB a ha hsa M hM l g hg k hk).1) hLm.le hSpanγ k hk).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hAmp (j : ℤ) (hj : j ∈ Finset.Ioc L m) (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ B := by
    have := (Finset.mem_Ioc.1 hj).2
    have := (Finset.mem_Ioc.1 hk).1
    exact parentChain_scale_amp hκ.2.le hγ hγ1 hh hs hN hsN (by omega)
  have hDiff : sigmaBar M cr ≤ 2 * sigmaBar M L := by
    have hh := ((HD γ M hM).2 hγd cr L hcrL).1
    change 1 / 2 * sigmaBar M cr ≤ sigmaBar M L at hh
    linarith
  have H (a : ℤ) (ha : cr ≤ a) (ha' : a ≤ L) :=
    HW hrw M hM hrot h hh n cr a m x hncr ha (ha'.trans_lt hLm) hSpan (hx0 a)
  choose χ Ynat Yth Yn Y0 hχ hnat hAn hA0 hYn0 hPoint using H
  let Ya (a : ℤ) (ha : cr ≤ a) (ha' : a ≤ L) :=
    parentChainWindowSum M s b B x y L m (Y0 a ha ha') (Yn a ha ha')
  let Yc := Ya cr le_rfl hcrL
  let YL := Ya L hcrL le_rfl
  let Y (ω : ℤ → ShellField d) := ENNReal.ofReal CF * min (Yc ω) (YL ω)
  have hYa (a : ℤ) (ha : cr ≤ a) (ha' : a ≤ L) : AEMeasurable (Ya a ha ha') M.P.toMeasure :=
    aemeasurable_parentChainWindowSum M hs _ _ x y L m
      (parentChain_measurable_at_scale M (hA0 a ha ha'))
      (parentChain_measurable_at_scale M (hAn a ha ha'))
  have hY : AEMeasurable Y M.P.toMeasure :=
    ((hYa cr le_rfl hcrL).min (hYa L hcrL le_rfl)).const_mul _
  have hCfit : CG ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCch : CF * A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have Hroot (V : Window d) (a : ℤ) (ha : cr ≤ a) (ha' : a ≤ L) (hVa : V.scale = a)
      (hVr : (V.rot : Mat d) = 1) (cV : ℤ) (T : Finset ℤ) (hV : IsRoot h Nstar V cV T)
      (hmin : ∀ ω, min (Yc ω) (YL ω) ≤ Ya a ha ha' ω) :
      IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar Y
        (orderBound Q p (C * Real.sqrt (p * γ))) := by
    have hVL : V.scale ≤ L := hVa.trans_le ha'
    have hspanV : m - V.scale ≤ (Nstar : ℤ) * h := by omega
    obtain ⟨ι, hi, E, hE, hEn⟩ := HR hrr M hM hrot V hVr cV T hV x y L m hVL hLm.le hspanV hJ
      (hx0 V.scale) (hgeom V.scale hVL).1 CX δcnt ε₀ CW K Dw
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
      (Y0 a ha ha') (Yn a ha ha')
      (hA0 a ha ha' V hVa hVr cV T hV) (hAn a ha ha' V hVa hVr cV T hV)
    let : Countable ι := hi
    refine parentChain_admissible_of_expansion M CX δcnt ε₀ h T V cV s₀ rs Ct p
      hDeg hY E hE (ENNReal.ofReal CF) (fun ω ↦ mul_le_mul' le_rfl (hmin ω)) ?_
    intro q
    by_cases hq : q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))
    · rw [orderBound, ite_eq_left hq]
      refine (mul_le_mul' le_rfl (hEn q hq)).trans ?_
      rw [← ENNReal.ofReal_mul hCF.le, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCch (Real.sqrt_nonneg _))
    · simp only [orderBound, ite_eq_right hq, le_top]
  refine ⟨G, Y, hG, hG0, hGn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCfit (Real.sqrt_nonneg _))), ⟨?_, ?_⟩, ?_⟩
  · intro cV T hV _
    exact Hroot (configWindow hcfg i v hv) cr le_rfl hcrL rfl rfl cV T hV
      (fun _ ↦ min_le_left _ _)
  · intro T hV
    exact Hroot (childWindow hcfg.order i) L hcrL le_rfl rfl rfl m T hV
      (fun _ ↦ min_le_right _ _)
  filter_upwards [hGfit, Cutoff.ae_lowerTailGood M] with ω hfit hω
  intro ξ hξ
  obtain ⟨u, ψ, hu, hψ, hue, hψe, htr, hTr⟩ := exists_parentFresh_h1 M n L m ω ξ
  let t := matVecMul (blockFresh M hcfg.order i ω) ξ
  have hcanon := parentFit_canonical_le M n L m y hW ω ξ t u ψ hu hψ (ENNReal.ofReal (G ω)) (Y ω)
  apply hcanon
  · intro hF
    have Hp (a : ℤ) (ha : cr ≤ a) (ha' : a ≤ L) :
        ENNReal.ofReal (vecNorm (affineSlope W (cube_isDomain y L) (hF.toLp _))) ≤
          ENNReal.ofReal CF * Ya a ha ha' ω := by
      obtain ⟨⟨j, hj⟩, hy, hy₁, hy₂⟩ := hgeom a ha'
      obtain ⟨-, -, -, hbox, he, hlo⟩ := hPoint a ha ha' ω ξ hξ u hue htr
      have hyj : latticePt (a - 2) j ∈ cube x m := hj ▸ hy
      have he' := he j hyj
      have hlo' := hlo j hyj
      rw [← hj] at he' hlo'
      exact HF M x y cr a L m ha' hLm1 hy₁ hy₂ hDiff ω hω ξ u ψ hue hψe hTr b B hb hB
        hRatio hAmp _ _ (hYn0 a ha ha' ω) hbox he' hlo' hF
    unfold Y
    rw [mul_min]
    exact le_min (Hp cr le_rfl hcrL) (Hp L hcrL le_rfl)
  · have hhfit := (le_max_left _ _).trans (hfit ξ)
    rw [hξ, mul_one] at hhfit
    exact ENNReal.ofReal_le_ofReal hhfit

end AnomalousScaling.TwoLevel
