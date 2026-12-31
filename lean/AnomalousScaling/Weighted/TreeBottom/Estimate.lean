module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.Decomposition
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Weights.Bounds
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import AnomalousScaling.Weighted.Base.Estimate
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# Integration over the tree: bottom windows

AZ Proposition `p.wt.tree` at the bottom windows of a tree (`sections/08-weighted.tex:576-580`),
the base case of the induction: for a window `w` with `l - n ≤ 2h + 1`,
`E[Y^p S^♭_w | 𝒰_w] ≤ (C_tr 𝔱)^p 𝖬_{a-1} Ξ_w Φ(x_w)` for every `C_tr ≥ 3^{C_bw} C_bw`.

The bound uses only the first number in `Ξ_w`, so it holds for every set of children.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- A pure-index profile is positive and finite at positive profile parameters. -/
theorem wtProfile_ne_zero_ne_top {Atom : Type*} (i : PureIndex Atom) (CX : ℝ)
    {Ct p γ : ℝ} (hCt : 0 < Ct) (hp : 0 < p) (hγ : 0 < γ) (rs : ℝ) :
    i.profile CX (radiusProfile Ct p γ rs) ≠ 0 ∧
      i.profile CX (radiusProfile Ct p γ rs) ≠ ∞ := by
  have hr : ∀ k, radiusProfile Ct p γ rs k ≠ 0 ∧ radiusProfile Ct p γ rs k ≠ ∞ := fun k ↦ by
    refine ⟨(ENNReal.ofReal_pos.2 ?_).ne', ENNReal.ofReal_ne_top⟩
    unfold tProfile
    have := Real.sqrt_pos.2 (mul_pos hp hγ)
    positivity
  have hl : ∀ l : List (Atom × ℕ), (l.map fun j ↦ radiusProfile Ct p γ rs j.2).prod ≠ 0 ∧
      (l.map fun j ↦ radiusProfile Ct p γ rs j.2).prod ≠ ∞ := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.map_cons, List.prod_cons]
        exact ⟨mul_ne_zero (hr _).1 ih.1, ENNReal.mul_ne_top (hr _).2 ih.2⟩
  unfold PureIndex.profile
  exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')) (hl _).1,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (hl _).2⟩

/-- The two smallness conditions of the bottom case hold in the range once `γ h^5` is small:
that of Lemma `l.wt.base` and that of Lemma `l.wt.weights`(d). -/
private theorem wtBottom_smallness {γ p c K : ℝ} {h : ℕ} (hγ : 0 < γ) (hh : 1 ≤ (h : ℝ))
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hrange : p ^ 2 * γ * h ≤ 1)
    (hsmall : γ * (h : ℝ) ^ 5 ≤ min (c ^ 2) (K ^ 2)) :
    p ≤ c / (γ * (h : ℝ) ^ 3) ∧ p * (γ * (h : ℝ) ^ 2) ≤ K := by
  have h5 : 0 ≤ γ * (h : ℝ) ^ 5 := by positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ hc
    calc (p * (γ * (h : ℝ) ^ 3)) ^ 2 = (p ^ 2 * γ * h) * (γ * (h : ℝ) ^ 5) := by ring
      _ ≤ 1 * (γ * (h : ℝ) ^ 5) := mul_le_mul_of_nonneg_right hrange h5
      _ ≤ c ^ 2 := (one_mul _).trans_le (hsmall.trans (min_le_left _ _))
  · refine le_of_sq_le_sq ?_ hK
    calc (p * (γ * (h : ℝ) ^ 2)) ^ 2 = (p ^ 2 * γ * h) * (γ * (h : ℝ) ^ 3) := by ring
      _ ≤ 1 * (γ * (h : ℝ) ^ 5) := mul_le_mul hrange
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by norm_num)) hγ.le)
          (by positivity) zero_le_one
      _ ≤ K ^ 2 := (one_mul _).trans_le (hsmall.trans (min_le_right _ _))

/-- AZ Proposition `p.wt.tree` for bottom windows (`08:576-580`). `C_bw` is the constant of
Lemma `l.wt.base`; it depends only on `d` and `c_*`. The windows are those with
`l - n ≤ 2h + 1`, `Y = Y_w^ι` is a pure factor with the cutoff `c_w`, `t = 𝔱(ι)`, and
`windowSize … S Ξ` is `Ξ_w(ι)` (at a bottom window `S = ∅`). -/
theorem exists_bottomWindow_treeEstimate_of_budgets (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cbw ≥ (1 : ℝ), ∀ Ctr : ℝ, (3 : ℝ) ^ Cbw * Cbw ≤ Ctr →
      ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ csg : ℝ, 0 < csg →
      ∃ cBase > (0 : ℝ), ∃ γ₀ > (0 : ℝ), γ₀ ≤ 1 / 256 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ p : ℝ, 1 ≤ p → p * (γ * (h : ℝ) ^ 3) ≤ cBase →
      p * (γ * (h : ℝ) ^ 2) ≤ 3 / 256 * csg * cT ^ 2 * cstar / Cbw →
      ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (n top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 1 →
      ∀ (CX δcnt ε₀ : ℝ) (T : Finset ℤ) (cw : ℤ), w.scale ≤ cw →
      ∀ (s₀ rs Ct : ℝ), 0 < Ct → ∀ (ι : PureIndex RootAtom) (CΦ : ℝ), 1 ≤ CΦ →
      ∀ (r : ℕ) (a : ℤ) {J : Type*} (S : Finset J) (Ξ : J → (ℤ → ShellField d) → ℝ≥0∞),
      let θ₁ := thetaOne cT cstar γ h
      let Y := ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
        (rootError M.nu γ (sigmaBar M) w cw s₀ rs)
      let t := ι.profile CX (radiusProfile Ct p γ rs)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y η ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) *
            windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  obtain ⟨C, hC, c, hc, hbase⟩ := exists_bottomWindow_conditionalSecondMoment_of_one_le d hd cstar hcstar
  refine ⟨C, hC, fun Ctr hCtr κ hκ hκ1 cT hcT hcT1 csg hcsg ↦ ?_⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hcs := hcstar.1
  let K := 3 / 256 * csg * cT ^ 2 * cstar / C
  refine ⟨c, hc, min c (1 / 256), lt_min hc (by norm_num), min_le_right _ _, ?_⟩
  intro γ M hM hrot hγ h hh p hp hpbase hpK Cδ hCδ e' he n top w hn htop hgap CX δcnt ε₀ T cw hcw
    s₀ rs Ct hCt ι CΦ hCΦ r a J S Ξ θ₁ Y t
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hh4 := AnomalousScaling.Range.four_le_block_length hγ0 (hγ.trans (min_le_right _ _)) hκ hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ : 0 < θ₁ := by
    have : 0 < (h : ℝ) := zero_lt_one.trans_le hh1
    dsimp only [θ₁, thetaOne]
    positivity
  have hLarge : C * p ≤ (3 / 2) * (csg / 128) * θ₁ ^ 2 := by
    have hh0 : (h : ℝ) ≠ 0 := (zero_lt_one.trans_le hh1).ne'
    have hsq : θ₁ ^ 2 * (γ * (h : ℝ) ^ 2) = cT ^ 2 * cstar := by
      dsimp only [θ₁, thetaOne]
      simp only [mul_pow, inv_pow, Real.sq_sqrt hcs.le, Real.sq_sqrt hγ0.le]
      field_simp
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < γ * (h : ℝ) ^ 2)
    calc C * p * (γ * (h : ℝ) ^ 2) = C * (p * (γ * (h : ℝ) ^ 2)) := by ring
      _ ≤ C * K := mul_le_mul_of_nonneg_left hpK hC0.le
      _ = (3 / 2) * (csg / 128) * (θ₁ ^ 2 * (γ * (h : ℝ) ^ 2)) := by
        rw [hsq]; dsimp only [K]; field_simp; ring
      _ = _ := by ring
  have hhnat : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have H := hbase κ hκ hκ1 γ M hM hrot (hγ.trans (min_le_left _ _)) p hp
  simp only [hhnat] at H
  obtain ⟨hfin, hint, hcond⟩ := H ((le_div_iff₀ (by positivity)).2 hpbase) Cδ hCδ cT hcT hcT1 e' he n top w hn htop (by omega)
  set F := flatObservable (sigmaBar M) Cδ M.nu n e' p top w with hF
  -- measurability
  have hFm : Measurable[completedSigma M] F :=
    (measurable_flatObservable M.nu_pos _ _ e' hn hp0.le fun L _ x _ i j ↦
      (measurable_apply_entry x i j).comp (measurable_coeffField M.nu L)).mono
      (pi_le_completedSigma M) le_rfl
  have hYm : Measurable[completedSigma M] Y :=
    (measurable_pureFactor M M.nu_pos γ (σbar := sigmaBar M)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T w hcw s₀ rs ι).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl
  -- the second moment of the flat observable
  have hsq : condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ))
      =ᵐ[completedLaw M] fun ω ↦ ENNReal.ofReal
        ((completedLaw M)[(fun η ↦ (F η).toReal ^ 2) | outsideSigma M w] ω) := by
    refine (condLExp_congr_ae ?_).trans
      (condLExp_ofReal _ hint (ae_of_all _ fun _ ↦ sq_nonneg _))
    filter_upwards [hfin] with η hη
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hη, ENNReal.rpow_two]
  have hCS := wtCondLExp_holder (outsideSigma_le_completedSigma M w) (μ := completedLaw M)
    (hYm.pow_const p).aemeasurable hFm.aemeasurable Real.HolderConjugate.two_two
  have hpos : ∀ᵐ ω ∂completedLaw M,
      0 ≤ (completedLaw M)[(fun η ↦ (F η).toReal ^ 2) | outsideSigma M w] ω :=
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hCS, hsq, hcond, hpos] with ω hCSω hsqω hcondω hposω
  have hx := windowShellSum_nonneg γ top w ω
  -- the pure factor
  have ht := wtProfile_ne_zero_ne_top ι CX hCt hp0 hγ0 rs
  have hYb : condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ (Y η ^ p) ^ (2 : ℝ)) ω ^
      (1 / 2 : ℝ) ≤ t ^ p * windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω := by
    have e : (fun η ↦ (Y η ^ p) ^ (2 : ℝ)) = fun η ↦ Y η ^ (2 * p) :=
      funext fun η ↦ by rw [← ENNReal.rpow_mul, mul_comm]
    have ht0 : t ^ p ≠ 0 := by
      simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
      exact ⟨fun h0 ↦ absurd h0 ht.1, fun htop ↦ absurd htop ht.2⟩
    have httop : t ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ht.2
    rw [e]
    exact (ENNReal.mul_div_cancel ht0 httop).symm.trans_le
      (mul_le_mul_right (le_max_left _ _) _)
  -- Lemma `l.wt.base` and Lemma `l.wt.weights`(d)
  have hFb : condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal Ctr ^ p *
        ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
    have h3C : 0 ≤ (3 : ℝ) ^ C * C := by positivity
    have hreal : Real.sqrt ((completedLaw M)[(fun η ↦ (F η).toReal ^ 2) | outsideSigma M w] ω) ≤
        Ctr ^ p * phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω) := by
      have hw := polynomial_le_phiWeight (csg := csg) (CΦ := CΦ) hcsg.le hθ hCΦ hC hp0.le
        hLarge hx
      have hφ : 0 ≤ phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω) :=
        nonneg_of_mul_nonneg_right ((Real.rpow_nonneg (add_nonneg zero_le_one
          (div_nonneg hx hθ.le)) _).trans hw) (by positivity)
      refine hcondω.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
      rw [← mul_assoc, Real.rpow_mul zero_le_three, ← Real.mul_rpow hC0.le (by positivity),
        mul_comm C]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h3C hCtr hp0.le) hφ
    rw [hsqω, ENNReal.ofReal_rpow_of_nonneg hposω (by norm_num), ← Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (h3C.trans hCtr) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (h3C.trans hCtr) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine hCSω.trans ((mul_le_mul' hYb hFb).trans ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  refine le_of_eq_of_le (b := (ENNReal.ofReal Ctr ^ p * t ^ p) * 1 *
    windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω *
    ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω))) (by ring) ?_
  gcongr
  exact le_max_left _ _

/-- The bottom estimate in the original pressure range. -/
theorem exists_bottomWindow_treeEstimate_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cbw ≥ (1 : ℝ), ∀ Ctr : ℝ, (3 : ℝ) ^ Cbw * Cbw ≤ Ctr →
      ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ csg : ℝ, 0 < csg →
      ∃ γ₀ > (0 : ℝ), γ₀ ≤ 1 / 256 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ p : ℝ, 1 ≤ p → p ^ 2 * γ * h ≤ 1 →
      ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (n top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 1 →
      ∀ (CX δcnt ε₀ : ℝ) (T : Finset ℤ) (cw : ℤ), w.scale ≤ cw →
      ∀ (s₀ rs Ct : ℝ), 0 < Ct → ∀ (ι : PureIndex RootAtom) (CΦ : ℝ), 1 ≤ CΦ →
      ∀ (r : ℕ) (a : ℤ) {J : Type*} (S : Finset J) (Ξ : J → (ℤ → ShellField d) → ℝ≥0∞),
      let θ₁ := thetaOne cT cstar γ h
      let Y := ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
        (rootError M.nu γ (sigmaBar M) w cw s₀ rs)
      let t := ι.profile CX (radiusProfile Ct p γ rs)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y η ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) *
            windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  obtain ⟨Cbw, hCbw, H⟩ := exists_bottomWindow_treeEstimate_of_budgets d hd hcstar
  refine ⟨Cbw, hCbw, ?_⟩
  intro Ctr hCtr κ hκ hκ1 cT hcT hcT1 csg hcsg
  obtain ⟨cBase, hcBase, γ₀, hγ₀, hγ₀', H⟩ := H Ctr hCtr κ hκ hκ1 cT hcT hcT1 csg hcsg
  let K := 3 / 256 * csg * cT ^ 2 * cstar / Cbw
  have hK : 0 < K := by
    have := hcstar.1
    dsimp only [K]
    positivity
  obtain ⟨γ₁, hγ₁, _, hthr⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 1
    (a := 1) one_pos 5 (c' := min (cBase ^ 2) (K ^ 2)) (lt_min (by positivity) (by positivity))
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, (min_le_left _ _).trans hγ₀', ?_⟩
  intro γ M hM hrot hγ h hh p hp hrange
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hh1, hsm⟩ := hthr γ hγ0 (hγ.trans (min_le_right _ _)) h hh
  simp only [Real.rpow_one, Real.rpow_ofNat] at hsm
  obtain ⟨hpbase, hpK⟩ := wtBottom_smallness hγ0 hh1 hcBase.le hK.le hrange hsm
  exact H γ M hM hrot (hγ.trans (min_le_left _ _)) h hh p hp
    ((le_div_iff₀ (by positivity)).1 hpbase) hpK

/-- The order specialization of `exists_bottomWindow_treeEstimate_of_one_le`. -/
theorem exists_bottomWindow_treeEstimate (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cbw ≥ (1 : ℝ), ∀ Ctr : ℝ, (3 : ℝ) ^ Cbw * Cbw ≤ Ctr →
      ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ cT : ℝ, 0 < cT → cT ≤ 1 → ∀ csg : ℝ, 0 < csg →
      ∃ γ₀ > (0 : ℝ), γ₀ ≤ 1 / 256 ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * h ≤ 1 →
      ∀ Cδ : ℝ, 1 ≤ Cδ → ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (n top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top →
      w.scale - n ≤ 2 * (h : ℤ) + 1 →
      ∀ (CX δcnt ε₀ : ℝ) (T : Finset ℤ) (cw : ℤ), w.scale ≤ cw →
      ∀ (s₀ rs Ct : ℝ), 0 < Ct → ∀ (ι : PureIndex RootAtom) (CΦ : ℝ), 1 ≤ CΦ →
      ∀ (r : ℕ) (a : ℤ) {J : Type*} (S : Finset J) (Ξ : J → (ℤ → ShellField d) → ℝ≥0∞),
      let θ₁ := thetaOne cT cstar γ h
      let Y := ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w cw)
        (rootError M.nu γ (sigmaBar M) w cw s₀ rs)
      let t := ι.profile CX (radiusProfile Ct p γ rs)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y η ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) *
            windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) :=
  exists_bottomWindow_treeEstimate_of_one_le d hd hcstar |>.imp fun _ h ↦ ⟨h.1, fun Ctr hCtr κ hκ hκ1 cT hcT hcT1 csg hcsg ↦ by
    obtain ⟨γ₀, hg, hg', H⟩ := h.2 Ctr hCtr κ hκ hκ1 cT hcT hcT1 csg hcsg
    exact ⟨γ₀, hg, hg', fun γ M hM hrot hγ h hh p hp ↦ H γ M hM hrot hγ h hh p (one_le_two.trans hp)⟩⟩

end AnomalousScaling.Weighted
