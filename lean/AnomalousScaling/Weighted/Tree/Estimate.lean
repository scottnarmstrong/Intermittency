module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Ext.Increment.Tree.Integration
import AnomalousScaling.Weighted.Split.Lemma
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Recursion.OneLevel
import AnomalousScaling.Weighted.Robust.Observable
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Tree.Affine
import AnomalousScaling.Weighted.Tree.Numerics
import AnomalousScaling.Weighted.TreeBottom.Estimate
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# Integration over the tree

Proposition `p.wt.tree` in AZ (`sections/08-weighted.tex:566–629`), from the induction for general
observables (`tree_conditional_estimate_of_rarePower`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

private theorem tree_estimate_of_rarePower (D₀ K₀ B₀ pmin : ℝ)
    (hD₀ : 48 ≤ D₀) (hK : K₀ ∈ Set.Icc 1 5) (hBnonneg : 0 ≤ B₀)
    (hKB : 2 * B₀ ≤ 4 * K₀) (hpmin : 1 ≤ pmin) (hB : (9 : ℝ) ^ (1 / pmin) ≤ B₀)
    (hsmall : 1 / 8 + B₀ * (7 / 512 + 4 / D₀) ≤ 1) :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∃ csg₀ > (0 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar D aStar : ℕ), 1 ≤ Nstar → ∀ {β : ℝ}, 0 < β →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg C' b' : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ → 0 < C' → 0 < b' →
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → pmin ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ ς : ℝ, 0 ≤ ς → ς ≤ C' * γ ^ b' →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + K₀ * badConstant d h)
    ∀ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) →
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Csl, Cex, cb, _, _, _, hsl, hex, hcb, _, _, _, _, _, _, hrec⟩ :=
    exists_weighted_oneLevel_of_one_le d hd hcstar.1
  obtain ⟨Cbw, hCbw, hbottom⟩ := exists_bottomWindow_treeEstimate_of_budgets d hd hcstar
  obtain ⟨csg₀, hcsg₀, hGauss, H⟩ := tree_conditional_estimate_of_rarePower D₀ K₀ B₀ pmin
    hD₀ hK hBnonneg hKB hpmin hB hsmall d hd hcstar
  let Ctr := max (8 * Csl) ((3 : ℝ) ^ Cbw * Cbw)
  have hCtr : 1 ≤ Ctr := le_trans (by linarith only [hsl]) (le_max_left _ _)
  have hCδ₀ : 1 ≤ D₀ * Cex :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hD₀]) hex
  refine ⟨Ctr, hCtr, Csl, hsl, cb, hcb, D₀ * Cex, hCδ₀, csg₀, hcsg₀, hGauss, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs₀ hCX hδcnt hε₀ Nstar D aStar hN β hβ
  obtain ⟨Cfr, hCfr, H⟩ := H hsl hex hcb (le_max_left _ _) hκ hs₀ hCX hδcnt hε₀ Nstar D aStar hN hβ
  refine ⟨Cfr, hCfr, ?_⟩
  intro Cδ cT Ct csg C' b' hCδ hcT hCt hcsg hC' hb'
  obtain ⟨cBase, hcBase, γB, hγB, _, hbottom⟩ := hbottom Ctr (le_max_right _ _) κ hκ.1 hκ.2 cT
    hcT.1 (hcT.2.trans hcb.2) csg hcsg.1
  obtain ⟨γH, hγH, _, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  obtain ⟨Rn, hRn, γN, hγN, hnum⟩ := exists_tree_numerics_of_weight_budget (K := K₀) (D := D₀) d
    hκ.1 hcstar.1 hcT.1 hcsg.1 hsl hex le_rfl hC' hb' (zero_le_one.trans hK.1) hK.2 hD₀ hCδ
  have hcs := hcstar.1
  have hcT0 := hcT.1
  have hcsg0 := hcsg.1
  have hCbw0 : 0 < Cbw := zero_lt_one.trans_le hCbw
  obtain ⟨γP, hγP, hbudget⟩ := exists_rarePower_budget_threshold hκ.1 hβ
    (u := min (csg * (cT ^ 2 * cstar) / Rn) (min cBase (3 / 256 * csg * cT ^ 2 * cstar / Cbw)))
    (lt_min (by positivity) (lt_min hcBase (by positivity)))
  obtain ⟨γT, hγT, H⟩ := H hCδ hcT hCt hcsg hC' hb'
  refine ⟨min γT (min γN (min γB (min γH γP))),
    ⟨lt_min hγT.1 (lt_min hγN.1 (lt_min hγB (lt_min hγH hγP.1))), (min_le_left _ _).trans hγT.2⟩, ?_⟩
  intro γ p hrange hpmin' hpow M hM hrot h hh ς hς0 hς n r hr e' he' b V hV cV top T hroot hT htop
    σ θ₁ rs ρ q cut Y Q Qbar children CΦ E hE
  have hp : 1 ≤ p := hpmin.trans hpmin'
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ : 0 < γ := hrange.1
  obtain ⟨hγT', hγN', hγB', hγH', hγP'⟩ : γ ≤ γT ∧ γ ≤ γN ∧ γ ≤ γB ∧ γ ≤ γH ∧ γ ≤ γP := by
    simpa only [le_min_iff] using hrange.2
  obtain ⟨-, hpK, hpB⟩ := hbudget ⟨hγ, hγP'⟩ hp0.le hpow hh
  obtain ⟨hhex, hhpos, _, _, _, hΦ, _⟩ :=
    hnum hγ hγN' hp hh (mul_height_le_thetaOne_sq hRn hcs.le hγ (lt_of_le_of_lt (Nat.zero_le r) hr)
      (hpB.trans (min_le_left _ _))) hς0 hς
  have hgeom := hheight γ hγ hγH' h hh
  have hCδ1 := hCδ₀.trans hCδ
  have hCt0 : 0 < Ct := zero_lt_one.trans_le (hCfr.trans hCt)
  have hcut (w : Window d) : w.scale ≤ cut w := by
    unfold cut treeCutoff
    split_ifs with e
    · exact e ▸ hroot.1
    · exact le_add_of_nonneg_right (Int.natCast_nonneg h)
  have he0 : e' ≠ 0 := by
    rintro rfl
    simp [vecNorm] at he'
  -- the scales of the windows of the tree
  have hscale (w : Window d) (hw : IsTreeWindow n h r V w) : n + 2 ≤ w.scale ∧ w.scale ≤ top :=
    (hw.scale_bounds hV).imp_right htop.trans'
  have hchild (w : Window d) (hw : IsTreeWindow n h r V w) (hbot : w.scale ≠ bottomScale n h r b) :
      n + 2 ≤ w.scale - h := by
    obtain ⟨⟨j, hjm, _, hj⟩, _⟩ := hw.exists_scale hV
    have hj1 : 1 ≤ j := by
      by_contra! H0
      have hj0 : j = min b 1 := by omega
      exact hbot (by rw [hj, bottomScale, hj0])
    have h1 : (1 : ℤ) * h ≤ j * (h : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj1) (by positivity)
    unfold residueScale at hj
    omega
  have hm (l : ℤ) (x : Vec d) (i k : Fin d) : Measurable fun ω ↦ coeffField M.nu l ω x i k :=
    (measurable_apply_entry x i k).comp (measurable_coeffField M.nu l)
  refine H ⟨hγ, hγT'⟩ hpmin' hpow M hM hrot h hh ς hς0 hς n r hr b V hV cV top T hroot hT htop
    (flatObservable σ Cδ M.nu n e' p top) (flatAffineObservable M.nu n e' p top)
    (robustMax M M.nu γ θ₁ n h r e' p) (fun a a' haa' ↦ ?_) (fun v hv ↦ ⟨?_, ?_⟩)
    (fun v hv ω ↦ ?_) (fun w _ z hz a ha hva U hU ↦ ?_) (fun w hw hbot ω ↦ ?_)
    (fun w hw hbot a i Ξ ↦ ?_) E hE
  · exact max_le_max le_rfl (Finset.sup_mono (Finset.Icc_subset_Icc_right haa'))
  · exact (measurable_flatObservable M.nu_pos σ Cδ e' (hscale v hv).1 hp0.le
      fun L _ x _ j k ↦ hm L x j k).mono (pi_le_completedSigma M) le_rfl
  · exact (measurable_flatAffineObservable M.nu_pos e' (hscale v hv).1 hp0.le
      fun L _ x _ j k ↦ hm L x j k).mono (pi_le_completedSigma M) le_rfl
  · rw [ENNReal.ofReal_rpow_of_nonneg (by unfold chiConstant; positivity) hp0.le]
    exact flatAffineObservable_le_flatObservable σ Cδ M.nu (hscale v hv).1 e' hp0 ω
  · have hva' : w.scale - (h : ℤ) = residueScale n h r a := hva
    have hnv : n + 2 ≤ w.scale - (h : ℤ) := by
      have h1 : (0 : ℤ) ≤ a * (h : ℤ) := mul_nonneg (by omega) (by positivity)
      rw [hva', residueScale]
      omega
    have hR : robustMean M M.nu γ θ₁ n e' p (w.scale - h) ≤ robustMax M M.nu γ θ₁ n h r e' p a := by
      rw [hva']
      exact (Finset.le_sup (f := fun a' ↦ robustMean M M.nu γ θ₁ n e' p (residueScale n h r a'))
        (Finset.mem_Icc.2 ⟨ha, le_rfl⟩)).trans (le_max_right _ _)
    filter_upwards [condLExp_flatAffineObservable_le M hM.2.2 hrot M.nu_pos γ θ₁ e' hp0.le top hnv
      hgeom hz hU] with ω hω
    exact hω.trans (mul_le_mul_left hR _)
  · exact hrec.2 hκ ⟨hγ, hγT'.trans hγT.2⟩ hp M hM (Cδ := Cδ) hCδ1 hcT (cb' := cb) ⟨hcb.1, le_rfl⟩
      hh hhex w (hchild w hw hbot) (hscale w hw).2 e' he0 ω
  · have hgap : w.scale - n ≤ 2 * (h : ℤ) + 1 := by
      rw [hbot, bottomScale, residueScale]
      have H : ((min b 1 : ℕ) : ℤ) * h ≤ 1 * (h : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right b 1) (by positivity)
      omega
    simpa only [Y, hM.1] using hbottom γ M hM hrot hγB' h hh p hp
      (hpB.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hpK.trans ((min_le_right _ _).trans (min_le_right _ _))) Cδ hCδ1 e' he' n top w
      (hscale w hw).1 (hscale w hw).2 hgap CX δcnt ε₀ T (cut w) (hcut w) s₀ rs Ct hCt0 i CΦ hΦ r a
      ∅ Ξ

/-- AZ Proposition 8.18 at the orders with `√(pγ) ≤ γ ^ β`, the rare events being paid by `β N`. The split estimates produce the
decompositions used to form the sizes, with a threshold uniform in the tree. The constant `csg` of
the shell weight is any number in `(0, csg₀]`. -/
theorem p_wt_tree_gaussian_le_of_rarePower :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg₀ > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → Estar * κ / Real.log 3 + 20 < β * N →
  Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ →
  ∃ C' b' : ℝ, 0 < C' ∧ 0 < b' ∧ ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C' * γ ^ b' ∧
    ∃ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) ∧
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, cb, hcb, Cδ₀, hδ₀, csg₀, hsg, hGauss, htree⟩ :=
    tree_estimate_of_rarePower 144 5 9 1 (by norm_num) (by norm_num [Set.mem_Icc])
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, csg₀, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs β hβ hNβ hNcap
  obtain ⟨CfrS, -, hsplit⟩ := exists_weighted_child_split_of_rarePower d hd hcstar hκ hs hX hδ hε
    Nstar aStar D N hN hND hβ hE hNs hNβ hNcap
  obtain ⟨CfrT, hCfrT, htree⟩ := htree hκ hs hX hδ hε Nstar D aStar hN hβ.1
  refine ⟨max CfrT CfrS, le_max_of_le_left hCfrT, ?_⟩
  intro Cδ cT Ct csg hCδ hcT hCt hcsg
  obtain ⟨C', b', hC', hb', γS, hγS, hsplit⟩ :=
    hsplit ((le_max_right ..).trans hCt) ⟨hcT.1, hcT.2.trans hcb.2⟩ hcb
  obtain ⟨γT, hγT, htree⟩ :=
    htree hCδ hcT ((le_max_left ..).trans hCt) hcsg hC' hb'
  refine ⟨C', b', hC', hb', min γT γS, ⟨lt_min hγT.1 hγS.1, (min_le_left _ _).trans hγT.2⟩, ?_⟩
  intro γ p hr hp hpow M hM hrot h hh n r hrh e' he' b V hV cV top T hroot hT htop
    σ θ₁ rs ρ q cut Y Q Qbar children CΦ
  obtain ⟨ς, hς0, hς, hsplit⟩ := hsplit ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ hp hpow h hh
  have hsplit := hsplit M hM hrot
  choose F hF using fun w z i k ↦ wtChildren_decomposition hN M h n r b V hV cV T hroot hT
    γ ς cb θ₁ rs ρ q
    (fun w cw hw z hz hzT hn i hi ha ↦ (hsplit T w cw hw n hn z hz hzT i hi ha).2.2) w z i k
  have hbudget (w) (hw) (hbot) (z) (hz) (i) (hi) (ha) (k) := hF w z i k hw hbot hz hi ha
  exact ⟨ς, hς0, hς, F, hbudget, htree ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    hp hpow M hM hrot h hh ς hς0 hς n r hrh e' he' b V hV cV top T hroot hT htop F hbudget⟩

/-- `p_wt_tree_gaussian_le_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem p_wt_tree_gaussian_le_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg₀ > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ →
  ∃ C' b' c₀ : ℝ, 0 < C' ∧ 0 < b' ∧ c₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
  ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C' * γ ^ b' ∧
    ∃ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) ∧
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, csg₀, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, H⟩ :=
    p_wt_tree_gaussian_le_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, csg₀, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨hNβ, hNcap⟩ := max_lt_iff.1 hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs (β := 1 / 4)
    ⟨by norm_num, le_rfl⟩ (by simpa only [one_div_mul_eq_div] using hNβ) hNcap
  refine ⟨Cfr, hCfr, fun hCδ hcT hCt hcsg ↦ ?_⟩
  obtain ⟨C', b', hC', hb', γ₀, hg, H⟩ := H hCδ hcT hCt hcsg
  refine ⟨C', b', 1, hC', hb', ⟨one_pos, le_rfl⟩, fun c hc ↦ ⟨γ₀, hg, fun hr ↦ ?_⟩⟩
  obtain ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hg.2 hr
  exact H hγ hp hpow

/-- `p_wt_tree_gaussian_le_of_one_le` with the largest constant of the shell weight. -/
theorem p_wt_tree_gaussian_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ C' b' c₀ : ℝ, 0 < C' ∧ 0 < b' ∧ c₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
  ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C' * γ ^ b' ∧
    ∃ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) ∧
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, H⟩ :=
    p_wt_tree_gaussian_le_of_one_le d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  exact ⟨Cfr, hCfr, fun hCδ hcT hCt ↦ H hCδ hcT hCt ⟨hsg, le_rfl⟩⟩

/-- The tree estimate at the orders with `√(pγ) ≤ γ ^ β`, with the Gaussian moment omitted. -/
theorem p_wt_tree_of_rarePower :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → Estar * κ / Real.log 3 + 20 < β * N →
  Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ C' b' : ℝ, 0 < C' ∧ 0 < b' ∧ ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C' * γ ^ b' ∧
    ∃ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) ∧
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, -, H⟩ :=
    p_wt_tree_gaussian_le_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs β hβ hNβ hNcap
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hβ hNβ hNcap
  exact ⟨Cfr, hCfr, fun hCδ hcT hCt ↦ H hCδ hcT hCt ⟨hsg, le_rfl⟩⟩

/-- The pressure-range tree estimate, with the Gaussian moment omitted. -/
theorem p_wt_tree_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ C' b' c₀ : ℝ, 0 < C' ∧ 0 < b' ∧ c₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
  ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
    ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C' * γ ^ b' ∧
    ∃ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) ∧
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, -, H⟩ :=
    p_wt_tree_gaussian_of_one_le d hd hcstar
  exact ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, H⟩

/-- The weighted conditional moment is controlled uniformly in the depth of the tree. -/
theorem p_wt_tree : AnomalousScaling.Interfaces.wtTreeStmt := by
  intro d _ hd cstar κ hcstar hκ
  have hB : (9 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨Ctr, hCtr, Csl, hsl, cb, hcb, Cδ₀, hδ₀, csg₀, hsg, -, H⟩ :=
    tree_estimate_of_rarePower 48 2 3 2 (by norm_num) (by norm_num [Set.mem_Icc])
      (by norm_num) (by norm_num) one_le_two hB (by norm_num) d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, cb, hcb, Cδ₀, hδ₀, csg₀, hsg, ?_⟩
  intro s₀ CX δcnt ε₀ hs hX hδ hε N D a hN
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε N D a hN (β := 1 / 4) (by norm_num)
  refine ⟨Cfr, hCfr, fun hδ hcT hCt hsg hC' hb' ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H hδ hcT hCt hsg hC' hb'
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun c hc ↦ ⟨γ₀, hg, fun hr ↦ ?_⟩⟩
  obtain ⟨hγ, -, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hg.2
    (admissibleRange_subset_pressureRange _ _ _ hr)
  exact H hγ hr.2.2.1 hpow

end AnomalousScaling.Weighted
