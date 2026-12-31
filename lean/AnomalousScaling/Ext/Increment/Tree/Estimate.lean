module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Ext.Increment.Tree.Integration
import AnomalousScaling.Ext.Increment.Tree.Level
import AnomalousScaling.Ext.Increment.Tree.Pair
import AnomalousScaling.Ext.Increment.Tree.Robust
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Split.Lemma
import AnomalousScaling.Weighted.Tree.Numerics
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import AnomalousScaling.Weighted.TreeBottom.Estimate
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# The tree estimate for observables

AZ Lemma `l.inc.tree` (`sections/14-increments.tex`): Proposition `p.wt.tree` for an observable of
windows. The maximal observable is replaced on the tree by a measurable majorant which satisfies the
one-level recursion with equality; at the bottom windows it is the majorant of the base moment
property.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- `S'*` decreases in `C_δ`. -/
theorem obsFlat_anti (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (σ : ℤ → ℝ) (ν : ℝ) {Cδ Cδ' : ℝ}
    (h : Cδ ≤ Cδ') (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) :
    obsFlat O σ Cδ' ν top w ω ≤ obsFlat O σ Cδ ν top w ω := by
  refine Finset.sup_mono_fun fun l _ ↦ iSup_mono fun u ↦ iSup_mono fun g ↦ iSup_mono fun _ ↦
    iSup_mono' fun hN ↦ ⟨le_trans ?_ hN, le_rfl⟩
  exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

/-- The majorants of the base moment property can be taken at every sample. -/
private theorem ObservableBase.pointwise {M : ABKModel d} {O : Window d → (Vec d → ℝ) → ℝ≥0∞}
    {n : ℤ} {h : ℕ} {p θ₁ Cb : ℝ} (H : ObservableBase M O n h p θ₁ Cb) {Cδ : ℝ} (hCδ : 1 ≤ Cδ)
    (top : ℤ) (w : Window d) (h1 : n + 2 ≤ w.scale) (h2 : w.scale ≤ top)
    (h3 : w.scale - n ≤ 2 * (h : ℤ) + 1) :
    ∃ F : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] F ∧
      (∀ ω, obsFlat O (sigmaBar M) Cδ M.nu top w ω ≤ F ω) ∧
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Cb ^ p * (1 + windowShellSum M.gamma top w ω / θ₁) ^ (Cb * p)) := by
  classical
  obtain ⟨F, hF, hle, hc⟩ := H top w h1 h2 h3
  let _ : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let N := toMeasurable (completedLaw M) {ω | ¬ obsFlat O (sigmaBar M) 1 M.nu top w ω ≤ F ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : completedLaw M N = 0 := (measure_toMeasurable _).trans hle
  have hae : (fun η ↦ (if η ∈ N then ⊤ else F η) ^ (2 : ℝ)) =ᵐ[completedLaw M]
      fun η ↦ F η ^ (2 : ℝ) := by
    have h0 : ∀ᵐ η ∂completedLaw M, η ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h0] with η hη
    rw [ite_eq_right hη]
  refine ⟨fun ω ↦ if ω ∈ N then ⊤ else F ω, Measurable.ite hN measurable_const hF, fun ω ↦ ?_, ?_⟩
  · refine (obsFlat_anti O _ _ hCδ top w ω).trans ?_
    dsimp only
    split_ifs with hω
    · exact le_top
    · by_contra hcon
      exact hω (subset_toMeasurable _ _ hcon)
  · filter_upwards [hc, condLExp_congr_ae (mΩ := outsideSigma M w) hae] with ω h4 h5
    rw [h5]
    exact h4

/-- The estimate at a bottom window, from the conditional second moment of the majorant. -/
private theorem obs_bottom_estimate (M : ABKModel d) {w : Window d} {top : ℤ}
    {Y F : (ℤ → ShellField d) → ℝ≥0∞} (hY : Measurable[completedSigma M] Y)
    (hF : Measurable[completedSigma M] F) {p Cb csg θ₁ CΦ Ctr : ℝ} (hp : 0 < p) (hCb : 1 ≤ Cb)
    (hcsg : 0 < csg) (hθ : 0 < θ₁) (hCΦ : 1 ≤ CΦ) (hCtr : 1 ≤ Ctr)
    (hLarge : Cb * p ≤ (3 / 2) * (csg / 128) * θ₁ ^ 2) {t R : ℝ≥0∞} (ht0 : t ≠ 0) (htop : t ≠ ⊤)
    (hR : ENNReal.ofReal (3 ^ Cb * Cb) ^ p ≤ R)
    (hcond : ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Cb ^ p * (1 + windowShellSum M.gamma top w ω / θ₁) ^ (Cb * p)))
    {J : Type*} (S : Finset J) (Ξ : J → (ℤ → ShellField d) → ℝ≥0∞) :
    ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Y η ^ p * F η) ω ≤
        (ENNReal.ofReal Ctr * t) ^ p * R *
          windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω *
          ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum M.gamma top w ω)) := by
  have hCb0 : 0 < Cb := zero_lt_one.trans_le hCb
  have hCS := wtCondLExp_holder (outsideSigma_le_completedSigma M w) (μ := completedLaw M)
    (hY.pow_const p).aemeasurable hF.aemeasurable Real.HolderConjugate.two_two
  filter_upwards [hCS, hcond] with ω hCSω hcondω
  have hx := windowShellSum_nonneg M.gamma top w ω
  have hYb : condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ (Y η ^ p) ^ (2 : ℝ)) ω ^
      (1 / 2 : ℝ) ≤ t ^ p * windowSize (completedLaw M) (outsideSigma M w) p t Y S Ξ ω := by
    have e : (fun η ↦ (Y η ^ p) ^ (2 : ℝ)) = fun η ↦ Y η ^ (2 * p) :=
      funext fun η ↦ by rw [← ENNReal.rpow_mul, mul_comm]
    have ht0' : t ^ p ≠ 0 := by
      simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
      exact ⟨fun h0 ↦ absurd h0 ht0, fun h1 ↦ absurd h1 htop⟩
    rw [e]
    exact (ENNReal.mul_div_cancel ht0' (ENNReal.rpow_ne_top_of_nonneg hp.le htop)).symm.trans_le
      (mul_le_mul_right (le_max_left _ _) _)
  have hFb : condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^
      (1 / 2 : ℝ) ≤ R * ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum M.gamma top w ω)) := by
    have hw := polynomial_le_phiWeight (csg := csg) (CΦ := CΦ) hcsg.le hθ hCΦ hCb hp.le hLarge hx
    refine hcondω.trans (le_trans ?_ (mul_le_mul_left hR _))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)
    rw [← mul_assoc, Real.rpow_mul zero_le_three, ← Real.mul_rpow hCb0.le (by positivity),
      mul_comm Cb]
  refine hCSω.trans ((mul_le_mul' hYb hFb).trans ?_)
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Ctr ^ p :=
    ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 hCtr) hp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine (le_mul_of_one_le_left' hC1).trans_eq ?_
  ring

/-- The majorant on the tree, by the number of levels above the bottom: `F` at the bottom, and the
right side of the one-level recursion above it. -/
private noncomputable def treeMajorant (h : ℕ) (p : ℝ) (c : ℝ≥0∞)
    (W : Window d → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞)
    (A F : Window d → (ℤ → ShellField d) → ℝ≥0∞) :
    ℕ → Window d → (ℤ → ShellField d) → ℝ≥0∞
  | 0, w, ω => F w ω
  | k + 1, w, ω =>
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    (c * ((∑ z ∈ s, A (childWindow h w z) ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
      ((∑ z ∈ s, W w z ω ^ p * treeMajorant h p c W A F k (childWindow h w z) ω) /
        (s.card : ℝ≥0∞)) ^ (1 / p)) ^ p

/-- AZ Lemma `l.inc.tree`, at the root of the tree and for every top: Proposition `p.wt.tree` for a
measurable majorant of `S'^♭_V`. -/
theorem exists_observable_root_estimate :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum M.gamma top w ω ^ 2))
      ∂M.P.toMeasure) ≤ 2) ∧
  ∀ {Cb : ℝ}, 1 ≤ Cb → ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    ∃ S : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] S ∧
      (∀ ω, obsFlat O σ Cδ M.nu top V ω ≤ S ω) ∧
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M V] Ξ ∧
          (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
          ∀ᵐ ω ∂completedLaw M,
            condLExp (outsideSigma M V) (completedLaw M)
              (fun η ↦ i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T V cV)
                (rootError M.nu M.gamma σ V cV s₀ rs) η ^ p * S η) ω ≤
            (ENNReal.ofReal Ctr * i.profile CX (radiusProfile Ct p γ rs)) ^ p *
              obsRobustMax M O γ θ₁ (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1) * Ξ ω *
              ENNReal.ofReal (phiWeight csg θ₁
                (4 * (1 + Csl * chiConstant d + 5 * badConstant d h)) p
                (windowShellSum γ top V ω)) := by
  intro d _ hd cstar hcstar
  obtain ⟨Csl, hsl, Cex, hex, cb, hcb, hrec⟩ := exists_observable_oneLevel d hd hcstar.1
  obtain ⟨csg, hcsg, hGauss, Hcore⟩ := tree_conditional_estimate_of_budgets 144 5 9 1 (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    d hd hcstar
  have hCtr : 1 ≤ 8 * Csl := by linarith only [hsl]
  have hCδ₀ : 1 ≤ 144 * Cex := by linarith only [hex]
  refine ⟨8 * Csl, hCtr, Csl, hsl, csg, hcsg, cb, hcb, 144 * Cex, hCδ₀, hGauss, ?_⟩
  intro Cb hCb κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨CfrS, -, hsplit⟩ := exists_weighted_child_split_of_one_le d hd hcstar hκ hs hX hδ hε
    Nstar aStar D N hN hND hE hNs hN4
  obtain ⟨CfrT, hCfrT, Hcore⟩ := Hcore hsl hex hcb le_rfl hκ hs hX hδ hε Nstar D aStar hN
  obtain ⟨CfrZ, γZ, -, hγZ, hsizes⟩ :=
    exists_weighted_conditional_sizes_of_one_le d hd hcstar.1 hκ.1 hs
      (ε₀ := ε₀) ⟨hε.1, hε.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hX) D aStar
  refine ⟨max CfrT (max CfrS CfrZ), le_max_of_le_left hCfrT, ?_⟩
  intro Cδ cT Ct hCδ hcT hCt
  have hCtT : CfrT ≤ Ct := (le_max_left ..).trans hCt
  have hCtS : CfrS ≤ Ct := (le_max_left ..).trans ((le_max_right ..).trans hCt)
  have hCtZ : CfrZ ≤ Ct := (le_max_right ..).trans ((le_max_right ..).trans hCt)
  have hCδ1 := hCδ₀.trans hCδ
  have hCt0 : 0 < Ct := zero_lt_one.trans_le (hCfrT.trans hCtT)
  obtain ⟨C', b', cS, hC', hb', hcS, hsplit⟩ := hsplit hCtS ⟨hcT.1, hcT.2.trans hcb.2⟩ hcb
  obtain ⟨cR, hcR, Hcore⟩ := Hcore hCδ hcT hCtT ⟨hcsg, le_rfl⟩ hC' hb'
  obtain ⟨γH, hγH, _, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  obtain ⟨γN, hγN, hnum⟩ := exists_tree_numerics_of_budgets (K := 5) (D := 144) (C' := 1) (b' := 1)
    d hκ.1 hcstar.1 hcT.1 hcsg hsl hex hCb one_pos one_pos (by norm_num) le_rfl (by norm_num) hCδ
  refine ⟨min cR cS, ⟨lt_min hcR.1 hcS.1, (min_le_left _ _).trans hcR.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γT, hγT, Hcore⟩ := Hcore c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γS, hγS, hsplit⟩ := hsplit c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  have hc1 : c ≤ 1 := hc.2.trans ((min_le_left _ _).trans hcR.2)
  refine ⟨min γT (min γS (min γZ (min γN γH))), ⟨lt_min hγT.1 (lt_min hγS.1 (lt_min hγZ.1
    (lt_min hγN.1 hγH))), (min_le_left _ _).trans hγT.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase b V hV cV top T hroot hT htop σ θ₁ rs
  obtain ⟨hγT', hγS', hγZ', hγN', hγH'⟩ : γ ≤ γT ∧ γ ≤ γS ∧ γ ≤ γZ ∧ γ ≤ γN ∧ γ ≤ γH := by
    simpa only [le_min_iff] using hr.2.1
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpi : (1 / p) * p = 1 := one_div_mul_cancel hp0.ne'
  have hγ : 0 < γ := hr.1
  obtain ⟨hhex, hhpos, _, hθ, _, _, hΦ, _, _, hLarge, _⟩ :=
    hnum hγ hγN' hp hc.1.le hc1 hr.2.2.2 hh (ς := 0) le_rfl (by positivity)
  have hgeom := hheight γ hγ hγH' h hh
  obtain rfl : M.gamma = γ := hM.1
  -- the scales of the windows of the tree
  have hscale (w : Window d) (hw : IsTreeWindow n h r V w) : n + 2 ≤ w.scale ∧ w.scale ≤ top :=
    (hw.scale_bounds hV).imp_right htop.trans'
  have hm (l : ℤ) (x : Vec d) (i k : Fin d) : Measurable fun ω ↦ coeffField M.nu l ω x i k :=
    (measurable_apply_entry x i k).comp (measurable_coeffField M.nu l)
  -- the majorants at the bottom
  have hF : ∀ w : Window d, ∃ F : (ℤ → ShellField d) → ℝ≥0∞,
      n + 2 ≤ w.scale → w.scale ≤ top → w.scale - n ≤ 2 * (h : ℤ) + 1 →
      Measurable[completedSigma M] F ∧ (∀ ω, obsFlat O σ Cδ M.nu top w ω ≤ F ω) ∧
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Cb ^ p * (1 + windowShellSum M.gamma top w ω / θ₁) ^ (Cb * p)) := fun w ↦ by
    by_cases H : n + 2 ≤ w.scale ∧ w.scale ≤ top ∧ w.scale - n ≤ 2 * (h : ℤ) + 1
    · obtain ⟨F, H'⟩ := hbase.pointwise hCδ1 top w H.1 H.2.1 H.2.2
      exact ⟨F, fun _ _ _ ↦ H'⟩
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ H⟩
  choose F hF using hF
  let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
  let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
  let W (w : Window d) (z : Fin d → ℤ) (ω : ℤ → ShellField d) := ENNReal.ofReal
    (recursionWeight M.nu σ M.gamma cstar cT cb ε h top w (childWindow h w z) ω)
  let A := obsFlatAffine O M.nu top
  let maj := treeMajorant h p (ENNReal.ofReal Csl) W A F
  let S (w : Window d) := maj ((w.scale - bottomScale n h r b) / h).toNat w
  let R := obsRobustMax M O M.gamma θ₁ (3 ^ Cb * Cb) n h r p
  -- a window of the tree is `k` levels above the bottom
  have hlevel (w : Window d) (hw : IsTreeWindow n h r V w) : ∃ k : ℕ,
      w.scale = bottomScale n h r b + k * h ∧ S w = maj k w := by
    obtain ⟨⟨j, hjm, _, hj⟩, _⟩ := hw.exists_scale hV
    have e : w.scale = bottomScale n h r b + ((j - min b 1 : ℕ) : ℤ) * h := by
      rw [hj, bottomScale, residueScale, residueScale, Nat.cast_sub hjm]
      ring
    refine ⟨j - min b 1, e, ?_⟩
    have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast hhpos.ne'
    change maj ((w.scale - bottomScale n h r b) / h).toNat w = _
    rw [e, add_sub_cancel_left, Int.mul_ediv_cancel _ hh0, Int.toNat_natCast]
  have hbotgap (w : Window d) (hbot : w.scale = bottomScale n h r b) :
      w.scale - n ≤ 2 * (h : ℤ) + 1 := by
    rw [hbot, bottomScale, residueScale]
    have H : ((min b 1 : ℕ) : ℤ) * h ≤ 1 * (h : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right b 1) (by positivity)
    omega
  have hchild (w : Window d) (hw : IsTreeWindow n h r V w) (k : ℕ)
      (hk : w.scale = bottomScale n h r b + (k + 1 : ℕ) * h) : n + 2 ≤ w.scale - h ∧
      ∀ z ∈ cellIndex d 0 h, IsTreeWindow n h r V (childWindow h w z) ∧
        (childWindow h w z).scale = bottomScale n h r b + k * h := by
    obtain ⟨⟨j, hjm, hjb, hj⟩, _⟩ := hw.exists_scale hV
    have hkj : j = min b 1 + (k + 1) := by
      have h1 : ((min b 1 + (k + 1) : ℕ) : ℤ) * h = j * (h : ℤ) := by
        rw [hj, bottomScale, residueScale, residueScale] at hk
        push_cast at hk ⊢
        linarith only [hk]
      exact_mod_cast (mul_right_cancel₀ (by exact_mod_cast hhpos.ne' : (h : ℤ) ≠ 0) h1).symm
    have hks : w.scale - h = bottomScale n h r b + k * h := by
      rw [hk]
      push_cast
      ring
    refine ⟨?_, fun z hz ↦ ⟨.child (a := j) hw (by omega) hj hz, hks⟩⟩
    rw [hks, bottomScale, residueScale]
    have h1 : (0 : ℤ) ≤ ((min b 1 : ℕ) : ℤ) * h := by positivity
    have h2 : (0 : ℤ) ≤ (k : ℤ) * h := by positivity
    omega
  have hAm (w : Window d) (hw : n + 2 ≤ w.scale) : Measurable[completedSigma M] (A w) :=
    (hO.measurable_obsFlatAffine M.nu_pos hw fun L _ x _ j k ↦ hm L x j k).mono
      (pi_le_completedSigma M) le_rfl
  have hWm (w : Window d) (z : Fin d → ℤ) (hz : z ∈ cellIndex d 0 h) :
      Measurable[completedSigma M] (W w z) := by
    classical
    have hx (top' : ℤ) (v : Window d) :
        Measurable[completedSigma M] (windowShellSum M.gamma top' v) :=
      (measurable_windowShellSum_outsideSigma M M.gamma top' v).mono
        (outsideSigma_le_completedSigma M v) le_rfl
    have hb : MeasurableSet[completedSigma M] (badEvent M.nu σ cb h (childWindow h w z)) :=
      sigmaLE_le_completedSigma M _ _ _
        (measurableSet_badEvent M M.nu_pos (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) cb hz)
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    refine Measurable.ennreal_ofReal (Measurable.const_add (Measurable.const_mul
      (((Measurable.ite (measurableSet_lt measurable_const (hx _ _)) measurable_const
        measurable_const).add (Measurable.ite (measurableSet_lt measurable_const (hx _ _))
          measurable_const measurable_const)).add
            (Measurable.ite hb measurable_const measurable_const)) _) _)
  have hmaj : ∀ (k : ℕ) (w : Window d), IsTreeWindow n h r V w →
      w.scale = bottomScale n h r b + k * h →
      Measurable[completedSigma M] (maj k w) ∧
        ∀ ω, obsFlat O σ Cδ M.nu top w ω ≤ maj k w ω := by
    intro k
    induction k with
    | zero =>
      intro w hw hk
      have hbot : w.scale = bottomScale n h r b := by simpa using hk
      have H := hF w (hscale w hw).1 (hscale w hw).2 (hbotgap w hbot)
      exact ⟨H.1, H.2.1⟩
    | succ k ih =>
      intro w hw hk
      obtain ⟨hn, hc'⟩ := hchild w hw k hk
      have hz' {z} (hz : z ∈ children) : z ∈ cellIndex d 0 h := (Set.Finite.mem_toFinset _).1 hz
      refine ⟨?_, fun ω ↦ ?_⟩
      · refine ((((children.measurable_fun_sum fun z hz ↦ hAm _ hn).div_const _).pow_const
          _).const_mul _ |>.add (((children.measurable_fun_sum fun z hz ↦
            ((hWm w z (hz' hz)).pow_const p).mul (ih _ (hc' z (hz' hz)).1 (hc' z (hz' hz)).2).1).div_const
              _).pow_const _)).pow_const p
      · have H := hrec hκ ⟨hγ, hγT'.trans hγT.2⟩ hp M hM hCδ1 hcT hh hhex hgeom hO (top := top) w hn
          (hscale w hw).2 ω
        have H' := ENNReal.rpow_le_rpow H hp0.le
        rw [← ENNReal.rpow_mul, hpi, ENNReal.rpow_one] at H'
        refine H'.trans (ENNReal.rpow_le_rpow (add_le_add le_rfl (ENNReal.rpow_le_rpow
          (ENNReal.div_le_div_right (Finset.sum_le_sum fun z hz ↦ mul_le_mul_right
            ((ih _ (hc' z (hz' hz)).1 (hc' z (hz' hz)).2).2 ω) _) _) (one_div_pos.2 hp0).le)) hp0.le)
  have hSprop (w : Window d) (hw : IsTreeWindow n h r V w) :
      Measurable[completedSigma M] (S w) ∧ ∀ ω, obsFlat O σ Cδ M.nu top w ω ≤ S w ω := by
    obtain ⟨k, hk, hS⟩ := hlevel w hw
    rw [hS]
    exact hmaj k w hw hk
  -- the decompositions
  obtain ⟨ς, hς0, hς, hsplit⟩ := hsplit ⟨hr.1, hγS', hr.2.2⟩ h hh
  have hsplit := hsplit M hM hrot
  choose E hE using fun w z i k ↦ wtChildren_decomposition hN M h n r b V hV cV T hroot hT
    M.gamma ς cb θ₁ rs (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal (4 * p))
    (fun w cw hw z hz hzT hn i hi ha ↦ (hsplit T w cw hw n hn z hz hzT i hi ha).2.2) w z i k
  have hE' (w) (hw) (hbot) (z) (hz) (i) (hi) (ha) (k) := hE w z i k hw hbot hz hi ha
  have Hest := Hcore ⟨hr.1, hγT', hr.2.2⟩ hp M hM hrot h hh ς hς0 hς n r hrh b V hV cV top T
    hroot hT htop S A R (fun a a' haa' ↦ ?_) (fun v hv ↦ ⟨(hSprop v hv).1, hAm v (hscale v hv).1⟩)
    (fun v hv ω ↦ ?_) (fun w _ z hz a ha hva U hU ↦ ?_) (fun w hw hbot ω ↦ ?_)
    (fun w hw hbot a i Ξ ↦ ?_) E hE' V .root b hV
  · have hcut : treeCutoff h V cV V = cV := ite_eq_left rfl
    simp only [hcut] at Hest
    refine ⟨S V, (hSprop V .root).1, (hSprop V .root).2, fun i hi ha ↦ ⟨_, ?_, ?_, Hest i hi ha⟩⟩
    · exact measurable_windowSize _ _ _ _ _ fun z _ ↦
        measurable_childSize _ inf_le_left _ _ _ _ _ _ _
    · have hbound (z) (hz : z ∈ if V.scale = bottomScale n h r b then ∅ else children) :
          V.scale ≠ bottomScale n h r b ∧ z ∈ cellIndex d 0 h := by
        split_ifs at hz with hbot
        · simp at hz
        · exact ⟨hbot, (Set.Finite.mem_toFinset _).1 hz⟩
      have H := (hsizes hc1 ⟨hr.1, hγZ', hr.2.2⟩ M hM hrot hcT.1 hCtZ h hh T V
        (treeCutoff h V cV V) (hcut.symm ▸ hroot.1) i hi ha (ENNReal.ofReal ς)
        (childWeightBound d M.gamma h) (if V.scale = bottomScale n h r b then ∅ else children) id
        (fun z k ↦ E V z i k)
        (fun z hz k ↦ (hE' V .root (hbound z hz).1 z (hbound z hz).2 i hi ha k).1)
        (fun z hz k ↦ (hE' V .root (hbound z hz).1 z (hbound z hz).2 i hi ha k).2)).1
      simpa only [hcut] using H
  · exact max_le_max le_rfl (Finset.sup_mono (Finset.Icc_subset_Icc_right haa'))
  · have h1 : obsFlatAffine O M.nu top v ω ≤
        ENNReal.ofReal (chiConstant d) ^ p * obsFlat O σ Cδ M.nu top v ω :=
      Finset.sup_le fun l hl ↦ (hO.obsAffine_le_obsMaximal hp0 (hscale v hv).1 σ Cδ _).trans
        (mul_le_mul_right (Finset.le_sup (f := fun l ↦ obsMaximal O σ Cδ v (coeffField M.nu l ω)) hl) _)
    exact h1.trans (mul_le_mul_right ((hSprop v hv).2 ω) _)
  · have hva' : w.scale - (h : ℤ) = residueScale n h r a := hva
    have hnv : n + 2 ≤ w.scale - (h : ℤ) := by
      have h1 : (0 : ℤ) ≤ a * (h : ℤ) := mul_nonneg (by omega) (by positivity)
      rw [hva', residueScale]
      omega
    have hR : obsRobustMean M O M.gamma θ₁ (w.scale - h) ≤ R a := by
      rw [hva']
      exact (Finset.le_sup (f := fun a' ↦ obsRobustMean M O M.gamma θ₁ (residueScale n h r a'))
        (Finset.mem_Icc.2 ⟨ha, le_rfl⟩)).trans (le_max_right _ _)
    filter_upwards [hO.condLExp_obsFlatAffine_le M hM.2.2 hrot M.gamma θ₁ top hnv hgeom hz hU]
      with ω hω
    exact hω.trans (mul_le_mul_left hR _)
  · obtain ⟨k, hk, hS⟩ := hlevel w hw
    obtain _ | k := k
    · exact absurd (by simpa using hk) hbot
    obtain ⟨hn, hc'⟩ := hchild w hw k hk
    have hS' (z) (hz : z ∈ children) : S (childWindow h w z) = maj k (childWindow h w z) := by
      obtain ⟨k', hk', hS'⟩ := hlevel _ (hc' z ((Set.Finite.mem_toFinset _).1 hz)).1
      have h1 := (hc' z ((Set.Finite.mem_toFinset _).1 hz)).2
      have h2 : (k : ℤ) * h = k' * h := add_left_cancel (h1.symm.trans hk')
      have h3 : k = k' := by
        exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hhpos.ne' : (h : ℤ) ≠ 0) h2
      rw [hS', h3]
    rw [hS]
    change (_ ^ p) ^ (1 / p) ≤ _
    rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
    refine le_of_eq (congrArg₂ _ rfl (congrArg (fun x : ℝ≥0∞ ↦ (x / (children.card : ℝ≥0∞)) ^ p⁻¹)
      (Finset.sum_congr rfl fun z hz ↦ ?_)))
    rw [hS' z hz]
  · obtain ⟨k, hk, hS⟩ := hlevel w hw
    have hk0 : k = 0 := by
      have h1 : (k : ℤ) * h = 0 := by linarith only [hk, hbot]
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast hhpos.ne')
    subst hk0
    have H := hF w (hscale w hw).1 (hscale w hw).2 (hbotgap w hbot)
    have ht := wtProfile_ne_zero_ne_top i CX hCt0 hp0 hγ rs
    have hcut : w.scale ≤ treeCutoff h V cV w := by
      unfold treeCutoff
      split_ifs with e
      · exact e ▸ hroot.1
      · exact le_add_of_nonneg_right (Int.natCast_nonneg h)
    rw [hS]
    exact obs_bottom_estimate M
      ((measurable_pureFactor M M.nu_pos M.gamma (σbar := σ)
        (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T w hcut s₀ rs i).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl) H.1 hp0 hCb hcsg hθ hΦ hCtr hLarge ht.1 ht.2
      (le_max_left _ _) H.2.2 ∅ Ξ

end AnomalousScaling.Weighted
