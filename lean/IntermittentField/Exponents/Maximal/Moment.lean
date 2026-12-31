module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Weights.Bounds
import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.RobustMaxRoot
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Split.Lemma
import AnomalousScaling.Weighted.Tree.Estimate
import AnomalousScaling.Weighted.Tree.ShellWeight
import IntermittentField.Block.Objects.Scales
import IntermittentField.Frozen.structureFn_almost_monotone
import IntermittentField.Frozen.structureFn_eq_structureFunction
import Mathlib.Tactic.Positivity

/-!
# The mean of the maximal observable

`sections/08-exponents.tex:140–154`, fact (M2).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- Integrate the empty-index AZ tree bound and replace its robust maximum by the
structure moment. The integration uses only order at least one. -/
private theorem exmax_moments {d : ℕ} [NeZero d] {M : ABKModel d} {w : Window d}
    {p Ctr Cr Cδ : ℝ} {e' : Vec d} {n top : ℤ} (hn : n + 2 ≤ w.scale)
    (hp₁ : 1 ≤ p) (hCtr : 1 ≤ Ctr) (hCr : 1 ≤ Cr)
    {R Sfn : ℝ≥0∞} (hR : R ≤ ENNReal.ofReal (Cr ^ p) * Sfn)
    {Ξ Φ : (ℤ → ShellField d) → ℝ≥0∞}
    (hΞm : Measurable[completedSigma M] Ξ) (hΦm : Measurable[completedSigma M] Φ)
    (hΞ₂ : ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8)
    (hΦ₄ : ∫⁻ ω, Φ ω ^ (4 : ℝ) ∂completedLaw M ≤ 81)
    (hcond : ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M w) (completedLaw M) (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) ω ≤
        ENNReal.ofReal Ctr ^ p * R * Ξ ω * Φ ω) :
    (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top w ω ∂M.P.toMeasure) ≤ ENNReal.ofReal ((9 * Ctr * Cr) ^ p) * Sfn ∧
    (∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M w) (completedLaw M) (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) ω ≤
        ENNReal.ofReal ((9 * Ctr * Cr) ^ p) * Sfn * Ξ ω * Φ ω) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hflat : Measurable (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) :=
    measurable_flatObservable M.nu_pos _ _ e' hn hp₀.le fun l _ x _ i j ↦
      (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)
  have hU := outsideSigma_le_completedSigma M w
  have hΦ₂ : ∫⁻ ω, Φ ω ^ (2 : ℝ) ∂completedLaw M ≤ 9 := by
    have hcs := @ENNReal.lintegral_mul_le_Lp_mul_Lq _ (completedSigma M) (completedLaw M) 2 2 Real.HolderConjugate.two_two _ _
      (hΦm.pow_const (2 : ℝ)).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hcs
    simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num] at hcs
    refine hcs.trans ((ENNReal.rpow_le_rpow hΦ₄ (by norm_num)).trans_eq ?_)
    rw [show (81 : ℝ≥0∞) = (9 : ℝ≥0∞) ^ (2 : ℝ) by norm_num [ENNReal.rpow_ofNat],
      ← ENNReal.rpow_mul]
    norm_num
  have hprod : ∫⁻ ω, Ξ ω * Φ ω ∂completedLaw M ≤ 9 := by
    refine (@ENNReal.lintegral_mul_le_Lp_mul_Lq _ (completedSigma M) (completedLaw M) 2 2 Real.HolderConjugate.two_two _ _
      hΞm.aemeasurable hΦm.aemeasurable).trans ?_
    have h9 (x : ℝ≥0∞) (hx : x ≤ 9) : x ^ (1 / 2 : ℝ) ≤ 3 := by
      rw [show (3 : ℝ≥0∞) = (9 : ℝ≥0∞) ^ (1 / 2 : ℝ) by
        rw [show (9 : ℝ≥0∞) = (3 : ℝ≥0∞) ^ (2 : ℝ) by norm_num [ENNReal.rpow_ofNat],
          ← ENNReal.rpow_mul]
        norm_num]
      exact ENNReal.rpow_le_rpow hx (by norm_num)
    exact (mul_le_mul' (h9 _ (hΞ₂.trans (by norm_num))) (h9 _ hΦ₂)).trans (by norm_num)
  have hC : ENNReal.ofReal Ctr ^ p * ENNReal.ofReal (Cr ^ p) * 9 ≤
      ENNReal.ofReal ((9 * Ctr * Cr) ^ p) := by
    have h9 : (9 : ℝ≥0∞) ≤ ENNReal.ofReal ((9 : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_one 9).ge.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₁))
    refine (mul_le_mul' le_rfl h9).trans_eq ?_
    have h9p := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 9) p
    have ht := zero_le_one.trans hCtr
    rw [Real.mul_rpow (by positivity : 0 ≤ 9 * Ctr) (zero_le_one.trans hCr),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) ht,
      ENNReal.ofReal_mul (mul_nonneg h9p (Real.rpow_nonneg ht _)),
      ENNReal.ofReal_mul h9p, ENNReal.ofReal_rpow_of_nonneg ht hp₀.le]
    ac_rfl
  have hCS : ENNReal.ofReal Ctr ^ p * R * 9 ≤ ENNReal.ofReal ((9 * Ctr * Cr) ^ p) * Sfn := by
    calc
      _ ≤ ENNReal.ofReal Ctr ^ p * (ENNReal.ofReal (Cr ^ p) * Sfn) * 9 :=
        mul_le_mul' (mul_le_mul' le_rfl hR) le_rfl
      _ = (ENNReal.ofReal Ctr ^ p * ENNReal.ofReal (Cr ^ p) * 9) * Sfn := by ac_rfl
      _ ≤ _ := mul_le_mul' hC le_rfl
  refine ⟨?_, ?_⟩
  · rw [← wtChildren_lintegral_completedLaw M hflat, ← lintegral_condLExp hU]
    calc
      _ ≤ ∫⁻ ω, (ENNReal.ofReal Ctr ^ p * R) * (Ξ ω * Φ ω) ∂completedLaw M :=
        lintegral_mono_ae (hcond.mono fun ω hω ↦ hω.trans_eq (mul_assoc ..))
      _ ≤ (ENNReal.ofReal Ctr ^ p * R) * 9 := by
        rw [lintegral_const_mul _ (show Measurable[completedSigma M]
          (fun ω ↦ Ξ ω * Φ ω) from hΞm.mul hΦm)]
        exact mul_le_mul' le_rfl hprod
      _ ≤ _ := hCS
  · exact hcond.mono fun ω hω ↦ hω.trans (mul_le_mul' (mul_le_mul'
      ((le_mul_of_one_le_right' (by norm_num)).trans hCS) le_rfl) le_rfl)

private theorem exmax_moments_admissible (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {csgG : ℝ} (hcsgG : 0 < csgG)
    (hGaussian : ∀ (M : ABKModel d) (w : Window d) (top : ℤ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (csgG * windowShellSum M.gamma top w ω ^ 2)) ∂M.P.toMeasure ≤ 2) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ cT > (0 : ℝ), ∀ Cδ ≥ Cδ₀,
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale) (top : ℤ) (V : Window d), V.scale ≤ top →
      let h := (blockLength κ γ).toNat
      (V = w ∨ (n + 2 + (h : ℤ) ≤ w.scale ∧
        ∃ z ∈ cellIndex d 0 h, w = childWindow h V z)) →
          let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n hn
      let φ := phiWeight csgG (thetaOne cT cstar γ h)
        (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
      (∫⁻ ω, flat ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω * ENNReal.ofReal (φ (windowShellSum γ top w ω))) ∧
        ∀ z ∈ cellIndex d 0 h, w = childWindow h V z →
          outsideSigma M V ≤ outsideSigma M w ∧
          ∀ᵐ ω ∂completedLaw M,
            condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  classical
  obtain ⟨Ctr, hCtr, Csl, hCsl, cbT, hcbT, Cδ₀, hCδ₀, csgT, hcsgT, htree⟩ :=
    p_wt_tree d hd hcstar hκ
  obtain ⟨Cr, hCr, cbR, hcbR, hrob⟩ :=
    AnomalousScaling.Exports.robustMax_pred_le_structureFunction d hd hcstar hκ
  let csg := min csgT csgG
  let cT := min cbT cbR
  have hcsg : 0 < csg := lt_min hcsgT hcsgG
  have hcT : 0 < cT := lt_min hcbT.1 hcbR.1
  let s₀ : ℝ := 1 / 32
  have hs₀ : s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32) := by norm_num [s₀]
  let Estar := splitRareExponent d 1 0
  obtain ⟨N, hNs, hN4⟩ := leaf_choose_threshold_power (κ := κ) (E := Estar) hs₀.1
  obtain ⟨CfrT, -, htree⟩ := htree hs₀ (CX := 1) le_rfl (δcnt := 1) (by norm_num)
    (ε₀ := 1 / 4) (by norm_num) 1 (2 * N) 0 le_rfl
  obtain ⟨CfrS, -, hsplit⟩ := exists_weighted_child_split d hd hcstar hκ hs₀ (CX := 1) le_rfl
    (δcnt := 1) (by norm_num) (ε₀ := 1 / 4) (by norm_num) 1 0 (2 * N) N le_rfl le_rfl
    (Estar := Estar) le_rfl hNs hN4
  obtain ⟨CfrZ, γZ, -, hγZ, hsizes⟩ := exists_weighted_conditional_sizes d hd hcstar.1 hκ.1
    hs₀ (ε₀ := 1 / 4) (by norm_num) (δcnt := 1) (by norm_num) (CX := 1) zero_le_one (2 * N) 0
  let Ct := max CfrT (max CfrS CfrZ)
  have hcT₁ : cT ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcT, (min_le_left ..).trans hcbT.2⟩
  obtain ⟨C', b', cS, hC', hb', hcS, hsplit⟩ := hsplit
    ((le_max_left ..).trans (le_max_right ..) : CfrS ≤ Ct) hcT₁ hcbT
  obtain ⟨cR, hcR, hrob⟩ := hrob cT ⟨hcT, min_le_right ..⟩
  obtain ⟨γW, hγW, hweight⟩ := wtChildren_weight_moment d hcstar.1 hκ.1 hcT hcsg hCsl
  obtain ⟨cA, γA, _, HA, hcA, _, hγA, _, -, hHA, ham⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  obtain ⟨γH, hγH, hγH₁, hheight⟩ :=
    AnomalousScaling.Range.exists_block_length_threshold hκ.1 (HA * 2) one_pos 0 one_pos
  refine ⟨9 * Ctr * Cr, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hCtr) hCr, Cδ₀, hCδ₀, Csl, hCsl, cT, hcT, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨cT₀, hcT₀, htree⟩ := htree hCδ (cT := cT) ⟨hcT, min_le_left ..⟩
    (Ct := Ct) (le_max_left ..) (csg := csg) ⟨hcsg, min_le_left ..⟩ hC' hb'
  let c := min (min cT₀ cS) (min cR cA)
  have hc : c ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min (lt_min hcT₀.1 hcS.1) (lt_min hcR.1 hcA), (min_le_left ..).trans
      ((min_le_left ..).trans hcT₀.2)⟩
  obtain ⟨γT, hγT, htree⟩ := htree c ⟨hc.1, (min_le_left ..).trans (min_le_left ..)⟩
  obtain ⟨γS, hγS, hsplit⟩ := hsplit c ⟨hc.1, (min_le_left ..).trans (min_le_right ..)⟩
  obtain ⟨γR, hγR, hrob⟩ := hrob c ⟨hc.1, (min_le_right ..).trans (min_le_left ..)⟩
  let γ₀ := min (min (min γT γS) γR) (min (min γZ γW) (min γA γH))
  have hγ₀ : γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) := by
    refine ⟨lt_min (lt_min (lt_min hγT.1 hγS.1) hγR.1)
      (lt_min (lt_min hγZ.1 hγW) (lt_min hγA hγH)), ?_⟩
    exact (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans hγH₁))
  obtain ⟨γgeom, hγgeom, _, hgeom⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  refine ⟨c, hc, min γ₀ γgeom, ⟨lt_min hγ₀.1 hγgeom, (min_le_left ..).trans hγ₀.2⟩, ?_⟩
  intro γ p hrange M hM hrot n hmol e' he' w hn top V htop h hV flat Sfn φ
  have hr : (γ, p) ∈ admissibleRange κ c γ₀ :=
    ⟨hrange.1, hrange.2.1.trans (min_le_left ..), hrange.2.2⟩
  have hp := hr.2.2.1
  have hp₀ : 0 < p := zero_lt_two.trans_le hp
  have hp₁ : 1 ≤ p := one_le_two.trans hp
  have hr' (g : ℝ) (hg : γ₀ ≤ g) : (γ, p) ∈ admissibleRange κ c g :=
    ⟨hr.1, hr.2.1.trans hg, hr.2.2⟩
  have hγT' : γ₀ ≤ γT := (min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))
  have hγS' : γ₀ ≤ γS := (min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hγR' : γ₀ ≤ γR := (min_le_left ..).trans (min_le_right ..)
  have hγZ' : γ₀ ≤ γZ := (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  have hγW' : γ₀ ≤ γW := (min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hγA' : γ ≤ γA := hr.2.1.trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..)))
  have hγH' : γ ≤ γH := hr.2.1.trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..)))
  let H := blockLength κ γ
  have hH₀ : 0 ≤ H := Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hh : (h : ℤ) = H := Int.toNat_of_nonneg hH₀
  have hlarge := (hheight γ hr.1 hγH' h hh).1
  rw [← Int.cast_natCast, hh] at hlarge
  have hH₂ : (2 : ℝ) ≤ H := by linarith only [hlarge, hHA]
  have hH : 0 < H := by exact_mod_cast (show (0 : ℝ) < H by linarith only [hH₂])
  have hHmodel : blockLength κ M.gamma = H := congrArg (blockLength κ) hM.1
  obtain ⟨r, b, -, hw, -, -⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hH (by simpa using hn)
  have hw' : w.scale = residueScale n h r b := by rw [hh]; exact hw
  have hrootData : ∃ B : ℕ, V.scale = residueScale n h r B ∧
      IsTreeWindow n h r V w := by
    rcases hV with rfl | ⟨hwdeep, z, hz, he⟩
    · exact ⟨b, hw', .root⟩
    have hb : 1 ≤ b := by
      by_contra hb
      have hb₀ : b = 0 := by omega
      have hrlt : (r.val : ℤ) < h := by exact_mod_cast r.isLt
      rw [hw', hb₀] at hwdeep
      simp only [residueScale, Nat.cast_zero, zero_mul, add_zero] at hwdeep
      omega
    have hscale : w.scale = V.scale - (h : ℤ) := congrArg Window.scale he
    have hv : V.scale = residueScale n h r ((b + 1 : ℕ) : ℤ) := by
      rw [hw', residueScale] at hscale
      push_cast [residueScale]
      rw [add_mul, one_mul]
      omega
    refine ⟨b + 1, hv, ?_⟩
    rw [he]
    exact .child .root (by exact_mod_cast (show 2 ≤ b + 1 by omega)) hv hz
  obtain ⟨B, hv, htreew⟩ := hrootData
  have hrh : (r : ℕ) < h := r.isLt
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hv
  obtain ⟨ς, hς₀, hς, hsplit⟩ := hsplit (hr' γS hγS') h hh
  have htree := htree (hr' γT hγT') M hM hrot h hh ς hς₀ hς n r hrh e' he' B V hv
    V.scale top T hroot hT htop
  dsimp only at htree
  let θ := thetaOne cT cstar γ h
  let rs := rStar cT cstar γ h
  let ρ := radiusProfile Ct p γ rs
  let i : PureIndex RootAtom := ⟨0, []⟩
  choose F hF using fun v z j k ↦ wtChildren_decomposition le_rfl M h n r B V hv V.scale
    T hroot hT γ ς cbT θ rs ρ (ENNReal.ofReal (4 * p))
    (fun v cv hv z hz hzT hnv j hj ha ↦ (hsplit M hM hrot T v cv hv n hnv z hz hzT j hj ha).2.2)
    v z j k
  let S : Finset (Fin d → ℤ) := if w.scale = bottomScale n h r B then ∅ else
    (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
  let Ξ := windowSize (completedLaw M) (outsideSigma M w) p 1 (fun _ ↦ 1) S fun z ↦
    childSize (completedLaw M) (outsideSigma M w) p 1 ρ (ENNReal.ofReal ς) 1
      (childWeightBound d γ h) (F w z i)
  let Φ := fun ω ↦ ENNReal.ofReal (phiWeight csg θ
    (phiCoefficient Csl (chiConstant d) (badConstant d h)) p (windowShellSum γ top w ω))
  let R := robustMax M M.nu γ θ n h r e' p ((b : ℤ) - 1)
  have hi : i.factors.length ≤ 2 * N := Nat.zero_le _
  have hai : i.rate ≤ 0 := le_rfl
  have hEval (f : (ℤ → ShellField d) → ℝ≥0∞)
      (g : RootAtom × ℕ → (ℤ → ShellField d) → ℝ≥0∞) : i.eval f g = fun _ ↦ 1 := by
    funext ω
    simp [i, PureIndex.eval]
  have hProfile : i.profile 1 (radiusProfile Ct p γ (rStar cT cstar γ h)) = 1 := by
    simp [i, PureIndex.profile]
  have hcond : ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
        ENNReal.ofReal Ctr ^ p * R * Ξ ω * Φ ω := by
    simpa only [hEval, hProfile,
      Ξ, S, Φ, R, θ, rs, ρ, flat, Pi.one_apply, ENNReal.one_rpow, one_mul, mul_one] using
      htree F (fun v hv hbot z hz j hj ha k ↦ hF v z j k hv hbot hz hj ha) w htreew b hw' i hi hai
  have hS (z : Fin d → ℤ) (hz : z ∈ S) :
      w.scale ≠ bottomScale n h r B ∧ z ∈ cellIndex d 0 h := by
    dsimp only [S] at hz
    split_ifs at hz with hbot
    · simp at hz
    · exact ⟨hbot, (Set.Finite.mem_toFinset _).1 hz⟩
  have hcut : w.scale ≤ treeCutoff h V V.scale w := by
    by_cases hwV : w = V
    · simp [treeCutoff, hwV]
    · simp [treeCutoff, hwV]
  have hΞ₂ : (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
      ∀ (v : Window d), ∀ z ∈ cellIndex d 0 h, w = childWindow h v z →
        treeCutoff h V V.scale w = v.scale → ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M v) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
    have hb (z) (hz : z ∈ S) (k) := hF w z i k htreew (hS z hz).1 (hS z hz).2 hi hai
    have h := hsizes hc.2 (hr' γZ hγZ') M hM hrot hcT
      ((le_max_right ..).trans (le_max_right ..) : CfrZ ≤ Ct) h hh T w
      (treeCutoff h V V.scale w) hcut i hi hai (ENNReal.ofReal ς) (childWeightBound d γ h)
      S id (fun z k ↦ F w z i k) (fun z hz k ↦ (hb z hz k).1) (fun z hz k ↦ (hb z hz k).2)
    simpa only [hEval, hProfile, Ξ] using h
  have hU := outsideSigma_le_completedSigma M w
  have hX := (measurable_windowShellSum_outsideSigma M γ top w).mono hU le_rfl
  have hΦm : Measurable[completedSigma M] Φ :=
    (measurable_tree_phiWeight M w γ csg θ _ p top).mono hU le_rfl
  have hΞout : Measurable[outsideSigma M w] Ξ :=
    measurable_windowSize _ _ _ _ _ fun z _ ↦
      measurable_childSize (completedLaw M) inf_le_left _ _ _ _ _ _ _
  have hΞm := hΞout.mono hU le_rfl
  have hG : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum γ top w ω ^ 2))
      ∂completedLaw M ≤ 2 := by
    obtain rfl : M.gamma = γ := hM.1
    have hm : Measurable (windowShellSum M.gamma top w) :=
      measurable_windowShellSum _ (ω := id) fun k _ ↦
        (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    rw [wtChildren_lintegral_completedLaw M (((hm.pow_const 2).const_mul csg).exp.ennreal_ofReal)]
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)))).trans (hGaussian M w top)
  have hΦ₄ : ∫⁻ ω, Φ ω ^ (4 : ℝ) ∂completedLaw M ≤ 81 :=
    hweight hc.2 (hr' γW hγW') h hh hX (windowShellSum_nonneg _ _ _) hG
  have hbridge (l : ℤ) (hl : n + 2 ≤ l) :=
    structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hr.1, hr.2.1.trans hγ₀.2⟩ M hM hrot
      n e' e' he' he' p hp l hl
  have hpA := hr.2.2.2.trans (mul_le_mul_of_nonneg_right
    ((min_le_right ..).trans (min_le_right ..) : c ≤ cA) (Real.rpow_nonneg (mul_nonneg hr.1.le (by exact_mod_cast hH₀ : (0 : ℝ) ≤ H)) _))
  obtain ⟨hfin, hmono, htwo⟩ := ham 1 zero_le_one γ hr.1 hγA'
    (by simpa only [one_add_one_eq_two] using hlarge) M hM hrot n
    (hmol.trans (inv_le_one₀ (by linarith only [hH₂]) |>.2 (by linarith only [hH₂])))
    p hp hpA e' he'
  let r' : Fin (blockLength κ M.gamma).toNat := ⟨r.val, hHmodel.symm ▸ r.isLt⟩
  have hr'val : r'.val = r.val := rfl
  let sc (a : ℕ) := residueScale n H r a
  have hsc (a : ℕ) : n + 2 ≤ sc a := by
    unfold sc residueScale
    have := mul_nonneg (Int.natCast_nonneg a) hH₀
    omega
  have ham' : AlmostMonotone M n e' e' p κ r' 2 b := by
    intro a a' haa' _
    rw [hr'val, hHmodel]
    change 0 < structureFunction M n e' e' p (sc a) ∧
      structureFunction M n e' e' p (sc a) < ⊤ ∧
      structureFunction M n e' e' p (sc a) ≤ ENNReal.ofReal 2 * structureFunction M n e' e' p (sc a') ∧
      structureFunction M n e' e' p (n + 2) ≤ ENNReal.ofReal 2 * structureFunction M n e' e' p (sc a')
    have hsle : sc a ≤ sc a' := by
      unfold sc residueScale
      gcongr
    have hdvd : H ∣ sc a' - sc a := by
      refine ⟨(a' : ℤ) - a, ?_⟩
      unfold sc residueScale
      ring
    rw [← hbridge _ (hsc a), ← hbridge _ (hsc a'), ← hbridge _ le_rfl]
    have hm := ENNReal.ofReal_le_ofReal htwo.le
    exact ⟨(hfin _ (hsc a)).1, (hfin _ (hsc a)).2,
      (hmono _ _ (hsc a) hsle (.inl hdvd)).trans (mul_le_mul' hm le_rfl),
      (hmono _ _ le_rfl (hsc a') (.inr rfl)).trans (mul_le_mul' hm le_rfl)⟩
  have hR : R ≤ ENNReal.ofReal (Cr ^ p) * structureFn M e' p w.scale n hn := by
    rw [hbridge]
    have hs : residueScale n (blockLength κ M.gamma) r'.val b = w.scale := by
      rw [hr'val, hHmodel, ← hw]
    have h := hrob (hr' γR hγR') M hM hrot n e' e' he' he' r' 2 b le_rfl ham'
    dsimp only at h
    rw [hs] at h
    simpa only [R, θ, congrArg Int.toNat hHmodel, hr'val] using h
  obtain ⟨hmean, hcond⟩ :=
    exmax_moments hn hp₁ hCtr hCr hR hΞm hΦm hΞ₂.1 hΦ₄ hcond
  refine ⟨hmean, Ξ, hΞout, ?_, ?_⟩
  · filter_upwards [hcond] with ω hω
    have hΦ : Φ ω ≤ ENNReal.ofReal (φ (windowShellSum γ top w ω)) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [φ, phiWeight, psiWeight]
      refine add_le_add (Real.exp_le_exp.mpr ?_) le_rfl
      gcongr
      exact min_le_right ..
    exact hω.trans (mul_le_mul' le_rfl hΦ)
  · intro z hz hchild
    have hρ := hgeom γ hrange.1 (hrange.2.1.trans (min_le_right ..)) h hh
    obtain ⟨hcut', hUV, -, -, -, -, -⟩ := treeWindow_child_sigma M hM.2.2
      (n := n) (r := r.val) (V := V) (cV := V.scale) le_rfl .root hρ hz
    rw [← hchild] at hcut' hUV
    exact ⟨hUV, hΞ₂.2 V z hz hchild hcut'⟩

/-- Facts (M2) and (M3) at order at least one, given the low-order AZ tree,
size, robust-mean and shell-weight bounds and the residue condition H₃/₂.
The multiplier raised to the order is independent of the order. -/
theorem exmax_moments_of_H32 {d : ℕ} [NeZero d] {M : ABKModel d}
    {κ γ cstar p Cδ Ctr A csg cT CΦ : ℝ} (hrot : IsRotationInvariant M)
    (hp : 1 ≤ p) (hCtr : 1 ≤ Ctr) (hA : 0 ≤ A)
    {n top : ℤ} {w : Window d} (hn : n + 2 ≤ w.scale)
    {e' : Vec d} (he' : vecNorm e' = 1)
    (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ)
    (hw : w.scale = residueScale n (blockLength κ M.gamma) r b)
    (hH32 : AlmostMonotone M n e' e' p κ r (3 / 2) b)
    (hfloor : ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFunction M n e' e' p (n + 2))
    (hrobust :
      let h := (blockLength κ γ).toNat
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal A *
          (max (structureFunction M n e' e' p (n + 2))
            ((Finset.range b).sup fun a ↦
              structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r a))) ^ (1 / p))
    {Ξ : (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : Measurable[outsideSigma M w] Ξ)
    (hsize : ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8)
    (hshell :
      ∫⁻ ω, ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat)
        CΦ p (windowShellSum γ top w ω)) ^ (4 : ℝ) ∂completedLaw M ≤ 81)
    (htree :
      let h := (blockLength κ γ).toNat
      ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M)
        (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) ω ≤
        ENNReal.ofReal Ctr ^ p * robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) *
          Ξ ω * ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h) CΦ p (windowShellSum γ top w ω))) :
    let C := 9 * Ctr * (2 * (8 / 3 + 2 * A))
    let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
    let S := structureFn M e' p w.scale n hn
    (∫⁻ ω, flat ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
    ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
      ENNReal.ofReal (C ^ p) * S * Ξ ω *
        ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ (blockLength κ γ).toNat)
          CΦ p (windowShellSum γ top w ω)) := by
  intro C flat S
  let h := (blockLength κ γ).toNat
  let R := robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1)
  let Cr : ℝ := 2 * (8 / 3 + 2 * A)
  have hCr : 1 ≤ Cr := by dsimp [Cr]; linarith only [hA]
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hscale := residue_max_le_of_almostMonotone M (by norm_num : (3 / 2 : ℝ) ≤ 2) hH32
  rw [← hw, structureFunction_eq_cellAvg_of_pos M hrot hn he' he' hp₀] at hscale
  have hr := robustMax_le_structure_max hp₀ hA (hfloor.trans (le_max_left ..)) hrobust
  have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_one 2).ge.trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two hp))
  have hR : R ≤ ENNReal.ofReal (Cr ^ p) * S := by
    refine hr.trans ((mul_le_mul' le_rfl hscale).trans ?_)
    dsimp only [Cr]
    rw [← mul_assoc, Real.mul_rpow zero_le_two (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_comm (ENNReal.ofReal ((2 : ℝ) ^ p))]
    exact mul_le_mul' (mul_le_mul' le_rfl htwo) le_rfl
  have hU := outsideSigma_le_completedSigma M w
  exact exmax_moments hn hp hCtr hCr hR (hΞ.mono hU le_rfl)
    ((measurable_tree_phiWeight M w γ csg _ CΦ p top).mono hU le_rfl) hsize hshell htree

/-- The pointwise Gaussian envelope for the shell weight in (M3). -/
theorem exmax_phi_le {csg θ CΦ p : ℝ} (hcsg : 0 ≤ csg) (hCΦ : 0 ≤ CΦ) (x : ℝ) :
    phiWeight csg θ CΦ p x ≤ (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2) := by
  have hψ : psiWeight csg (θ) x ≤ Real.exp (csg / 128 * x ^ 2) := by
    unfold psiWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)) (div_nonneg hcsg (by norm_num)))
  have hexp : 1 ≤ Real.exp (csg / 128 * x ^ 2) := Real.one_le_exp_iff.mpr (mul_nonneg (div_nonneg hcsg (by norm_num)) (sq_nonneg _))
  have hpow := Real.rpow_nonneg hCΦ p
  rw [phiWeight]
  rw [add_mul, one_mul]
  have hite : (if θ < x then CΦ ^ p else 0) ≤ CΦ ^ p := by
    split_ifs
    · exact le_rfl
    · exact hpow
  exact add_le_add hψ (hite.trans (le_mul_of_one_le_right hpow hexp))

/-- Fact (M2): in the molecular regime, the mean of the flat observable is bounded by the
structure function at the scale of the window, uniformly over the top cutoff. The normalized
size can use any `Cδ` above a threshold depending only on the data. -/
theorem exmax_M2 (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ ≥ Cδ₀,
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale) (top : ℤ), w.scale ≤ top →
      (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top w ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * structureFn M e' p w.scale n hn := by
  obtain ⟨csg, hcsg, -, hG⟩ := windowShellSum_gaussian d
  obtain ⟨C, hC, Cδ₀, hCδ₀, _, _, _, _, H⟩ :=
    exmax_moments_admissible d hd hcstar hκ hcsg (fun M w top ↦ ((hG M w).2 top).1)
  refine ⟨C, hC, Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨c, hc, γ₀, hγ₀, H⟩ := H Cδ hCδ
  exact ⟨c, hc, γ₀, hγ₀, fun hr M hM hrot n hmol e' he' w hn top htop ↦
    (H hr M hM hrot n hmol e' he' w hn top w htop (.inl rfl)).1⟩

/-- A window belongs to the coarser window selected by AZ's triadic centre map. -/
theorem exmax_exists_parent {d : ℕ} (h : ℕ) (w : Window d) :
    ∃ V : Window d, V.scale = w.scale + h ∧
      ∃ z ∈ cellIndex d 0 h, w = childWindow h V z := by
  obtain ⟨y, hy⟩ := w.centre_mem
  let x := AnomalousScaling.SecondOrder.soCentre 0 ((h : ℤ) + 2) y
  let q : Fin d → ℤ := fun i ↦ x i / 3 ^ h
  have hx (i : Fin d) : x i = 3 ^ h * q i := by
    have H := AnomalousScaling.SecondOrder.soCentre_dvd 0 ((h : ℤ) + 2) y i
    change (3 : ℤ) ^ ((h : ℤ) + 2 - 2 - 0).toNat ∣ x i at H
    simpa only [add_sub_cancel_right, sub_zero, Int.toNat_natCast, q] using
      (Int.mul_ediv_cancel' (show (3 : ℤ) ^ h ∣ x i by simpa using H)).symm
  let V : Window d := ⟨w.rot, (3 : ℝ) ^ (w.scale + h - 2) • fun i ↦ (q i : ℝ),
    w.scale + h, ⟨q, rfl⟩⟩
  have hz : y - x ∈ cellIndex d 0 h := by
    simpa only [add_sub_cancel_right] using
      AnomalousScaling.SecondOrder.sub_soCentre_mem (n := 0) (l := (h : ℤ) + 2) (by omega) y
  refine ⟨V, rfl, y - x, hz, ?_⟩
  have hscale : (w.scale + (h : ℤ) - h) = w.scale := by omega
  have hpow : (3 : ℝ) ^ (w.scale + h - 2) = (3 : ℝ) ^ (w.scale - 2) * 3 ^ h := by
    rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
    congr 1
    omega
  have hc : w.centre = (childWindow h V (y - x)).centre := by
    rw [hy]
    change _ = (3 : ℝ) ^ (w.scale + h - 2) • (fun i ↦ (q i : ℝ)) +
      (3 : ℝ) ^ (w.scale + h - h - 2) • fun i ↦ ((y - x) i : ℝ)
    rw [hscale, hpow]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Int.cast_sub, hx,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  cases w
  simp_all [V, childWindow]

/-- Fact (M3): at a child window, the conditional flat moment is controlled by the
structure function, the AZ size of the empty index and the AZ shell weight. The
size has conditional second moment at most eight given the parent's outside data. -/
theorem exmax_M3 (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ csg ∈ Set.Ioc (0 : ℝ) 1,
    (∀ (M : ABKModel d) (w : Window d) (α : {k : ℤ // w.scale < k} → ℝ),
      (∀ k, 0 ≤ α k) → Summable α → (∑' k, α k) ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg *
        (∑' k, α k * windowShellSize M.gamma k w (ω k)) ^ 2)) ∂M.P.toMeasure) ≤ 2) ∧
    ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) → κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ C ≥ (1 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ cT > (0 : ℝ), ∀ Cδ ≥ Cδ₀,
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    let h := (blockLength κ γ).toNat
    let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d h)
    let φ := phiWeight csg (thetaOne cT cstar γ h) CΦ p
    CΦ ≤ C * 3 ^ ((1 + (d : ℝ) / 2) * h) ∧
    (∀ x, φ x ≤ (1 + CΦ ^ p) * Real.exp (csg / 128 * x ^ 2)) ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d) (hn : n + 2 + (h : ℤ) ≤ w.scale) (top : ℤ), w.scale + h ≤ top →
      ∀ (V : Window d), V.scale = w.scale + h →
      (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n (by omega)
      outsideSigma M V ≤ outsideSigma M w ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω * ENNReal.ofReal (φ (windowShellSum γ top w ω))) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨csg, hcsg, hcsg₁, hG⟩ := windowShellSum_gaussian d
  refine ⟨csg, ⟨hcsg, hcsg₁⟩, fun M w α ha hs hsum ↦ ((hG M w).1 α ha hs hsum).2, ?_⟩
  intro cstar κ hcstar hκ
  obtain ⟨C, hC, Cδ₀, hCδ₀, Csl, hCsl, cT, hcT, H⟩ :=
    exmax_moments_admissible d hd hcstar hκ hcsg (fun M w top ↦ ((hG M w).2 top).1)
  let A := 4 * (1 + Csl * chiConstant d + 4)
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  have hA : 0 ≤ 1 + Csl * chiConstant d := by positivity
  refine ⟨max C A, hC.trans (le_max_left ..), Cδ₀, hCδ₀, Csl, hCsl, cT, hcT, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨c, hc, γ₀, hγ₀, H⟩ := H Cδ hCδ
  refine ⟨c, hc, γ₀, hγ₀, ?_⟩
  intro γ p hr h CΦ φ
  have hK : 1 ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hCΦ : 0 ≤ CΦ := by dsimp [CΦ, phiCoefficient, badConstant]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := le_mul_of_one_le_right hA hK
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hK))
    dsimp only [CΦ, phiCoefficient, badConstant, A]
    nlinarith only [h]
  · exact exmax_phi_le hcsg.le hCΦ
  · intro M hM hrot n hmol e' he' w hn top htop V hV hchild flat S
    obtain ⟨z, hz, hw⟩ := hchild
    obtain ⟨-, Ξ, hΞ, hcond, hsize⟩ :=
      H hr M hM hrot n hmol e' he' w (by omega) top V (hV ▸ htop)
        (.inr ⟨hn, z, hz, hw⟩)
    obtain ⟨hUV, hΞ₂⟩ := hsize z hz hw
    refine ⟨hUV, Ξ, hΞ, hcond.mono fun ω hω ↦ hω.trans ?_, hΞ₂⟩
    exact mul_le_mul' (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (zero_le_one.trans hC) (le_max_left ..)
        ((zero_le_two : (0 : ℝ) ≤ 2).trans hr.2.2.1))) le_rfl) le_rfl) le_rfl

end IntermittentField
