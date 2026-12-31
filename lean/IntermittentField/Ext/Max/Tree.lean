module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Weights.Bounds
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Tree.Estimate

/-!
# The tree estimate for the maximal observable at orders from one on

`sections/08-exponents.tex:140-154`, facts (M2) and (M3): AZ Proposition 8.18 and Lemma 8.16 with
the empty index, at a window and at its children, on the pressure range `p ≥ 1` of *The multifractal
structure*.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- The conditional mean of the flat observable of a window `w` is at most the robust maximum times
a size `Ξ` and the shell weight. The window is the root `V` of the tree or a child of it; `Ξ` has
second moment at most eight, also conditionally on the outside data of `V` if `w` is a child. -/
theorem exmax_tree_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg₀ > (0 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
    (∀ (M : ABKModel d) (w : Window d) (top : ℤ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma top w ω ^ 2)) ∂M.P.toMeasure ≤ 2) ∧
    ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → ∀ {Cδ cT csg : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb →
    csg ∈ Set.Ioc 0 csg₀ →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (b : ℕ) (w : Window d), w.scale = residueScale n h r b →
    ∀ (V : Window d) (top : ℤ), V.scale ≤ top →
      (V = w ∨ 1 ≤ b ∧ ∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        (∀ z ∈ cellIndex d 0 h, w = childWindow h V z →
          outsideSigma M V ≤ outsideSigma M w ∧
          ∀ᵐ ω ∂completedLaw M,
            condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M w) (completedLaw M)
              (flatObservable (sigmaBar M) Cδ M.nu n e' p top w) ω ≤
            ENNReal.ofReal Ctr ^ p *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) * Ξ ω *
              ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
                (4 * (1 + Csl * chiConstant d + 5 * badConstant d h)) p
                (windowShellSum γ top w ω)) := by
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg₀, hcsg₀, cb, hcb, Cδ₀, hCδ₀, hGauss, H⟩ :=
    p_wt_tree_gaussian_le_of_one_le d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hCsl, csg₀, hcsg₀, cb, hcb, Cδ₀, hCδ₀, hGauss, ?_⟩
  intro κ hκ Cδ cT csg hCδ hcT hcsg
  have hs₀ : (1 / 32 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 32) := by norm_num
  obtain ⟨N, hN, hN₄⟩ := leaf_choose_threshold_power (κ := κ) (E := splitRareExponent d 1 0) hs₀.1
  obtain ⟨CfrT, -, H⟩ := H hκ hs₀ (CX := 1) le_rfl (δcnt := 1) (by norm_num) (ε₀ := 1 / 4)
    (by norm_num) 1 0 (2 * N) N le_rfl le_rfl le_rfl hN hN₄
  obtain ⟨CfrZ, γZ, -, hγZ, hsizes⟩ := exists_weighted_conditional_sizes_of_one_le d hd hcstar.1
    hκ.1 hs₀ (ε₀ := 1 / 4) (by norm_num) (δcnt := 1) (by norm_num) (CX := 1) zero_le_one (2 * N) 0
  obtain ⟨γH, hγH, -, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ.1
  obtain ⟨_, _, c₀, -, -, hc₀, H⟩ := H hCδ hcT (le_max_left CfrT CfrZ) hcsg
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γT, hγT, H⟩ := H c hc
  refine ⟨min γT (min γZ γH), ⟨lt_min hγT.1 (lt_min hγZ.1 hγH),
    (min_le_left ..).trans hγT.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e' he' b w hw V top htop hVw
  obtain ⟨hγT', hγZ', hγH'⟩ : γ ≤ γT ∧ γ ≤ γZ ∧ γ ≤ γH := by
    simpa only [le_min_iff] using hr.2.1
  -- the root of the tree has the index `b` or `b + 1`
  obtain ⟨B, hV, hwV⟩ : ∃ B : ℕ, V.scale = residueScale n h r B ∧ IsTreeWindow n h r V w := by
    rcases hVw with rfl | ⟨hb, z, hz, rfl⟩
    · exact ⟨b, hw, .root⟩
    · have hV : V.scale = residueScale n h r ((b + 1 : ℕ) : ℤ) := by
        change V.scale - (h : ℤ) = _ at hw
        rw [sub_eq_iff_eq_add.1 hw]
        unfold residueScale
        push_cast
        ring
      exact ⟨b + 1, hV, .child .root (by omega) hV hz⟩
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hV
  obtain ⟨ς, -, -, E, hE, H⟩ := H ⟨hr.1, hγT', hr.2.2⟩ M hM hrot h hh n r hrh e' he' B V hV
    V.scale top T hroot hT htop
  let i : PureIndex RootAtom := ⟨0, []⟩
  have hi : i.factors.length ≤ 2 * N := Nat.zero_le _
  have hEval (f : (ℤ → ShellField d) → ℝ≥0∞)
      (g : RootAtom × ℕ → (ℤ → ShellField d) → ℝ≥0∞) : i.eval f g = fun _ ↦ 1 := by
    funext ω
    simp [i, PureIndex.eval]
  have hProfile (ρ : ℕ → ℝ≥0∞) : i.profile 1 ρ = 1 := by simp [i, PureIndex.profile]
  let S : Finset (Fin d → ℤ) := if w.scale = bottomScale n h r B then ∅ else
    (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
  have hS (z : Fin d → ℤ) (hz : z ∈ S) (k : Fin 3) := by
    have hz' : w.scale ≠ bottomScale n h r B ∧ z ∈ cellIndex d 0 h := by
      by_cases hbot : w.scale = bottomScale n h r B
      · simp only [S, hbot, ite_true, Finset.notMem_empty] at hz
      · exact ⟨hbot, by simpa only [S, hbot, ite_false, Set.Finite.mem_toFinset] using hz⟩
    exact hE w hwV hz'.1 z hz'.2 i hi le_rfl k
  have hcut : w.scale ≤ treeCutoff h V V.scale w := by
    unfold treeCutoff
    split_ifs with e
    · exact e ▸ le_rfl
    · exact le_add_of_nonneg_right (Int.natCast_nonneg h)
  let Ξ := windowSize (completedLaw M) (outsideSigma M w) p 1 (fun _ ↦ 1) S fun z ↦
    childSize (completedLaw M) (outsideSigma M w) p 1
      (radiusProfile (max CfrT CfrZ) p γ (rStar cT cstar γ h)) (ENNReal.ofReal ς) 1
      (childWeightBound d γ h) (E w z i)
  have hΞ := hsizes (hc.2.trans hc₀.2) ⟨hr.1, hγZ', hr.2.2⟩ M hM hrot hcT.1 (le_max_right CfrT CfrZ)
    h hh T w (treeCutoff h V V.scale w) hcut i hi le_rfl (ENNReal.ofReal ς) (childWeightBound d γ h)
    S id (fun z k ↦ E w z i k) (fun z hz k ↦ (hS z hz k).1) (fun z hz k ↦ (hS z hz k).2)
  simp only [hEval, hProfile] at hΞ
  refine ⟨Ξ, measurable_windowSize _ _ _ _ _ fun z _ ↦
    measurable_childSize (completedLaw M) inf_le_left _ _ _ _ _ _ _, hΞ.1, fun z hz he ↦ ?_, ?_⟩
  · obtain ⟨hcut', hUV, -⟩ := treeWindow_child_sigma M hM.2.2 (n := n) (r := r) (V := V)
      (cV := V.scale) le_rfl .root (hheight γ hr.1 hγH' h hh) hz
    rw [← he] at hcut' hUV
    exact ⟨hUV, hΞ.2 V z hz he hcut'⟩
  · simpa only [hEval, hProfile, Ξ, S, ENNReal.one_rpow, one_mul, mul_one] using
      H w hwV b hw i hi le_rfl

end IntermittentField
