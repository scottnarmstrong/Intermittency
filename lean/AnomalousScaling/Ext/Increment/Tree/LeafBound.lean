module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Weighted.Leaf.DriftMoment
public import AnomalousScaling.Weighted.Leaf.Fields
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Ext.Increment.Tree.Pair
import all AnomalousScaling.Weighted.Leaf.Child
import AnomalousScaling.Weighted.Leaf.Good
import AnomalousScaling.Weighted.Leaf.Localized
import AnomalousScaling.Weighted.Leaf.Skew
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Homogeneity
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore

/-!
# The robust observable of a window and its children

The pointwise estimate in the proof of AZ Lemma `l.wt.leaf` (`sections/08-weighted.tex:664–688`)
for an observable of windows, as Lemma `l.inc.leaf` (`sections/14-increments.tex`) uses it. As in
the source, it holds where the counts of the children are finite.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Prelim AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

/-- A normalized solution in the perturbed parent yields the good or bad
bound on each child for an observable, with a weight independent of the solution and perturbation
(AZ 08:664–684, for Lemma `l.inc.leaf`). -/
private theorem exists_observable_leaf_child_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ (Csl Cex cb γ₀ Hmin ε₀ δcnt CX Cdr : ℝ),
      1 ≤ Csl ∧ 1 ≤ Cex ∧ cb ∈ Set.Ioc 0 1 ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      8 ≤ Hmin ∧ ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 1 ≤ Cdr ∧
      ∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Hmin ≤ (h : ℝ) →
      (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ (w : Window d) (j : Fin d → ℤ) (_hj : j ∈ cellIndex d 0 h)
        (ω : ℤ → ShellField d),
      let v := childWindow h w j
      let σ := sigmaBar M
      let θ := thetaOne cT cstar γ h
      v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) →
      windowCount M.nu σ δcnt ε₀ h T v w.scale ω ≠ ⊤ →
      ∀ {n : ℤ}, n + 2 ≤ v.scale → ∀ {p : ℝ}, 1 ≤ p →
      ∀ {O : Window d → (Vec d → ℝ) → ℝ≥0∞}, IsWindowObservable n h p O →
      ∀ (K : Vec d → Mat d), K ∈ w.perturbations γ (2 * θ) →
      ∀ (u : H1Function w.carrier),
      IsAdmissiblePair w (fun x ↦ coeffField M.nu w.scale ω x + K x) u (fun _ ↦ 0) →
      normalizedSize σ Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) ≤ 1 →
      let S := obsAffine O v (coeffField M.nu v.scale ω)
      let Smax := obsMaximal O σ Cδ v (coeffField M.nu v.scale ω)
      let ε := ENNReal.ofReal (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹))
      let Ydr := leafDriftCoeff Cdr Cδ γ cT cstar h v w.scale ω *
        rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale ω
      let Q := childWeight M.nu γ σ cb θ h v 2 ω
      O v u.toFun ^ (1 / p) ≤
        ENNReal.ofReal Csl * S ^ (1 / p) +
          (ε + Ydr + Q * (1 + 2 * Ydr)) * Smax ^ (1 / p) := by
  classical
  obtain ⟨Csl, Cex, cb, γG, hCsl, hCex, hcb, hγG, hgood⟩ :=
    exists_leaf_good_child d hd hcstar
  obtain ⟨γD, hγD, ε₀, δcnt, t₀, H₀, CX, Cd, hε, hδ, ht₀, hH, hCX, hCd, hlocal⟩ :=
    exists_leaf_localized_drift d hd hcstar
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γS, hγS, hdiff⟩ := hdiff cstar hcstar
  let Hmin := max H₀ (max Cex (6 / t₀))
  let Cdr := Cd * Cex
  refine ⟨Csl, Cex, cb, min γG (min γD γS), Hmin, ε₀, δcnt, CX, Cdr, hCsl, hCex, hcb,
    ⟨lt_min hγG.1 (lt_min hγD.1 hγS.1), (min_le_left ..).trans hγG.2⟩,
    hH.trans (le_max_left ..), hε, hδ, hCX, one_le_mul_of_one_le_of_one_le hCd hCex, ?_⟩
  intro κ γ hκ hγ M hM Cδ cT hCδ hcT h hh hmin hpow T hT w j hj ω v σ θ hΩ hfinite n hn p hp O hO
    K hK u hu hN S Smax ε Ydr Q
  have hhR : 8 ≤ (h : ℝ) := hH.trans ((le_max_left ..).trans hmin)
  have hhN : 2 ≤ h := by exact_mod_cast (show (2 : ℝ) ≤ h by linarith only [hhR])
  have hh₀ : (0 : ℝ) < h := by positivity
  have hθ : 0 ≤ 2 * θ := by
    have := hcT.1
    have := hγ.1
    unfold θ thetaOne
    positivity
  have hsigma := (((hdiff γ M hM).2 (hγ.2.trans ((min_le_right ..).trans (min_le_right ..))))
    w.scale w.scale le_rfl).2.2
  have hKsize := leaf_thetaOne_gauge hγ.1 hcstar hcT.1.le (by omega : 0 < h)
    (show w.scale - (h : ℤ) ≤ w.scale by omega) hsigma hpow
  have hmK : (σ w.scale)⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * (2 * θ) ≤ t₀ := by
    refine hKsize.trans ?_
    have hht : 6 / t₀ ≤ (h : ℝ) :=
      (le_max_right ..).trans ((le_max_right ..).trans hmin)
    have hct1 := hcT.2.trans hcb.2
    rw [← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (by linarith only [hct1] : 6 * cT ≤ 6) hh₀.le).trans
      ((div_le_iff₀ hh₀).2 (by
        have := (div_le_iff₀ ht₀.1).1 hht
        linarith only [this]))
  let Z := windowShellSum γ w.scale v ω + rStar cT cstar γ h
  have hrs : 0 ≤ rStar cT cstar γ h := by
    rw [rStar_eq]
    exact mul_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg zero_le_three _))
      (nonneg_of_mul_nonneg_right hθ two_pos)
  have hZ : 0 ≤ Z := add_nonneg (windowShellSum_nonneg ..) hrs
  let q := fun x ↦ shellBand ω v.scale w.scale x + K x
  have hq : q ∈ v.perturbations γ Z := by
    have H := leaf_child_perturbation (by omega : 0 < h) hΩ hθ ω hK
    dsimp only [Z]
    rw [rStar_eq, show 2 * shellRatio γ h * θ = shellRatio γ h * (2 * θ) by ring]
    exact H
  let a := coeffField M.nu v.scale ω
  let hV := isDomain_window v
  have ha := coeffField_isUniformlyElliptic M.nu_pos v.scale ω hV.2.1
  have hsub : v.carrier ⊆ w.carrier := carrier_childWindow_subset hj
  let uV := u.restrict hV.1 hsub
  let g := fun x ↦ (uV.toFun x - volumeAverage v.carrier uV.toFun) • skewFieldDiv q x
  have hqreg := (leaf_skewSize_of_perturbation hZ one_pos hq (i := v.scale) le_rfl
    (subset_refl (v.nbhd (rhoC d + 3)))).1
  have huv := isDivFormWeakSolutionOn_restrict hV.1 hsub hu.2
  have heqa : (fun x ↦ coeffField M.nu w.scale ω x + K x) = fun x ↦ a x + q x := by
    funext x
    rw [coeffField_eq_add_shellBand M.nu ω v.scale w.scale x]
    dsimp only [a, q]
    abel
  rw [heqa] at huv
  have hpair : IsAdmissiblePair v a uV g :=
    leaf_skew_forcing (isOpenBoundedConvexDomain_rotCube v.rot.2 v.centre v.scale)
      (rootNear_isOpen_nbhd v _) (leaf_closure_carrier_subset v) hqreg ha huv _
  have hval := hlocal M hM (hγ.2.trans ((min_le_right ..).trans (min_le_left ..)))
    ((le_max_left ..).trans hmin) hT w j hj ω hCδ hθ hZ hK hq hmK hfinite u hu
  let B := rotCube v.rot v.centre (v.scale + 1)
  have hNosc : cubeOscillation w.carrier w.scale u.toFun ≤ 1 :=
    ENNReal.ofReal_le_one.1 ((le_self_add (a := ENNReal.ofReal _)).trans hN)
  have hcoef {A : ℝ} (hA : 0 ≤ A) (hB : cubeOscillation B (v.scale + 1) u.toFun ≤ Cex * A) :
      ENNReal.ofReal Cδ * sizeDelta σ v.scale v.carrier g ≤ Ydr * ENNReal.ofReal A := by
    refine hval.trans ?_
    have hc : 0 ≤ Cd * Cδ * Real.sqrt γ * Z := by positivity
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB hc)) _).trans_eq ?_
    change ENNReal.ofReal (Cd * Cδ * Real.sqrt γ * Z * (Cex * A)) *
        rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale ω =
      ENNReal.ofReal (Cdr * Cδ * Real.sqrt γ * Z) *
        rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale ω * ENNReal.ofReal A
    rw [mul_right_comm (ENNReal.ofReal (Cdr * Cδ * Real.sqrt γ * Z)) _ (ENNReal.ofReal A),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    dsimp only [Cdr]
    ring
  have hip : 0 ≤ 1 / p := by positivity
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  change O v uV.toFun ^ (1 / p) ≤ _
  have hYdr : Ydr ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      unfold rootCountExp Root.Algebra.countExponential
      simp only [hfinite, ite_false]
      exact ENNReal.ofReal_ne_top)
  have hQ' : Q ≠ ⊤ := by
    change (badEvent M.nu σ cb h v).indicator (fun _ ↦ ENNReal.ofReal (badConstant d h)) ω ≠ ⊤
    by_cases H : ω ∈ badEvent M.nu σ cb h v
    · rw [Set.indicator_of_mem H]
      exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem H]
      exact ENNReal.zero_ne_top
  by_cases hb : ω ∈ badEvent M.nu σ cb h v
  · have hBsub : B ⊆ w.carrier :=
      rotCube_child_subset hj (.inl (by change w.scale - (h : ℤ) + 1 ≤ _; omega))
    have hoscB := leaf_oscillation_le (h := h) v.rot.2
      (show w.scale - (h : ℤ) ≤ v.scale + 1 by change w.scale - (h : ℤ) ≤ w.scale - (h : ℤ) + 1; omega)
      hBsub u hNosc
    have hoscV := leaf_oscillation_le (h := h) v.rot.2 (le_refl v.scale) hsub u hNosc
    have hc₀ := (badConstant_pos d h).le
    have hf := hcoef hc₀ (hoscB.trans (le_mul_of_one_le_left hc₀ hCex))
    have hQ : Q = ENNReal.ofReal (badConstant d h) := by
      change (badEvent M.nu σ cb h v).indicator (fun _ ↦ ENNReal.ofReal (badConstant d h)) ω = _
      exact Set.indicator_of_mem hb _
    have hsize : normalizedSize σ Cδ v.scale v.carrier uV.toFun g ≤
        ε + Ydr + Q * (1 + 2 * Ydr) := by
      rw [normalizedSize, hQ]
      refine (add_le_add (ENNReal.ofReal_le_ofReal hoscV) hf).trans ?_
      calc
        _ = ENNReal.ofReal (badConstant d h) * (1 + Ydr) := by rw [mul_add, mul_one, mul_comm Ydr]
        _ ≤ ENNReal.ofReal (badConstant d h) * (1 + 2 * Ydr) :=
          mul_le_mul_right (add_le_add_right (le_mul_of_one_le_left' one_le_two) _) _
        _ ≤ _ := le_add_of_nonneg_left zero_le
    have hWtop : ε + Ydr + Q * (1 + 2 * Ydr) ≠ ⊤ := ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hYdr⟩, ENNReal.mul_ne_top hQ'
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) hYdr⟩)⟩
    have H := hO.le_obsMaximal hp0 hn hpair hWtop hsize
    refine (ENNReal.rpow_le_rpow H hip).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hip, ← ENNReal.rpow_mul,
      mul_comm p, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    exact le_add_of_nonneg_left zero_le
  · obtain ⟨hslope, hE, hDt, hB⟩ := hgood hκ ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩
      M hM hCδ hcT hh ((le_max_left ..).trans ((le_max_right ..).trans hmin)) hpow w j hj ω K hK hb u hu hN
    have hforce := hcoef zero_le_one (by simpa only [mul_one] using hB)
    rw [ENNReal.ofReal_one, mul_one] at hforce
    let ξ := affineSlope v.carrier hV uV.toScalarL2
    obtain ⟨c, hfit⟩ := (eq_affineSlope_iff v.carrier hV uV.toScalarL2 ξ).1 rfl
    have hfit' : IsAffineMinimizer v.carrier uV.toFun c ξ :=
      (Schauder.isAffineMinimizer_congr_ae uV.memL2.coeFn_toLp c ξ).1 hfit
    have hED : ENNReal.ofReal (affineExcess v.carrier uV.toFun) +
        ENNReal.ofReal (vecNorm ξ) * defectObservable v a ≤ ε := by
      rw [← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul (vecNorm_nonneg _)]
      refine (mul_le_mul_of_nonneg_right hslope ENNReal.toReal_nonneg |> ENNReal.ofReal_le_ofReal |>
        add_le_add (le_refl _)).trans ?_
      rw [← ENNReal.ofReal_add (affineExcess_nonneg ..) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hE
    exact (hO.root_le_affine_add_maximal hp0 hn σ Cδ ha hpair hfit' hslope
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hYdr⟩) (add_le_add hED hforce)).trans
      (add_le_add le_rfl (mul_le_mul_left le_self_add _))

/-- The robust observable of a window is bounded by the affine and maximal observables of its
children (AZ 08:664–688). -/
theorem exists_observable_leaf_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ (Csl Cex cb γ₀ Hmin ε₀ δcnt CX Cdr : ℝ),
      1 ≤ Csl ∧ 1 ≤ Cex ∧ cb ∈ Set.Ioc 0 1 ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      8 ≤ Hmin ∧ ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 1 ≤ Cdr ∧
      ∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Hmin ≤ (h : ℝ) →
      (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {n : ℤ} {p : ℝ}, 1 ≤ p →
      ∀ {O : Window d → (Vec d → ℝ) → ℝ≥0∞}, IsWindowObservable n h p O →
      ∀ (w : Window d), n + 2 ≤ w.scale - h → ∀ ω : ℤ → ShellField d,
      let v := childWindow h w
      let σ := sigmaBar M
      let θ := thetaOne cT cstar γ h
      let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
      let ε := ENNReal.ofReal (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹))
      let X := fun j ↦ leafDriftCoeff Cdr Cδ γ cT cstar h (v j) w.scale ω *
        rootCountExp M.nu σ CX δcnt ε₀ h T (v j) w.scale ω
      let Y := fun j ↦ ε + X j + childWeight M.nu γ σ cb θ h (v j) 2 ω * (1 + 2 * X j)
      (∀ j ∈ cellIndex d 0 h, (v j).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3)) →
      (∀ j ∈ cellIndex d 0 h, windowCount M.nu σ δcnt ε₀ h T (v j) w.scale ω ≠ ⊤) →
      obsRobust O M.nu γ θ w ω ^ (1 / p) ≤
        ENNReal.ofReal (chiConstant d * Csl) *
          ((∑ j ∈ s, obsAffine O (v j) (coeffField M.nu (v j).scale ω)) /
            (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p *
          obsMaximal O σ Cδ (v j) (coeffField M.nu (v j).scale ω)) /
            (s.card : ℝ≥0∞)) ^ (1 / p) := by
  obtain ⟨Csl, Cex, cb, γ₀, Hmin, ε₀, δcnt, CX, Cdr, h1, h2, h3, h4, h5, h6, h7, h8, h9, H⟩ :=
    exists_observable_leaf_child_bound d hd hcstar
  refine ⟨Csl, Cex, cb, γ₀, Hmin, ε₀, δcnt, CX, Cdr, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro κ γ hκ hγ M hM Cδ cT hCδ hcT h hh hmin hpow T hT n p hp O hO w hn ω v σ θ s ε X Y hΩ hfin
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hi : 0 < 1 / p := one_div_pos.2 hp0
  have hroot (x : ℝ≥0∞) : (x ^ p) ^ (1 / p) = x := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
  have hχ : 0 < chiConstant d :=
    add_pos_of_pos_of_nonneg (inv_pos.2 (Real.sqrt_pos.2 (by norm_num))) (Real.sqrt_nonneg _)
  have hn' : n + 2 ≤ w.scale := hn.trans (sub_le_self _ (Int.natCast_nonneg h))
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine iSup₂_le fun K hK ↦ ?_
  obtain ⟨ha, _⟩ := leaf_elliptic_perturbation M.nu_pos w ω hK
  rw [obsAffine_eq ha]
  refine iSup₂_le fun ξ hξ ↦ ?_
  apply (ENNReal.rpow_le_rpow_iff hi).1
  rw [hroot]
  -- the solution divided by `C_χ`
  obtain ⟨Φ, hfun, hadm, hΦ⟩ := hO.exists_affine hn' ha ξ
  let u := (chiConstant d)⁻¹ • Φ
  have hu : IsAdmissiblePair w (fun x ↦ coeffField M.nu w.scale ω x + K x) u (fun _ ↦ 0) := by
    have hu' := hadm.smul (chiConstant d)⁻¹
    simp only [smul_zero] at hu'
    exact hu'
  have hN : normalizedSize σ Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) ≤ 1 := by
    have H := normalizedSize_solution_le σ Cδ w ha ξ hfun
    rw [hξ, mul_one] at H
    change normalizedSize σ Cδ w.scale w.carrier
      (fun x ↦ (chiConstant d)⁻¹ * Φ.toFun x) (fun _ ↦ 0) ≤ 1
    have Hs := normalizedSize_smul σ Cδ w.scale w.carrier
      (inv_pos.2 hχ) Φ.toFun (fun _ ↦ 0)
    simp only [smul_zero] at Hs
    rw [Hs]
    refine (mul_le_mul_right H _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hχ.le), inv_mul_cancel₀ hχ.ne', ENNReal.ofReal_one]
  have hmul : (fun x ↦ chiConstant d * u.toFun x) = Φ.toFun := by
    funext x
    change chiConstant d * ((chiConstant d)⁻¹ * Φ.toFun x) = _
    rw [mul_inv_cancel_left₀ hχ.ne']
  rw [hΦ, ← hmul, hO.smul hn' u.memL2 hχ.le, ENNReal.mul_rpow_of_nonneg _ _ hi.le, hroot]
  let A := fun j ↦ obsAffine O (v j) (coeffField M.nu (v j).scale ω)
  let B := fun j ↦ obsMaximal O σ Cδ (v j) (coeffField M.nu (v j).scale ω)
  have H := hO.root_le_child_averages hp hn u.memL2 (ENNReal.ofReal Csl) A B Y fun j hj ↦
    H hκ hγ M hM hCδ hcT hh hmin hpow hT w j hj ω (hΩ j hj) (hfin j hj) hn hp hO K hK u hu hN
  refine (mul_le_mul_right H _).trans_eq ?_
  simp only [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hχ.le]
  congr 1
  change _ = ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p * B j) /
     (s.card : ℝ≥0∞)) ^ (1 / p)
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
  rw [← Finset.mul_sum, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hi.le, hroot]

end AnomalousScaling.Weighted
