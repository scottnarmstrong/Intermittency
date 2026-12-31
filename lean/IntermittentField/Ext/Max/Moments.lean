module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Weights.Bounds
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Ext.Induct.Growth
import AnomalousScaling.Ext.Induct.Main
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Moments.Robust
import AnomalousScaling.Weighted.Shells.Measurability
import IntermittentField.Block.Objects.Scales
import IntermittentField.Exponents.Maximal.Moment
import IntermittentField.Ext.Max.Tree

/-!
# The mean of the maximal observable at orders from one on

`sections/08-exponents.tex:140-154`, fact (M2) and the conditional bound of (M3), at the orders `1 ≤ p ≤ P₁`
used in *The multifractal structure*, `sections/06-pressure.tex:77`. The inputs of `exmax_moments_of_H32` are
AZ's estimates on the pressure range; `𝓗_{3/2}` is the monotonicity in `Pressure.pressure_growth`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- The condition `𝓗_{3/2}(b)` for every `b` and the range of orders `[1, P₁]`, for small `γ`
in the molecular regime. -/
theorem exmax_exists_H32 (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {c : ℝ} (hc : 0 < c)
    (P₁ : ℝ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 0 < blockLength κ γ ∧
      ∀ p : ℝ, 1 ≤ p → p ≤ P₁ → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
        AlmostMonotone M n e' e' p κ r (3 / 2) b := by
  obtain ⟨_, cg, _, Hs, γg, hcg, -, hHs, hγg, hγg', H⟩ :=
    Pressure.pressure_growth d hd cstar hcstar κ hκ
  obtain ⟨_, -, -, H⟩ := H 0 le_rfl
  let P := max 1 P₁
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨δ, hδ, hblock⟩ := Pressure.pressure_block_threshold hκ.1 1
    (show 0 < min c cg * (2 / P) from mul_pos (lt_min hc hcg) (by positivity))
  refine ⟨min γg δ, ⟨lt_min hγg hδ, (min_le_left ..).trans hγg'⟩, fun γ hγ hγle ↦ ?_⟩
  obtain ⟨hh, hh₁, -, -, hrange⟩ := hblock γ hγ (hγle.trans (min_le_right ..))
  obtain ⟨hHsh, -, -, H⟩ := H γ hγ (hγle.trans (min_le_left ..))
  have hhR : ((blockLength κ γ).toNat : ℝ) = blockLength κ γ := by exact_mod_cast hh
  rw [hhR] at hh₁ hrange hHsh H
  have hX : 0 ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (zero_le_one.trans hh₁)) _
  refine ⟨by exact_mod_cast zero_lt_one.trans_le hh₁, fun p hp hpP ↦ ?_⟩
  have hpr : p ≤ min c cg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    refine (hpP.trans (le_max_right 1 P₁)).trans ?_
    have h := mul_le_mul_of_nonneg_left hrange (half_pos hP).le
    calc P = P / 2 * 2 := by ring
      _ ≤ _ := h
      _ = _ := by field_simp
  refine ⟨hpr.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hX), ?_⟩
  intro M hM hrot n hmol e' he' r b a a' haa' _
  obtain rfl : γ = M.gamma := hM.1.symm
  have hmono := (H p hp (hpr.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hX)) 1 zero_le_one
    (by linarith only [hHsh]) M hM hrot n (hmol.trans (inv_le_one_of_one_le₀ hh₁))
    e' e' he' he').2.1 r a a' haa'
  simpa only [Nat.cast_add, Nat.cast_mul, hh, Nat.cast_zero, add_zero, add_assoc] using hmono

/-- **Facts (M2) and (M3) at the orders `1 ≤ p ≤ P₁`.** In the molecular regime the mean of the flat
observable is at most `C^p` times the structure function at the scale of the window, and its
conditional mean is at most this number times a size `Ξ` and the shell weight. The window `w` is `V`
itself or a child of `V`; in the second case `Ξ²` has conditional mean at most eight given the outside
data of `V`. The constant `csg` of the shell weight is any number in `(0, csg₀]`, and only `γ₀` depends
on `P₁` and `csg`. -/
theorem exmax_moments_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ csg₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ cT > (0 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ),
    ∀ csg ∈ Set.Ioc 0 csg₀, ∀ Cδ ≥ Cδ₀, ∀ P₁ : ℝ, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → p ≤ P₁ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale) (top : ℤ) (V : Window d), V.scale ≤ top →
      let h := (blockLength κ γ).toNat
      (V = w ∨ n + 2 + (h : ℤ) ≤ w.scale ∧ ∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
      let flat := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let S := structureFn M e' p w.scale n hn
      (∫⁻ ω, flat ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
      ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) flat ω ≤
          ENNReal.ofReal (C ^ p) * S * Ξ ω *
            ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
              (4 * (1 + Csl * chiConstant d + 5 * badConstant d h)) p (windowShellSum γ top w ω))) ∧
        ∀ z ∈ cellIndex d 0 h, w = childWindow h V z →
          outsideSigma M V ≤ outsideSigma M w ∧
          ∀ᵐ ω ∂completedLaw M,
            condLExp (outsideSigma M V) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg₀, hcsg₀, cbT, hcbT, Cδ₀, hCδ₀, hGauss, htree⟩ :=
    exmax_tree_of_one_le d hd hcstar
  obtain ⟨Cr, hCr, cbR, hcbR, hrobust⟩ := robustMax_root_le_of_one_le hd hcstar hκ
  have hcT : 0 < min cbT cbR := lt_min hcbT.1 hcbR.1
  have hA : 0 ≤ chiConstant d * Cr :=
    mul_nonneg (by unfold chiConstant; positivity) (zero_le_one.trans hCr)
  refine ⟨csg₀, hcsg₀, 9 * Ctr * (2 * (8 / 3 + 2 * (chiConstant d * Cr))),
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hCtr)
      (by linarith only [hA]), Csl, hCsl, min cbT cbR, hcT, Cδ₀, hCδ₀, fun csg hcsg Cδ hCδ P₁ ↦ ?_⟩
  obtain ⟨cR, hcR, hrobust⟩ := hrobust _ ⟨hcT, min_le_right ..⟩
  obtain ⟨cE, hcE, htree⟩ := htree hκ hCδ ⟨hcT, min_le_left ..⟩ hcsg
  have hc : 0 < min cR cE := lt_min hcR.1 hcE.1
  obtain ⟨γR, hγR, hrobust⟩ := hrobust _ ⟨hc, min_le_left ..⟩
  obtain ⟨γE, hγE, htree⟩ := htree _ ⟨hc, min_le_right ..⟩
  obtain ⟨γW, hγW, hweight⟩ := wtChildren_weight_moment_and_rare_of_one_le (K := 5) d hcstar.1 hκ.1
    hcT hcsg.1 hCsl (by norm_num [Set.mem_Icc])
  obtain ⟨γF, hγF, hfloor⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  obtain ⟨γH, hγH, hH32⟩ := exmax_exists_H32 d hd hcstar hκ hc P₁
  refine ⟨min γH (min (min γR γE) (min γW γF)),
    ⟨lt_min hγH.1 (lt_min (lt_min hγR.1 hγE.1) (lt_min hγW hγF.1)),
      (min_le_left ..).trans hγH.2⟩, ?_⟩
  intro γ hγ hγle p hp hpP M hM hrot n hmol e' he' w hn top V htop h hVw flat S
  simp only [le_min_iff] at hγle
  obtain ⟨hγH', ⟨hγR', hγE'⟩, hγW', hγF'⟩ := hγle
  obtain ⟨hHpos, hH32⟩ := hH32 γ hγ hγH'
  obtain ⟨hpr, hH32⟩ := hH32 p hp hpP
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hHpos.le
  obtain rfl : γ = M.gamma := hM.1.symm
  obtain ⟨r, b, -, hw, -, -⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hHpos (n := n) (m := w.scale)
    (by simpa using hn)
  have hw' : w.scale = residueScale n h r b := by rw [hh]; exact hw
  have hwtop : w.scale ≤ top := by
    rcases hVw with rfl | ⟨-, z, -, rfl⟩
    · exact htop
    · change V.scale - (h : ℤ) ≤ top
      omega
  have hchild : V = w ∨ 1 ≤ b ∧ ∃ z ∈ cellIndex d 0 h, w = childWindow h V z := by
    refine hVw.imp_right fun ⟨hdeep, hz⟩ ↦ ⟨Nat.one_le_iff_ne_zero.2 fun hb ↦ ?_, hz⟩
    have hr : (r : ℕ) < h := r.isLt
    simp only [hw', hb, residueScale, Nat.cast_zero, zero_mul, add_zero] at hdeep
    omega
  obtain ⟨Ξ, hΞ, hsize, hparent, hcond⟩ := htree ⟨hγ, hγE', hp, hpr⟩ M hM hrot h hh n r r.isLt e' he'
    b w hw' V top htop hchild
  have hm := measurable_windowShellSum_outsideSigma M M.gamma top w
  have hG : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum M.gamma top w ω ^ 2))
      ∂completedLaw M ≤ 2 := by
    have hX : Measurable (windowShellSum M.gamma top w) :=
      measurable_windowShellSum _ (ω := id) fun k _ ↦
        (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    rw [wtChildren_lintegral_completedLaw M (((hX.pow_const 2).const_mul csg).exp.ennreal_ofReal)]
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      (hGauss M w top)
    exact mul_le_mul_of_nonneg_right hcsg.2 (sq_nonneg _)
  have hshell := (hweight ((min_le_left ..).trans hcR.2) ⟨hγ, hγW', hp, hpr⟩ h hh
    (μ := completedLaw M) (hm.mono (outsideSigma_le_completedSigma M w) le_rfl)
    (windowShellSum_nonneg _ _ _) hG).1
  have hroot := hrobust ⟨hγ, hγR', hp, hpr⟩ M hM hrot h hh n r r.isLt e' e' he' he' b
    ((b : ℤ) - 1) (by omega)
  rw [hh] at hroot
  obtain ⟨hmean, hbound⟩ := exmax_moments_of_H32 hrot hp hCtr hA hn he' r b hw
    (hH32 M hM hrot n hmol e' he' r b) (hfloor hγ hγF' M hM hrot le_rfl he' he' hp) hroot hΞ hsize
    hshell hcond
  exact ⟨hmean, Ξ, hΞ, hsize, hbound, hparent⟩

end IntermittentField
