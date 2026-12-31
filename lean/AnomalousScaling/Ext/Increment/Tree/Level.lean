module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Weighted.Recursion.ChildMoment
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Ext.Increment.Tree.Pair
import all AnomalousScaling.Weighted.Recursion.OneLevel
import AnomalousScaling.Weighted.Recursion.ChildErrors
import AnomalousScaling.Weighted.Recursion.ChildSize
import AnomalousScaling.Weighted.GoodChild.Defect
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore

/-!
# One level of the recursion, for observables

AZ Lemma `l.inc.level` (`sections/14-increments.tex`): the recursion (e.wt.recursion) of Lemma
`l.wt.recursion` holds for an observable of windows. The regularity at the good children is the
one of `exists_weighted_oneLevel_of_one_le`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Prelim

/-- AZ Lemma `l.inc.level`: one level of the weighted recursion for every observable. -/
theorem exists_observable_oneLevel (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Csl ≥ (1 : ℝ), ∃ Cex ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ γ p : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) → 1 ≤ p →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) → rhoC d + 3 ≤ (3 : ℝ) ^ h →
      ∀ {n : ℤ} {O : Window d → (Vec d → ℝ) → ℝ≥0∞}, IsWindowObservable n h p O →
      ∀ {top : ℤ} (w : Window d), n + 2 ≤ w.scale - h → w.scale ≤ top →
      ∀ ω : ℤ → ShellField d,
      let σ := sigmaBar M
      let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
      let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
      let v := childWindow h w
      obsFlat O σ Cδ M.nu top w ω ^ (1 / p) ≤
        ENNReal.ofReal Csl *
          ((∑ j ∈ s, obsFlatAffine O M.nu top (v j) ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, ENNReal.ofReal
            (recursionWeight M.nu σ γ cstar cT cb ε h top w (v j) ω) ^ p *
              obsFlat O σ Cδ M.nu top (v j) ω) / (s.card : ℝ≥0∞)) ^ (1 / p) := by
  obtain ⟨Csl, Cex₀, _, csl, _, _, hCsl, hCex₀, _, hcsl, _, _, _, _, _, hreg, _⟩ :=
    exists_weighted_oneLevel_of_one_le d hd hcstar
  obtain ⟨Cd, hCd, hdef⟩ := exists_defectObservable_le_homogErrorS d hd
  obtain ⟨cb, hcb, herror⟩ := exists_goodChild_recursion_errors d hd hcsl
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₂, hγ₂, hdiff⟩ := hdiff cstar hcstar
  obtain ⟨L, hL⟩ := exists_nat_ge (1 - Real.logb 3 γ₂)
  let Cex : ℝ := max (max 3 (L : ℝ)) (Cex₀ + 2 * Csl * Cd + 2)
  have hCexNum : Cex₀ + 2 * Csl * Cd + 2 ≤ Cex := le_max_right _ _
  have h3Cex : (3 : ℝ) ≤ Cex := (le_max_left _ _).trans (le_max_left _ _)
  have hLCex : (L : ℝ) ≤ Cex := (le_max_right _ _).trans (le_max_left _ _)
  have hCex₀Cex : Cex₀ ≤ Cex := by
    refine le_trans ?_ hCexNum
    have : 0 ≤ 2 * Csl * Cd := by positivity
    linarith only [this]
  refine ⟨Csl, hCsl, Cex, by linarith only [h3Cex], cb, hcb, ?_⟩
  intro κ γ p hκ hg hp M hM Cδ cT hCδ hcT h hh hhex hρ n O hO top w hn hw ω σ ε s v
  have hh3 : 3 ≤ h := by exact_mod_cast h3Cex.trans hhex
  obtain ⟨hγh, hpow⟩ := recursion_block_controls hκ.2.le hg.1 (hg.2.trans (by norm_num)) hh hh3
  have hγ : γ ≤ γ₂ := hγh.trans <| calc
    (3 : ℝ) ^ (1 - (h : ℝ)) ≤ (3 : ℝ) ^ Real.logb 3 γ₂ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL, hLCex, hhex])
    _ = _ := Real.rpow_logb (by norm_num) (by norm_num) hγ₂.1
  have hσ (i : ℤ) : 0 < σ i := (Annealed.sigmaBar M i).2
  have hdiff := (hdiff γ M hM).2 hγ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv : 0 < 1 / p := one_div_pos.2 hp0
  have hCδ0 : 0 ≤ Cδ⁻¹ := inv_nonneg.2 (zero_le_one.trans hCδ)
  have hCex0 : 0 ≤ Cex := by linarith only [h3Cex]
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hroot (x : ℝ≥0∞) : (x ^ p) ^ (1 / p) = x := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, obsFlat]
  refine Finset.sup_le ?_
  intro m hm
  obtain ⟨hwm, hmt⟩ := Finset.mem_Icc.1 hm
  let a := coeffField M.nu m ω
  refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ iSup_le fun hN ↦ ?_
  apply (ENNReal.rpow_le_rpow_iff hinv).1
  rw [hroot]
  refine hO.root_le_child_averages hp hn u.memL2 (ENNReal.ofReal Csl)
    (fun j ↦ obsFlatAffine O M.nu top (v j) ω) (fun j ↦ obsFlat O σ Cδ M.nu top (v j) ω)
    (fun j ↦ ENNReal.ofReal (recursionWeight M.nu σ γ cstar cT cb ε h top w (v j) ω)) ?_
  intro j hj
  let V := v j
  have hsub : V.carrier ⊆ w.carrier := carrier_childWindow_subset hj
  have hV := isDomain_window V
  have hvw : V.scale ≤ w.scale := sub_le_self _ (Int.natCast_nonneg h)
  let uV := u.restrict hV.1 hsub
  have huV : IsAdmissiblePair V a uV g :=
    ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
      isDivFormWeakSolutionOn_restrict hV.1 hsub hu.2⟩
  have ha : IsUniformlyElliptic w.carrier a :=
    coeffField_isUniformlyElliptic M.nu_pos m ω (isDomain_window w).2.1
  have haV : IsUniformlyElliptic V.carrier a := coeffField_isUniformlyElliptic M.nu_pos m ω hV.2.1
  have hmem : m ∈ Finset.Icc V.scale top := Finset.mem_Icc.2 ⟨hvw.trans hwm, hmt⟩
  have hA : obsAffine O V a ≤ obsFlatAffine O M.nu top V ω :=
    Finset.le_sup (f := fun m ↦ obsAffine O V (coeffField M.nu m ω)) hmem
  have hB : obsMaximal O σ Cδ V a ≤ obsFlat O σ Cδ M.nu top V ω :=
    Finset.le_sup (f := fun m ↦ obsMaximal O σ Cδ V (coeffField M.nu m ω)) hmem
  have hdif : (w.scale : ℝ) - (V.scale : ℝ) = h := by
    change (w.scale : ℝ) - ((w.scale - (h : ℤ) : ℤ) : ℝ) = h
    push_cast
    ring
  have hratio := (hdiff V.scale w.scale hvw).2.1
  rw [hdif] at hratio
  have hγ4 : γ ≤ 1 / 4 := hg.2.trans (by norm_num)
  change O V uV.toFun ^ (1 / p) ≤ _
  by_cases hgood : windowShellSum γ top w ω ≤ thetaOne cT cstar γ h ∧
      windowShellSum γ w.scale V ω ≤ thetaOne cT cstar γ h / 2 ∧
      ω ∉ badEvent M.nu σ cb h V
  · obtain ⟨hx, hZ, hb⟩ := hgood
    have hυ : recursionWeight M.nu σ γ cstar cT cb ε h top w V ω = ε :=
      recursionWeight_eq_of_good M.nu σ hx hZ hb
    have hσratio (i : ℤ) := (hdiff i i le_rfl).2.2
    obtain ⟨hsmall, H, hH, he⟩ := herror hg.1 hcstar M.nu_pos hcT.1.le hcT.2 hσ hσratio
      (show 2 ≤ h by omega) hpow hρ hj hwm hmt ω hx hZ hb
    have hsym (y : Vec d) : symmPart (a y) = M.nu • (1 : Mat d) := by
      ext i k
      have H := coeffField_add_swap M.nu m ω y i k
      change (a y i k + a y k i) / 2 = M.nu * (1 : Mat d) i k
      linarith only [H]
    obtain ⟨hslope, hE, _⟩ := hreg hκ hg M hM hCδ hh (hCex₀Cex.trans hhex) w j hj a ha
      (Filter.Eventually.of_forall hsym) hsmall u g hu hN
    let ξ := affineSlope V.carrier hV uV.toScalarL2
    obtain ⟨c, hfit⟩ := (eq_affineSlope_iff V.carrier hV uV.toScalarL2 ξ).1 rfl
    have hfit' : IsAffineMinimizer V.carrier uV.toFun c ξ :=
      (Schauder.isAffineMinimizer_congr_ae uV.memL2.coeFn_toLp c ξ).1 hfit
    let e := homogErrorS (1 / 16) V.rot V.centre V.scale (fun y ↦ a y - H) (σ V.scale)
    have hχ := hdef V a haV M.nu M.nu_pos (Filter.Eventually.of_forall hsym) H hH
      (σ V.scale) (hσ V.scale)
    have hh1 : (h : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ h by omega))
    have heinv : e ≤ (h : ℝ)⁻¹ := he.trans (mul_le_of_le_one_left (by positivity) hcsl.2)
    have hd' : defectObservable V a ≤ ENNReal.ofReal (2 * Cd * (h : ℝ)⁻¹) :=
      hχ.trans (ENNReal.ofReal_le_ofReal
        (recursion_ofReal_affine_defect (homogErrorS_nonneg (by norm_num) ..)
          (zero_le_one.trans hCd) heinv hh1))
    have hf := recursion_child_forcing hσ hγ4 hsub hratio u.toFun g hN
    let r : ℝ := (3 : ℝ) ^ (-((h : ℝ) / 4))
    let S : ℝ := r + (h : ℝ)⁻¹ + Cδ⁻¹
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hh0 : 0 ≤ (h : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg h)
    have hcoeff : Cex₀ * S + Csl * (2 * Cd * (h : ℝ)⁻¹) + 2 * r ≤ ε := by
      have h1 : (h : ℝ)⁻¹ ≤ S := by dsimp only [S]; linarith only [hr0, hCδ0]
      have h2 : r ≤ S := by dsimp only [S]; linarith only [hh0, hCδ0]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Csl * Cd by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 two_pos.le
      have h5 := mul_le_mul_of_nonneg_right hCexNum (hh0.trans h1)
      change _ ≤ Cex * S
      linarith only [h3, h4, h5]
    rw [hυ]
    refine (hO.root_le_affine_add_maximal hp0 hn σ Cδ haV huV hfit' hslope
      (B := ENNReal.ofReal ε) ENNReal.ofReal_ne_top ?_).trans
      (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow hA hinv.le) _)
        (mul_le_mul_right (ENNReal.rpow_le_rpow hB hinv.le) _))
    refine le_trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hE)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hslope) hd')) hf) ?_
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hCsl), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hcoeff
  · have hυ := badConstant_le_recursionWeight M.nu σ hε hgood
    have hsize := child_normalizedSize_le_badConstant hσ hγ4 hj hratio u.memL2 g hN
    have H := hO.le_obsMaximal hp0 hn huV ENNReal.ofReal_ne_top hsize
    have H' := ENNReal.rpow_le_rpow (H.trans (mul_le_mul_right hB _)) hinv.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv.le, hroot] at H'
    exact H'.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hυ) _).trans
      (le_add_of_nonneg_left zero_le))

end AnomalousScaling.Weighted
