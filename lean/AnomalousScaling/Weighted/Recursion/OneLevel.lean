module

public import AnomalousScaling.Weighted.Recursion.ChildMoment
public import AnomalousScaling.Weighted.GoodChild.Regularity
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Weighted.Recursion.Average
import AnomalousScaling.Weighted.Recursion.ChildErrors
import AnomalousScaling.Weighted.Recursion.ChildSize
import AnomalousScaling.Weighted.GoodChild.Defect
import AnomalousScaling.Weighted.Affine.OneStep
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Common.Range.Arithmetic
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore

/-!
# One level of the weighted recursion

AZ Lemma l.wt.recursion and (e.wt.recursion), sections/08-weighted.tex:301–332,
with the choice of `c_b` at 08:321 which Lemma l.wt.leaf uses.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Prelim

variable {d : ℕ}

private theorem recursion_three_pow_ge (n : ℕ) : (2 : ℝ) * (n + 3) ≤ (3 : ℝ) ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith only [ih, hn]

private theorem recursion_block_controls {κ γ : ℝ} (hκ : κ ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {h : ℕ} (hh : (h : ℤ) = blockLength κ γ) (h3 : 3 ≤ h) :
    γ ≤ (3 : ℝ) ^ (1 - (h : ℝ)) ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 := by
  have H := AnomalousScaling.Range.block_length_bounds hh
  have hlog := Real.logb_nonpos (by norm_num : (1 : ℝ) < 3) hγ.le hγ1
  have hk := mul_le_mul_of_nonneg_right hκ (abs_nonneg (Real.logb 3 γ))
  rw [one_mul, abs_of_nonpos hlog] at hk
  rw [abs_of_nonpos hlog] at H
  have hγh : γ ≤ (3 : ℝ) ^ (1 - (h : ℝ)) := by
    calc
      γ = (3 : ℝ) ^ Real.logb 3 γ := (Real.rpow_logb (by norm_num) (by norm_num) hγ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [H.2, hk])
  refine ⟨hγh, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3
  have hpow : (3 : ℝ) ^ (1 - ((3 + n : ℕ) : ℝ)) = ((3 : ℝ) ^ (n + 2))⁻¹ := by
    rw [show 1 - ((3 + n : ℕ) : ℝ) = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hpow] at hγh
  have hw : γ * ((3 + n : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hγh (Nat.cast_nonneg _)).trans ?_
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos three_pos _)]
    have H := recursion_three_pow_ge n
    push_cast
    linarith only [H]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

private theorem recursion_ofReal_affine_defect {E K h : ℝ} (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hch : E ≤ h) (hh : h ≤ 1) :
    K * E * (1 + E) ≤ 2 * K * h := by
  calc
    _ ≤ (K * E) * 2 := mul_le_mul_of_nonneg_left (by linarith only [hch, hh]) (mul_nonneg hK hE)
    _ ≤ _ := by
      rw [mul_comm _ 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hch (mul_nonneg two_pos.le hK)

private theorem recursion_child_forcing {σ : ℤ → ℝ} (hσ : ∀ i, 0 < σ i)
    {Cδ γ : ℝ} (hγ : γ ≤ 1 / 4) {h : ℕ} {l : ℤ} {Q W : Set (Vec d)} (hsub : Q ⊆ W)
    (hratio : σ l ≤ 2 * (3 : ℝ) ^ (γ * (h : ℝ)) * σ (l - h))
    (u : Vec d → ℝ) (g : Vec d → Vec d) (hN : normalizedSize σ Cδ l W u g ≤ 1) :
    ENNReal.ofReal Cδ * sizeDelta σ (l - h) Q g ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (-((h : ℝ) / 4))) := by
  have hdif : (l : ℝ) - ((l - (h : ℤ) : ℤ) : ℝ) = h := by push_cast; ring
  have hforce := AnomalousScaling.Prelim.sizeDelta_le_of_diffusivityRatio (l' := l - h) (l := l) (γ := γ) hσ hsub
    (by rw [hdif]; exact hratio) g
  rw [hdif] at hforce
  have H : ENNReal.ofReal Cδ * sizeDelta σ l W g ≤ 1 :=
    (le_add_of_nonneg_left (zero_le : 0 ≤ ENNReal.ofReal (cubeOscillation W l u))).trans hN
  have hcoef : (3 : ℝ) ^ (-((1 / 2 - γ) * (h : ℝ))) ≤ (3 : ℝ) ^ (-((h : ℝ) / 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [mul_nonneg (sub_nonneg.2 hγ) (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  calc
    _ ≤ ENNReal.ofReal Cδ * (ENNReal.ofReal (2 * (3 : ℝ) ^ (-((1 / 2 - γ) * (h : ℝ)))) *
        sizeDelta σ l W g) := mul_le_mul_right hforce _
    _ ≤ _ := by
      rw [mul_left_comm]
      exact (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcoef two_pos.le)) _).trans
          (by simpa only [mul_one] using mul_le_mul_right H _)

/-- AZ Lemma l.wt.recursion. The constants are chosen before the model,
the block length, the exponent, the windows and the sample.

The recursion holds with every `cb' ∈ (0, cb]` in the bad events. For Lemma l.wt.leaf the
statement also records the choice of `cb` at 08:321, `(2 + 8 Cpe) cb ≤ csl`, together with what
`cpe`, `Cpe` are (the constants of (e.wt.perturb)) and what `csl`, `Csl` are (those of
Lemma l.wt.goodchild). -/
theorem exists_weighted_oneLevel_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Csl Cex cb csl Cpe cpe : ℝ, 1 ≤ Csl ∧ 1 ≤ Cex ∧ cb ∈ Set.Ioc 0 1 ∧
      csl ∈ Set.Ioc 0 1 ∧ 1 ≤ Cpe ∧ 0 < cpe ∧
      (2 + 8 * Cpe) * cb ≤ csl ∧ 8 * cb ≤ cpe ∧
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
        IsUniformlyElliptic (rotCube R x i) a → ∀ σ : ℝ, 0 < σ →
        ∀ q : Vec d → Mat d, IsSkewW2Infty (rotCube R x i) q →
        skewSize σ i (rotCube R x i) q ≤ ENNReal.ofReal cpe →
        homogErrorS (1 / 32) R x i a σ ≤ 1 →
          homogErrorS (1 / 32) R x i
              (fun y ↦ a y + (q y - volumeAverageMat (rotCube R x i) q)) σ ≤
            2 * homogErrorS (1 / 32) R x i a σ +
              Cpe * (skewSize σ i (rotCube R x i) q).toReal) ∧
      (∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) →
        ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ {Cδ : ℝ}, 1 ≤ Cδ →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
        ∀ (w : Window d) (j : Fin d → ℤ) (hj : j ∈ cellIndex d 0 h)
          (a : CoeffField d), IsUniformlyElliptic w.carrier a →
        (∀ᵐ x ∂volume.restrict w.carrier, symmPart (a x) = M.nu • (1 : Mat d)) →
        let v := childWindow h w j
        let R : Mat d := w.rot
        let σ := sigmaBar M
        let Q := fun i ↦ rotCube R v.centre i
        (∀ i ∈ Finset.Icc v.scale (w.scale - 1), ∃ H : Mat d, matTranspose H = -H ∧
          homogErrorS (1 / 32) R v.centre i (fun x ↦ a x - H) (σ i) ≤ csl * (h : ℝ)⁻¹) →
        ∀ (u : H1Function w.carrier) (g : Vec d → Vec d), IsAdmissiblePair w a u g →
          normalizedSize σ Cδ w.scale w.carrier u.toFun g ≤ 1 →
          let hV := rotCube_isDomain w.rot.2 v.centre v.scale
          let uV := u.restrict hV.1 (rotCube_child_subset hj (.inr rfl))
          let B := Q (v.scale + 1)
          vecNorm (affineSlope (Q v.scale) hV uV.toScalarL2) ≤ Csl ∧
          affineExcess (Q v.scale) u.toFun ≤
            Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹) ∧
          (3 : ℝ) ^ (-v.scale) *
            normalizedL2On B (fun x ↦ u.toFun x - volumeAverage B u.toFun) ≤ Cex) ∧
      ∀ {κ γ p : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) → 1 ≤ p →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {cb' : ℝ}, cb' ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
      ∀ {n top : ℤ} (w : Window d), n + 2 ≤ w.scale - h → w.scale ≤ top →
      ∀ (e' : Vec d), e' ≠ 0 →
      ∀ ω : ℤ → ShellField d,
      let σ := sigmaBar M
      let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
      let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
      let v := childWindow h w
      let υ := fun j ↦ recursionWeight M.nu σ γ cstar cT cb' ε h top w (v j) ω
      flatObservable σ Cδ M.nu n e' p top w ω ^ (1 / p) ≤
        ENNReal.ofReal Csl *
          ((∑ j ∈ s, flatAffineObservable M.nu n e' p top (v j) ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, ENNReal.ofReal (υ j) ^ p * flatObservable σ Cδ M.nu n e' p top (v j) ω) /
          (s.card : ℝ≥0∞)) ^ (1 / p) := by
  obtain ⟨k, γ₁, Csl, csl, C, hk, hγ₁, hCsl, hcsl, hC, hreg⟩ :=
    exists_goodChild_regularity d hcstar
  obtain ⟨Cd, hCd, hdef⟩ := exists_defectObservable_le_homogErrorS d hd
  obtain ⟨cb₀, hcb₀, herror⟩ := exists_goodChild_recursion_errors d hd hcsl
  obtain ⟨cpe, hcpe, Cpe, hCpe, hpert⟩ := exists_homogErrorS_add_skew_le_two_mul d hd
  obtain ⟨_, _, hdiff⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₂, hγ₂, hdiff⟩ := hdiff cstar hcstar
  obtain ⟨L, hL⟩ := exists_nat_ge (1 - Real.logb 3 (min γ₁ γ₂))
  obtain ⟨J, hJ⟩ := exists_nat_ge (Real.logb 3 (rhoC d + 3))
  let Cex : ℝ := max ((max (k + 1 : ℕ) L : ℕ) : ℝ) (max (J : ℝ) (C + 2 * Csl * Cd + 2))
  have hCexNum : C + 2 * Csl * Cd + 2 ≤ Cex := (le_max_right _ _).trans (le_max_right _ _)
  have hkCex : ((k + 1 : ℕ) : ℝ) ≤ Cex :=
    (Nat.cast_le.2 (le_max_left (k + 1) L)).trans (le_max_left _ _)
  have hLCex : (L : ℝ) ≤ Cex :=
    (Nat.cast_le.2 (le_max_right (k + 1) L)).trans (le_max_left _ _)
  have hCex : 1 ≤ Cex := (show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k).trans hkCex
  have hD : 0 < 2 + 8 * Cpe := by positivity
  let cb : ℝ := min cb₀ (min (cpe / 8) (csl / (2 + 8 * Cpe)))
  have hcb : cb ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min hcb₀.1 (lt_min (by positivity) (div_pos hcsl.1 hD)), (min_le_left _ _).trans hcb₀.2⟩
  have hcbsl : (2 + 8 * Cpe) * cb ≤ csl :=
    (le_div_iff₀' hD).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hcbpe : 8 * cb ≤ cpe :=
    (le_div_iff₀' (by norm_num)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hblock : ∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
      k + 1 ≤ h ∧ γ ≤ min γ₁ γ₂ ∧ (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 := by
    intro κ γ hκ hg h hh hhex
    have hkH : k + 1 ≤ h := by exact_mod_cast hkCex.trans hhex
    have ⟨hγh, hpow⟩ := recursion_block_controls hκ.2.le hg.1 (hg.2.trans (by norm_num)) hh
      (by omega : 3 ≤ h)
    refine ⟨hkH, hγh.trans ?_, hpow⟩
    calc
      _ ≤ (3 : ℝ) ^ Real.logb 3 (min γ₁ γ₂) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL, hLCex, hhex])
      _ = _ := Real.rpow_logb (by norm_num) (by norm_num) (lt_min hγ₁.1 hγ₂.1)
  refine ⟨Csl, Cex, cb, csl, Cpe, cpe, hCsl, hCex, hcb, hcsl, hCpe, hcpe, hcbsl, hcbpe,
    hpert, ?_, ?_⟩
  · intro κ γ hκ hg M hM Cδ hCδ h hh hhex w j hj a ha hsym v R σ Q hsmall u g hu hN hV uV B
    obtain ⟨hkH, hγ, -⟩ := hblock hκ hg hh hhex
    have hCC : C ≤ Cex :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Csl * Cd + 2)).trans
        (by rw [← add_assoc]; exact hCexNum)
    obtain ⟨hslope, hE, hB⟩ := hreg γ M hM (hγ.trans (min_le_left _ _)) Cδ hCδ h hkH
      w j hj a ha hsym hsmall u g hu hN
    have hCδ0 : 0 ≤ Cδ⁻¹ := inv_nonneg.2 (zero_le_one.trans hCδ)
    exact ⟨hslope, hE.trans (mul_le_mul_of_nonneg_right hCC (by positivity)), hB.trans hCC⟩
  intro κ γ p hκ hg hp M hM Cδ cT hCδ hcT cb' hcb' h hh hhex n top w hn hw e' he' ω σ ε s v υ
  obtain ⟨hkH, hγ, hpow⟩ := hblock hκ hg hh hhex
  have hρ : rhoC d + 3 ≤ (3 : ℝ) ^ h := by
    have H : (J : ℝ) ≤ h := ((le_max_left _ _).trans (le_max_right _ _) : (J : ℝ) ≤ Cex).trans hhex
    rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num)
      (show 0 < rhoC d + 3 by unfold rhoC rho2; positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hJ.trans H)
  have hσ (i : ℤ) : 0 < σ i := (Annealed.sigmaBar M i).2
  have hdiff := (hdiff γ M hM).2 (hγ.trans (min_le_right _ _))
  have hp1 := hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hinv : 0 < 1 / p := one_div_pos.2 hp0
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [flatObservable]
  refine Finset.sup_le ?_
  intro m hm
  obtain ⟨hwm, hmt⟩ := Finset.mem_Icc.1 hm
  let a := coeffField M.nu m ω
  refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ iSup_le fun hN ↦ ?_
  apply (ENNReal.rpow_le_rpow_iff hinv).1
  rw [← ENNReal.rpow_mul, mul_comm p, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine windowCellMoment_root_le_child_averages hn e' hp1 u.grad
    (ENNReal.ofReal Csl) (fun j ↦ flatAffineObservable M.nu n e' p top (v j) ω)
    (fun j ↦ flatObservable σ Cδ M.nu n e' p top (v j) ω) (fun j ↦ ENNReal.ofReal (υ j)) ?_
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
  have hA : affineObservable n e' p V a ≤ flatAffineObservable M.nu n e' p top V ω :=
    Finset.le_sup (f := fun m ↦ affineObservable n e' p V (coeffField M.nu m ω)) hmem
  have hB : maximalObservable σ Cδ n e' p V a ≤ flatObservable σ Cδ M.nu n e' p top V ω :=
    Finset.le_sup (f := fun m ↦ maximalObservable σ Cδ n e' p V (coeffField M.nu m ω)) hmem
  have hdif : (w.scale : ℝ) - (V.scale : ℝ) = h := by
    change (w.scale : ℝ) - ((w.scale - (h : ℤ) : ℤ) : ℝ) = h
    push_cast
    ring
  have hratio := (hdiff V.scale w.scale hvw).2.1
  rw [hdif] at hratio
  have hγ4 : γ ≤ 1 / 4 := (hγ.trans (min_le_left _ _)).trans hγ₁.2
  change ENNReal.ofReal (windowCellMoment n e' p V uV.grad) ^ (1 / p) ≤ _
  by_cases hgood : windowShellSum γ top w ω ≤ thetaOne cT cstar γ h ∧
      windowShellSum γ w.scale V ω ≤ thetaOne cT cstar γ h / 2 ∧
      ω ∉ badEvent M.nu σ cb' h V
  · obtain ⟨hx, hZ, hb⟩ := hgood
    have hυ : υ j = ε := recursionWeight_eq_of_good M.nu σ hx hZ hb
    have hσratio (i : ℤ) := (hdiff i i le_rfl).2.2
    have hcb₀' : cb' ≤ cb₀ := hcb'.2.trans (min_le_left _ _)
    have hb₀ : ω ∉ badEvent M.nu σ cb₀ h V := fun ⟨i, hi, hlt⟩ ↦
      hb ⟨i, hi, (div_le_div_of_nonneg_right hcb₀' (Nat.cast_nonneg h)).trans_lt hlt⟩
    obtain ⟨hsmall, H, hH, he⟩ := herror hg.1 hcstar M.nu_pos hcT.1.le
      (hcT.2.trans (min_le_left _ _)) hσ hσratio (show 2 ≤ h by omega) hpow hρ hj hwm hmt ω
      hx hZ hb₀
    have hsym (y : Vec d) : symmPart (a y) = M.nu • (1 : Mat d) := by
      ext i k
      have H := coeffField_add_swap M.nu m ω y i k
      change (a y i k + a y k i) / 2 = M.nu * (1 : Mat d) i k
      linarith only [H]
    obtain ⟨hslope, hE, _⟩ := hreg γ M hM (hγ.trans (min_le_left _ _)) Cδ hCδ h hkH
      w j hj a ha (Filter.Eventually.of_forall hsym) hsmall u g hu hN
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
    have hcoeff : C * S + Csl * (2 * Cd * (h : ℝ)⁻¹) + 2 * r ≤ ε := by
      have hS0 : 0 ≤ S := by dsimp only [S, r]; positivity
      have h1 : (h : ℝ)⁻¹ ≤ S := by
        dsimp only [S, r]
        linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-((h : ℝ) / 4)),
          inv_nonneg.2 (zero_le_one.trans hCδ)]
      have h2 : r ≤ S := by
        dsimp only [S]
        linarith only [inv_nonneg.2 (Nat.cast_nonneg h : (0 : ℝ) ≤ h),
          inv_nonneg.2 (zero_le_one.trans hCδ)]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Csl * Cd by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 two_pos.le
      have h5 := mul_le_mul_of_nonneg_right hCexNum hS0
      change _ ≤ Cex * S
      linarith only [h3, h4, h5]
    rw [hυ]
    refine (goodChild_cellMoment_root_le σ Cδ he' hp1 hn haV huV hfit'
      (zero_le_one.trans hCsl) (by positivity) (by positivity) hslope hE hd' hf).trans ?_
    exact add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow hA hinv.le) _)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) (ENNReal.rpow_le_rpow hB hinv.le))
  · have hυ := badConstant_le_recursionWeight M.nu σ hε hgood
    have hsize := child_normalizedSize_le_badConstant hσ hγ4 hj hratio u.memL2 g hN
    have hhom := ofReal_windowCellMoment_le_maximalObservable σ Cδ he' hp0 hn haV huV
    have H := hhom.trans (mul_le_mul' (ENNReal.rpow_le_rpow hsize hp0.le) hB)
    have H' := ENNReal.rpow_le_rpow H hinv.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv.le, ← ENNReal.rpow_mul,
      mul_comm p, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at H'
    exact H'.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal hυ) _).trans
      (le_add_of_nonneg_left zero_le))

/-- The order-two specialization. -/
theorem exists_weighted_oneLevel (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Csl Cex cb csl Cpe cpe : ℝ, 1 ≤ Csl ∧ 1 ≤ Cex ∧ cb ∈ Set.Ioc 0 1 ∧
      csl ∈ Set.Ioc 0 1 ∧ 1 ≤ Cpe ∧ 0 < cpe ∧
      (2 + 8 * Cpe) * cb ≤ csl ∧ 8 * cb ≤ cpe ∧
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
        IsUniformlyElliptic (rotCube R x i) a → ∀ σ : ℝ, 0 < σ →
        ∀ q : Vec d → Mat d, IsSkewW2Infty (rotCube R x i) q →
        skewSize σ i (rotCube R x i) q ≤ ENNReal.ofReal cpe →
        homogErrorS (1 / 32) R x i a σ ≤ 1 →
          homogErrorS (1 / 32) R x i
              (fun y ↦ a y + (q y - volumeAverageMat (rotCube R x i) q)) σ ≤
            2 * homogErrorS (1 / 32) R x i a σ +
              Cpe * (skewSize σ i (rotCube R x i) q).toReal) ∧
      (∀ {κ γ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) →
        ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ {Cδ : ℝ}, 1 ≤ Cδ →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
        ∀ (w : Window d) (j : Fin d → ℤ) (hj : j ∈ cellIndex d 0 h)
          (a : CoeffField d), IsUniformlyElliptic w.carrier a →
        (∀ᵐ x ∂volume.restrict w.carrier, symmPart (a x) = M.nu • (1 : Mat d)) →
        let v := childWindow h w j
        let R : Mat d := w.rot
        let σ := sigmaBar M
        let Q := fun i ↦ rotCube R v.centre i
        (∀ i ∈ Finset.Icc v.scale (w.scale - 1), ∃ H : Mat d, matTranspose H = -H ∧
          homogErrorS (1 / 32) R v.centre i (fun x ↦ a x - H) (σ i) ≤ csl * (h : ℝ)⁻¹) →
        ∀ (u : H1Function w.carrier) (g : Vec d → Vec d), IsAdmissiblePair w a u g →
          normalizedSize σ Cδ w.scale w.carrier u.toFun g ≤ 1 →
          let hV := rotCube_isDomain w.rot.2 v.centre v.scale
          let uV := u.restrict hV.1 (rotCube_child_subset hj (.inr rfl))
          let B := Q (v.scale + 1)
          vecNorm (affineSlope (Q v.scale) hV uV.toScalarL2) ≤ Csl ∧
          affineExcess (Q v.scale) u.toFun ≤
            Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹) ∧
          (3 : ℝ) ^ (-v.scale) *
            normalizedL2On B (fun x ↦ u.toFun x - volumeAverage B u.toFun) ≤ Cex) ∧
      ∀ {κ γ p : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) → 2 ≤ p →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {Cδ cT : ℝ}, 1 ≤ Cδ → cT ∈ Set.Ioc 0 cb →
      ∀ {cb' : ℝ}, cb' ∈ Set.Ioc 0 cb →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ → Cex ≤ (h : ℝ) →
      ∀ {n top : ℤ} (w : Window d), n + 2 ≤ w.scale - h → w.scale ≤ top →
      ∀ (e' : Vec d), e' ≠ 0 →
      ∀ ω : ℤ → ShellField d,
      let σ := sigmaBar M
      let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
      let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
      let v := childWindow h w
      let υ := fun j ↦ recursionWeight M.nu σ γ cstar cT cb' ε h top w (v j) ω
      flatObservable σ Cδ M.nu n e' p top w ω ^ (1 / p) ≤
        ENNReal.ofReal Csl *
          ((∑ j ∈ s, flatAffineObservable M.nu n e' p top (v j) ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, ENNReal.ofReal (υ j) ^ p * flatObservable σ Cδ M.nu n e' p top (v j) ω) /
          (s.card : ℝ≥0∞)) ^ (1 / p) := by
  obtain ⟨Csl, Cex, cb, csl, Cpe, cpe, hsl, hex, hb, hsl', hpe, hpe', hcb, hcb', hpert, hreg, hrec⟩ :=
    exists_weighted_oneLevel_of_one_le d hd hcstar
  exact ⟨Csl, Cex, cb, csl, Cpe, cpe, hsl, hex, hb, hsl', hpe, hpe', hcb, hcb', hpert, hreg,
    fun hk hg hp ↦ hrec hk hg (one_le_two.trans hp)⟩

end AnomalousScaling.Weighted
