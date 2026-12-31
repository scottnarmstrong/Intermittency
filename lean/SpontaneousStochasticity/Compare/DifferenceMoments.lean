module

public import SpontaneousStochasticity.Compare.CorrectorMoments
public import SpontaneousStochasticity.Compare.CoefficientDifferenceMoments
public import SpontaneousStochasticity.Compare.WeakCompactness
import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.Compare.Inverse

/-! # The uniform L³² estimate on the corrector difference quotient -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory Filter EuclideanProjection
open scoped ENNReal NNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_eLpNorm64_shift (hP : ShellLaw d gamma cstar P)
    (y : Vec d) (G : ShellGradientL2 P) :
    eLpNorm (⇑(comparisonPullback hP y G)) 64 P.toMeasure = eLpNorm (⇑G) 64 P.toMeasure := by
  rw [eLpNorm_congr_ae (ae_comparisonPullback hP y G)]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable G) (Shell.measurePreserving_translate hP y)

private theorem comparison_eLpNorm64_gradient_add (e : Vec d) (he : vecNorm e = 1)
    (F : ShellGradientL2 P) (hF : eLpNorm (⇑F) 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3)) :
    eLpNorm (⇑(Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F)) 64 P.toMeasure ≤
      ENNReal.ofReal (4 / 3) := by
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure (HilbertVec.ofVec e)
  have he₀ : eLpNorm (⇑e₀) 64 P.toMeasure = 1 := by
    rw [eLpNorm_congr_ae (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e))]
    change eLpNorm (fun _ : ShellSequence d => HilbertVec.ofVec e) 64 P.toMeasure = 1
    rw [eLpNorm_const' _ (by norm_num) (by simp), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm]
    change ENNReal.ofReal (vecNorm e) = _
    rw [he, ENNReal.ofReal_one]
  rw [eLpNorm_congr_ae (Lp.coeFn_add e₀ F)]
  calc
    _ ≤ eLpNorm (⇑e₀) 64 P.toMeasure + eLpNorm (⇑F) 64 P.toMeasure :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := by
      rw [he₀, show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one]
      exact add_le_add_right hF _

private theorem comparison_eLpNorm32_quotient_load (hP : ShellLaw d gamma cstar P)
    (y : Vec d) (δ : ℝ) (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (hs : |sign| = 1) (G : ShellGradientL2 P) {M : ℝ} (_hM : 0 ≤ M)
    (hD : eLpNorm (⇑(comparisonDifferenceQuotient hP y δ K)) 64 P.toMeasure ≤ ENNReal.ofReal M)
    (hG : eLpNorm (⇑G) 64 P.toMeasure ≤ ENNReal.ofReal (4 / 3)) :
    let H := sign • shellBoundedCoefficientOperator (comparisonDifferenceQuotient hP y δ K)
      (comparisonPullback hP y G)
    eLpNorm (⇑H) 32 P.toMeasure ≤ ENNReal.ofReal ((4 / 3) * M) := by
  intro H
  let D := comparisonDifferenceQuotient hP y δ K
  let G' := comparisonPullback hP y G
  let T := shellBoundedCoefficientOperator D G'
  have hG' := (comparison_eLpNorm64_shift hP y G).trans_le hG
  let : ENNReal.HolderTriple 64 64 32 := by
    have hh : (64 : ℝ).HolderTriple 64 32 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hb : Continuous (Function.uncurry fun (A : HilbertVec d →L[ℝ] HilbertVec d)
      (v : HilbertVec d) => A v) := continuous_fst.clm_apply continuous_snd
  have hHolder := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (r := 32) (p := 64) (q := 64) (f := ⇑D) (g := ⇑G') (fun A v => A v) 1 hb
    (Lp.aestronglyMeasurable D) (Lp.aestronglyMeasurable G')
    (ae_of_all _ fun j => by simpa only [NNReal.coe_one, one_mul] using (D j).le_opNorm (G' j))
  change eLpNorm (⇑(sign • T)) 32 P.toMeasure ≤ _
  rw [eLpNorm_congr_ae (Lp.coeFn_smul sign T), eLpNorm_const_smul,
    ← ofReal_norm, Real.norm_eq_abs, hs, ENNReal.ofReal_one, one_mul,
    eLpNorm_congr_ae (ae_shellBoundedCoefficientOperator_apply D G')]
  simp only [ENNReal.coe_one, one_mul] at hHolder
  refine hHolder.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3), mul_comm]
  gcongr

/-- The probability-space difference quotient has the uniform L³² bound
used to construct the stationary weak derivative. This proof assumes `l.stationary.riesz` (the sharp
estimate `Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm` on the common domain) and its
Euclidean form. -/
theorem comparisonCorrector_difference_eLpNorm_le_cond
    (hProjection : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (_hd : 2 ≤ d) (_hP : ShellLaw d gamma cstar P) {p : ℝ}, 2 ≤ p →
      ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
        let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
          eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
            eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
        MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
          eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
            C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure)
    (hEuclidean : ∀ {d : ℕ} (hd : 2 ≤ d) {p : ℝ}, 2 ≤ p → p ≤ 64 →
      (⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
        eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
          eLpNorm (⇑f.1) (ENNReal.ofReal p) volume) ≤ ‖euclideanGradientProjection64 hd‖ₑ)
    (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (sign : ℝ) (hs : |sign| = 1) (e : Vec d), vecNorm e = 1 →
              ∀ (i : Fin d) (δ : ℝ), δ ≠ 0 → |δ| < (3 : ℝ) ^ (m + h0) / 2 →
                let F := comparisonCorrector hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
                eLpNorm (⇑(comparisonDifferenceQuotient hP (δ • basisVec i) δ F)) 32 P.toMeasure ≤
                  ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))) := by
  have h64 : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
      (F : ShellGradientL2 P), MemLp (⇑F) 64 P.toMeasure →
        MemLp (⇑(comparisonProjection P F)) 64 P.toMeasure ∧
          eLpNorm (⇑(comparisonProjection P F)) 64 P.toMeasure ≤
            ‖euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑F) 64 P.toMeasure := by
    intro n g c P hdim hP F hF
    have h := hProjection hdim hP (p := 64) (by norm_num) F
    have hE := hEuclidean hdim (p := 64) (by norm_num) le_rfl
    simp only [ENNReal.ofReal_ofNat] at h hE
    refine ⟨(h hF).1, (h hF).2.trans ?_⟩
    gcongr
  obtain ⟨g0, C0, hg0, hg032, hC0, hBd⟩ :=
    clippedUpperBlock_difference_eLpNorm_le d cstar hcstar hL hpsi hzero
  let C := (4 / 3) * ‖euclideanGradientProjection64 hd‖ * (4 / 3) * C0
  have hC : 0 < C := mul_pos
    (mul_pos (mul_pos (by norm_num) (comparison_euclideanProjection64_norm_pos hd)) (by norm_num)) hC0
  refine ⟨g0, C, hg0, hg032, hC, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter sign hs e he i δ hδ hδs F
  let K := clippedUpperBlockOperator hP nu m h h0 hd hL.continuous hpsi hzero
  let G := Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F
  let y := δ • basisVec i
  let V := comparisonDifferenceQuotient hP y δ F
  let H := sign • shellBoundedCoefficientOperator (comparisonDifferenceQuotient hP y δ K)
    (comparisonPullback hP y G)
  let M := C0 * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))
  have hF := comparisonCorrector_spec hP nu m h h0 hd hL.continuous hpsi hzero sign hs e
  have hV : IsComparisonSolution K sign H V := comparison_corrector_difference_equation
    hP K sign e F hF y δ
  obtain ⟨hFp, hFn⟩ := comparisonCorrector_memLp64_cond h64 hP nu m h h0 hd hL.continuous
    hpsi hzero sign hs e he
  have hFₑ : eLpNorm (⇑F) 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_toReal hFp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hFn
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : eLpNorm (⇑H) 32 P.toMeasure ≤ ENNReal.ofReal ((4 / 3) * M) :=
    comparison_eLpNorm32_quotient_load hP y δ K sign hs G hM
    (hBd gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 hh hquarter hd i δ hδ hδs)
    (comparison_eLpNorm64_gradient_add e he F hFₑ)
  have hHp : MemLp (⇑H) 32 P.toMeasure := hH.trans_lt ENNReal.ofReal_lt_top
  have hHp' : MemLp (⇑H) (ENNReal.ofReal 32) P.toMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using hHp
  obtain ⟨V', hV', hpV', hn, huniq, _⟩ :=
    existsUnique_comparison_inverse_cond hProjection hEuclidean hP nu m h h0 hd
      hL.continuous hpsi hzero sign hs 32 (by norm_num) (by norm_num) H hHp'
  have hVV' : V = V' := huniq V hV
  change eLpNorm (⇑V) 32 P.toMeasure ≤ _
  rw [hVV']
  simp only [ENNReal.ofReal_ofNat] at hpV' hn
  rw [← ENNReal.ofReal_toReal hpV'.eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  change lpNorm (⇑V') 32 P.toMeasure ≤ _
  refine hn.trans ?_
  have hCz := hEuclidean hd (p := 32) (by norm_num) (by norm_num)
  simp only [ENNReal.ofReal_ofNat] at hCz
  have hcz := ENNReal.toReal_mono enorm_ne_top hCz
  rw [toReal_enorm] at hcz
  have hhn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  rw [ENNReal.toReal_ofReal (by dsimp [M]; positivity), toReal_eLpNorm] at hhn
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hcz (by norm_num)) hhn lpNorm_nonneg
    (mul_nonneg (by norm_num) (norm_nonneg _))).trans_eq ?_
  dsimp only [C, M]
  ring

end SpontaneousStochasticity.Compare
