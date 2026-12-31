module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.Upd.Annulus.CellTail
import QuenchedIntermittency.Ext.Upd.Annulus.Cutoff
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import AnomalousScaling.Exports.ABKTheoremBP3
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-! # The uniform annular tail and second moment

Lemma 10.6(ii)–(iii), `sections/10-bounded.tex:82–83,89–91`. Use the square roots of ABK26's annular
layer maxima and its two-term estimate for a weighted sum.
-/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Orlicz Algsuperdiff.Section4.Provider.Proportion
open Algsuperdiff.Section4.Support AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem annulusError_ae_wsumE (M : ABKModel d) (ι : ℤ)
    (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) = 1 / 32) :
    (fun ω : Cutoff.CutoffSample d ↦ annulusError M ι 0 ω.val) =ᵐ[(Cutoff.cutoffSampleLaw M).toMeasure]
      wsumE (fun j ω ↦ Real.sqrt (errorAnnMax M s ι (ι - 1 - j) ω))
        (fun j ↦ weightThird (1 / 64) (j + 1)) := by
  have he (j : ℕ) (y : Fin d → ℤ) := boundedCellError_ae_cutoffObservable M
    (latticePt (ι - 1 - j) y) (ι - 1 - j)
  filter_upwards [ae_all_iff.2 (fun j : ℕ ↦ ae_all_iff.2 (he j))] with ω hω
  simp only [annulusError, zero_add, wsumE]
  refine tsum_congr fun j ↦ ?_
  let n : ℤ := ι - 1 - j
  let root : ℝ≥0∞ ≃o ℝ≥0∞ := ENNReal.orderIsoRpow (1 / 2) (by norm_num)
  have heq : s = ⟨1 / 32, by norm_num⟩ := Subtype.ext hs
  have hsup : (⨆ (y : Fin d → ℤ)
      (_ : latticePt n y ∈ cube 0 ι \ cube 0 (ι - 1)),
      ENNReal.ofReal (boundedCellError M (latticePt n y) n ω.val)) =
      ENNReal.ofReal (Real.sqrt (errorAnnMax M s ι n ω)) := by
    have hroot : root (ENNReal.ofReal (errorAnnMax M s ι n ω)) =
        ENNReal.ofReal (Real.sqrt (errorAnnMax M s ι n ω)) := by
      change ENNReal.ofReal (errorAnnMax M s ι n ω) ^ (1 / 2 : ℝ) = _
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (errorAnnMax_nonneg M s ι n ω)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← hroot, ← errorAnnSup_eq_ofReal_errorAnnMax M s (by dsimp [n]; lia) ω,
      errorAnnSup, map_iSup, iSup_subtype]
    simp only [latticeAnnulusSet, Set.mem_ofPred_eq, ← cube_zero_eq]
    refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
    have hpt : latticePt n y = triadicLatticePoint n y := rfl
    rw [hω j y, ← hpt]
    have hpos := annularErrorObservable_nonneg M n s (Cutoff.translateCutoffSample (latticePt n y) ω)
    change _ = (ENNReal.ofReal (errorAtomSq M n s (latticePt n y) ω)) ^ (1 / 2 : ℝ)
    rw [errorAtomSq, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hpos, heq]
  rw [hsup, ← ENNReal.ofReal_mul (by positivity), weightThird_eq]
  simp only [n, Nat.cast_add, Nat.cast_one, neg_mul]

private theorem annular_sqrt_max_twoTerm {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (M : ABKModel d) (s : {s : ℝ // 0 < s}) (ι : ℤ) (j : ℕ)
    (hcube : ∀ n : ℤ, Probability.IsTwoTermBigOWith (Cutoff.cutoffSampleLaw M).toMeasure
      (gammaSigma 2) (gammaSigma (1 / 2)) (annularErrorObservable M n s) A B) :
    Probability.IsTwoTermBigOWith (Cutoff.cutoffSampleLaw M).toMeasure
      (gammaSigma 2) (gammaSigma (1 / 2))
      (fun ω ↦ Real.sqrt (errorAnnMax M s ι (ι - 1 - j) ω))
      (Real.sqrt 2 * annulusPenalty d 1 (j + 1) * A)
      (Real.sqrt 2 * annulusPenalty d (1 / 2) (j + 1) * B) := by
  let n : ℤ := ι - 1 - j
  let F (ω : Cutoff.CutoffSample d) : ℝ := Real.sqrt (errorAnnMax M s ι n ω)
  have h := isTwoTermBigOWith_errorAnnMax M s ι n (hcube n)
  have hj : (ι - n).toNat = j + 1 := by dsimp [n]; omega
  rw [hj] at h
  obtain ⟨Y, Z, hYZ⟩ := h
  have hsq : (fun ω ↦ F ω ^ 2) = errorAnnMax M s ι n :=
    funext fun ω ↦ Real.sq_sqrt (errorAnnMax_nonneg M s ι n ω)
  rw [← hsq] at hYZ
  have hF := isTwoTermBigOWithWitnesses_sqrt_of_sq_one_quarter
    (fun ω ↦ Real.sqrt_nonneg (errorAnnMax M s ι n ω)) hYZ
  have hpen (q : ℝ) (hq : 0 < q) : 1 ≤ annulusPenalty d q (j + 1) :=
    one_le_annulusPenalty d hq _
  have h₁ : Real.sqrt (annulusPenalty d 1 (j + 1) * (2 * A ^ 2)) ≤
      Real.sqrt 2 * annulusPenalty d 1 (j + 1) * A := by
    rw [Real.sqrt_mul (zero_le_one.trans (hpen 1 one_pos)), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hA.le]
    have hx := hpen 1 one_pos
    have hs : Real.sqrt (annulusPenalty d 1 (j + 1)) ≤ annulusPenalty d 1 (j + 1) :=
      (Real.sqrt_le_iff.2 ⟨by linarith only [hx], by nlinarith only [hx]⟩)
    calc
      _ = Real.sqrt 2 * Real.sqrt (annulusPenalty d 1 (j + 1)) * A := by ring
      _ ≤ _ := by gcongr
  have h₂ : Real.sqrt (annulusPenalty d (1 / 4) (j + 1) * (2 * B ^ 2)) ≤
      Real.sqrt 2 * annulusPenalty d (1 / 2) (j + 1) * B := by
    rw [Real.sqrt_mul (zero_le_one.trans (hpen _ (by norm_num))), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hB.le]
    have hs : Real.sqrt (annulusPenalty d (1 / 4) (j + 1)) = annulusPenalty d (1 / 2) (j + 1) := by
      rw [Real.sqrt_eq_rpow, annulusPenalty, annulusPenalty, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hs]
    exact le_of_eq (by ring)
  exact isTwoTermBigOWith_mono_scales ⟨_, _, hF⟩ h₁ h₂

/-- Lemma 10.6(ii)–(iii). The tail also holds for every positive threshold. -/
theorem annulusError_tail_and_second_moment (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₁₀ c₇ C : ℝ, 1 ≤ C₁₀ ∧ 0 < c₇ ∧ c₇ ≤ 1 ∧ 0 < C ∧
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar →
        ∀ ι : ℤ,
          (∀ u : ℝ, 0 < u →
            M.P.toMeasure {ω | ENNReal.ofReal u < annulusError M ι 0 ω} ≤
              ENNReal.ofReal (C₁₀ * Real.exp (-(c₇ * u ^ 2 / γ)) +
                C₁₀ * Real.exp (-(c₇ * u ^ (1 / 2 : ℝ) * Real.exp (c₇ / γ))))) ∧
          ∫⁻ ω, annulusError M ι 0 ω ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (C ^ 2 * γ) := by
  obtain ⟨D, hD, hcell⟩ := exists_isTwoTermBigOWith_annularErrorObservable d
  let s : {s : ℝ // 0 < s} := ⟨1 / 32, by norm_num⟩
  let A := Real.sqrt 3 * (annulusPenalty d 2 1 * (D * cstar⁻¹ * (1 / 32 : ℝ)⁻¹))
  let B := Real.sqrt 3 * annulusPenalty d (1 / 2) 1
  let a := D⁻¹ * cstar ^ 3
  have hp₁ := zero_lt_one.trans_le (one_le_annulusPenalty d (by norm_num : (0 : ℝ) < 2) 1)
  have hp₂ := zero_lt_one.trans_le (one_le_annulusPenalty d (by norm_num : (0 : ℝ) < 1 / 2) 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  let w (j : ℕ) := weightThird (1 / 64) (j + 1)
  let p₁ (j : ℕ) := annulusPenalty d 1 (j + 1)
  let p₂ (j : ℕ) := annulusPenalty d (1 / 2) (j + 1)
  have hw (j : ℕ) : 0 < w j := weightThird_pos _
  have hp₁j (j : ℕ) : 0 < p₁ j := zero_lt_one.trans_le (one_le_annulusPenalty d one_pos _)
  have hp₂j (j : ℕ) : 0 < p₂ j := zero_lt_one.trans_le (one_le_annulusPenalty d (by norm_num) _)
  have hs₁ : Summable fun j ↦ w j * p₁ j := by
    simpa only [w, p₁, Nat.cast_one, inv_one, mul_one] using
      (summable_weightThird_mul_annulusPenalty d (N := 1) (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
        (A := 1) zero_le_one)
  have hs₂ : Summable fun j ↦ w j * p₂ j := by
    simpa only [w, p₂, Nat.cast_ofNat, one_div, mul_one] using
      (summable_weightThird_mul_annulusPenalty d (N := 2) (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
        (A := 1) zero_le_one)
  let A' := gammaTriangleConst 2 * (∑' j, w j * p₁ j) * (Real.sqrt 2 * A)
  let B' := gammaTriangleConst (1 / 2) * (∑' j, w j * p₂ j) * (Real.sqrt 2 * B)
  have hA' : 0 < A' := by
    have := hs₁.tsum_pos (fun j ↦ (mul_pos (hw j) (hp₁j j)).le) 0 (mul_pos (hw 0) (hp₁j 0))
    have := gammaTriangleConst_pos (σ := 2)
    dsimp only [A']
    positivity
  have hB' : 0 < B' := by
    have := hs₂.tsum_pos (fun j ↦ (mul_pos (hw j) (hp₂j j)).le) 0 (mul_pos (hw 0) (hp₂j 0))
    have := gammaTriangleConst_pos (σ := 1 / 2)
    dsimp only [B']
    positivity
  obtain ⟨C₁₀, c₇, G, hC₁₀, hc₇, hc₇₁, hG, htail⟩ := twoTerm_tail hA' hB' ha
  let C := gammaMomentConst 2 * (2 : ℝ) ^ (2 : ℝ)⁻¹ * A' +
    gammaMomentConst (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)⁻¹ * (B' * a⁻¹)
  have hC : 0 < C := by
    have := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
    have := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)
    dsimp only [C]
    positivity
  let g := min ((D⁻¹) ^ 10 * cstar ^ 10) (min (1 / 256) G)
  refine ⟨C₁₀, c₇, C, hC₁₀, hc₇, hc₇₁, hC, g, lt_min (by positivity) (lt_min (by norm_num) hG), ?_⟩
  intro γ hγ hγg M hM ι
  have hgap : M.gamma ≤ (D⁻¹) ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hM.1, hM.2.1]
    exact hγg.trans (min_le_left _ _)
  have hwin : (1 / 32 : ℝ) ∈ Set.Icc (8 * M.gamma) 1 := by
    have := hγg.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hM.1]
    exact ⟨by linarith, by norm_num⟩
  let P := (Cutoff.cutoffSampleLaw M).toMeasure
  let T (j : ℕ) (ω : Cutoff.CutoffSample d) := Real.sqrt (errorAnnMax M s ι (ι - 1 - j) ω)
  let U := A * Real.sqrt γ
  let V := B * Real.exp (-(a / γ))
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hcub (n : ℤ) : Probability.IsTwoTermBigOWith P
      (gammaSigma 2) (gammaSigma (1 / 2)) (annularErrorObservable M n s) U V := by
    convert hcell M hgap _ hwin n using 1 <;> simp only [U, V, A, B, a, hM.1, hM.2.1, div_eq_mul_inv] <;> ring
  let b₁ j := Real.sqrt 2 * p₁ j * U
  let b₂ j := Real.sqrt 2 * p₂ j * V
  have hb₁ (j : ℕ) : 0 < b₁ j := mul_pos (mul_pos (by positivity) (hp₁j j)) hU
  have hb₂ (j : ℕ) : 0 < b₂ j := mul_pos (mul_pos (by positivity) (hp₂j j)) hV
  have hsum₁ : Summable fun j ↦ w j * b₁ j :=
    (hs₁.mul_right (Real.sqrt 2 * U)).congr (by intro j; dsimp only [b₁]; ring)
  have hsum₂ : Summable fun j ↦ w j * b₂ j :=
    (hs₂.mul_right (Real.sqrt 2 * V)).congr (by intro j; dsimp only [b₂]; ring)
  have ht (j : ℕ) := annular_sqrt_max_twoTerm hU hV M s ι j hcub
  have ht0 (j : ℕ) (ω : Cutoff.CutoffSample d) : 0 ≤ T j ω := Real.sqrt_nonneg _
  have htm (j : ℕ) : Measurable (T j) := (measurable_errorAnnMax M s ι _).sqrt
  have hS : Probability.IsTwoTermBigOWith P (gammaSigma 2) (gammaSigma (1 / 2))
      (wsum T w) (A' * Real.sqrt γ) (B' * Real.exp (-(a / γ))) := by
    have hu : (∑' j, w j * b₁ j) = (∑' j, w j * p₁ j) * (Real.sqrt 2 * U) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun j ↦ by dsimp only [b₁]; ring
    have hv : (∑' j, w j * b₂ j) = (∑' j, w j * p₂ j) * (Real.sqrt 2 * V) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun j ↦ by dsimp only [b₂]; ring
    convert isTwoTermBigOWith_wsum (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
      ht0 htm hw hb₁ hb₂ hsum₁ hsum₂ ht using 1
    · rw [hu]
      dsimp only [A', U]
      ring
    · rw [hv]
      dsimp only [B', V]
      ring
  have hfinite : ∀ᵐ ω ∂P, wsumE T w ω ≠ ⊤ := by
    let b j := gammaMomentConst 2 * b₁ j + gammaMomentConst (1 / 2) * b₂ j
    have hbs : Summable fun j ↦ w j * b j :=
      ((hsum₁.mul_left (gammaMomentConst 2)).add (hsum₂.mul_left (gammaMomentConst (1 / 2)))).congr
        (by intro j; dsimp only [b]; ring)
    have hb (j : ℕ) : 0 ≤ b j := by
      exact add_nonneg (mul_nonneg (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)).le (hb₁ j).le)
        (mul_nonneg (gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)).le (hb₂ j).le)
    have hi (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (T j ω) ∂P ≤ ENNReal.ofReal (b j) := by
      simpa only [Real.rpow_one, Real.one_rpow, mul_one, b] using
        (lintegral_rpow_le_of_twoTerm (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
          (le_refl (1 : ℝ)) (ht0 j) (ht j))
    have hInt : ∫⁻ ω, wsumE T w ω ∂P ≤ ENNReal.ofReal (∑' j, w j * b j) := by
      unfold wsumE
      rw [lintegral_tsum (fun j ↦ ((htm j).const_mul (w j)).ennreal_ofReal.aemeasurable),
        ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw j).le (hb j)) hbs]
      refine ENNReal.tsum_le_tsum fun j ↦ ?_
      simp_rw [ENNReal.ofReal_mul (hw j).le, lintegral_const_mul _ (htm j).ennreal_ofReal]
      gcongr
      exact hi j
    have hm : Measurable (wsumE T w) :=
      Measurable.tsum (L := SummationFilter.unconditional ℕ) fun j ↦ ((htm j).const_mul (w j)).ennreal_ofReal
    exact (ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt)).mono fun _ h ↦ h.ne
  have hrepr : (fun ω : Cutoff.CutoffSample d ↦ annulusError M ι 0 ω.val) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (wsum T w ω) := by
    filter_upwards [annulusError_ae_wsumE M ι s rfl, hfinite] with ω he hn
    exact he.trans (ENNReal.ofReal_toReal hn).symm
  constructor
  · intro u hu
    rw [← Cutoff.map_cutoffSampleLaw_val M, Measure.map_apply measurable_subtype_coe
      (measurableSet_lt measurable_const (measurable_annulusError M ι 0))]
    have he : P (Subtype.val ⁻¹' {ω | ENNReal.ofReal u < annulusError M ι 0 ω}) =
        P {ω | u < wsum T w ω} := by
      apply measure_congr
      filter_upwards [hrepr] with ω hω
      change (ENNReal.ofReal u < annulusError M ι 0 ω.val) = (u < wsum T w ω)
      rw [hω, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le]
    rw [he]
    exact htail γ hγ (hγg.trans ((min_le_right _ _).trans (min_le_right _ _))) P _ hS u hu
  · rw [← Cutoff.map_cutoffSampleLaw_val M, lintegral_map ((measurable_annulusError M ι 0).pow_const
        (2 : ℕ)) measurable_subtype_coe]
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (wsum T w ω ^ (2 : ℝ)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hrepr] with ω hω
        rw [Real.rpow_two, hω, ENNReal.ofReal_pow (wsum_nonneg _ _ _)]
      _ ≤ _ := by
        refine (lintegral_rpow_le_of_twoTerm (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2) (wsum_nonneg _ _) hS).trans ?_
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_two, show C ^ 2 * γ = (C * Real.sqrt γ) ^ 2 by rw [mul_pow, Real.sq_sqrt hγ.le]]
        have hγ₁ : γ ≤ 1 := (hγg.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (by norm_num)
        have hγsqrt : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith only [hγ.le, hγ₁])
        have he : Real.exp (-(a / γ)) ≤ a⁻¹ * Real.sqrt γ := by
          have hb := Prelim.homog_exp_neg_inv_le ha hγ 1
          simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, ← div_eq_mul_inv] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hγsqrt (inv_nonneg.2 ha.le))
        have hm₁ := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
        have hm₂ := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 1 / 2)
        apply pow_le_pow_left₀ (by positivity) _ 2
        calc
          _ ≤ gammaMomentConst 2 * (2 : ℝ) ^ (2 : ℝ)⁻¹ * (A' * Real.sqrt γ) +
              gammaMomentConst (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)⁻¹ * (B' * (a⁻¹ * Real.sqrt γ)) := by gcongr
          _ = C * Real.sqrt γ := by dsimp only [C]; ring


end QuenchedIntermittency
