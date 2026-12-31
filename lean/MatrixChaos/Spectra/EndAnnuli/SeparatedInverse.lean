module

public import MatrixChaos.Spectra.EndAnnuli.Fresh
public import Mathlib.MeasureTheory.Measure.GiryMonad
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.EndAnnuli.CondJensen
import MatrixChaos.Spectra.EndAnnuli.Separated
import MatrixChaos.Spectra.Moments.InverseJensen
import Mathlib.MeasureTheory.Integral.Prod

/-! # The inverse mass of a set away from the root, under the bias at the root (`12-spectra.tex:179`)

The inverse of the normalized fresh mass of a set `Q` at distance at least `e^{-l}` from the root
has mean at most `C^{l-j}`: the bands between `j` and `l` cost their inverse moments, and the bands
from `l` on cost an inverse moment of the restarted measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}

/-- A bound on the events of `m` passes to nonnegative `m`-measurable weights. -/
private theorem lintegral_mul_le_of_forall_setLIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P)
    (hg : Measurable[m] g) {C : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, f ω ∂P ≤ C * P A) :
    ∫⁻ ω, g ω * f ω ∂P ≤ C * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity f).trim hm ≤ (C • P).trim hm := by
    refine @Measure.le_intro _ m _ _ fun A hA _ => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc
    _ = ∫⁻ ω, g ω ∂P.withDensity f :=
      (lintegral_congr fun ω => mul_comm _ _).trans
        (lintegral_withDensity_eq_lintegral_mul₀ hf (hg.mono hm le_rfl).aemeasurable).symm
    _ ≤ ∫⁻ ω, g ω ∂(C • P) := by
      rw [← lintegral_trim hm hg, ← lintegral_trim hm hg]
      exact lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- The mean of the inverse normalized fresh mass away from the root. -/
theorem lintegral_rootWeight_mul_inv_freshMass_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) {e : Fin d → ℝ} (he : e ∈ sumZero d)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0)
    (hQt : volume Q ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} {j l T : ℕ} (hjl : j ≤ l) (hlT : l ≤ T)
    (hsep : ∀ y ∈ Q, Real.exp (-(l : ℝ)) ≤ ‖x - y‖) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P)
    (hmean : ∀ A, MeasurableSet[bandPast hX T] A → ∫⁻ ω in A, Z ω ∂P =
      ∫⁻ ω in A, ∫⁻ y in Q, ENNReal.ofReal
        (freshRatio hd hE' (fun _ => hR) (fun _ => e) l T ω y) ∂volume ∂P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hinv : ∀ A, MeasurableSet[bandPast hX l] A →
      ∫⁻ ω in A, (Z ω / volume Q) ^ (-(3 : ℝ)) ∂P ≤ C * P A) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) * ((∫⁻ y in Q,
        ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y)) / volume Q) ^
          (-(1 : ℝ)) ∂P ≤
      (C * ENNReal.ofReal (Real.exp (
        (tiltCost d hd (energyExponent d σS2 β) θ l - tiltCost d hd (energyExponent d σS2 β) θ j) +
        10 * (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) l -
          tiltCost d hd (energyExponent d σS2 β) (fun _ => e) j)))) ^ (1 / 2 : ℝ) := by
  have hk0 := hk₀.apply_zero hd
  rw [lintegral_rootWeight_mul_away hd hS hΩ hk₀ hβ hv hE' hΞ hθ hlT hsep
    (((measurable_lintegral_freshRatio_away hk0 hd hE' hR e hjl T hQ).div_const _).pow_const _)]
  let r (a b : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) a b ω y)
  have hrpos (a b : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
      0 < freshRatio hd hE' (fun _ => hR) (fun _ => e) a b ω y := freshRatio_pos hd hE' _ _ a b ω y
  have hrpast {a b : ℕ} (h : a ≤ b) :
      Measurable[(bandPast hX b).prod inferInstance] (Function.uncurry (r a b)) :=
    (measurable_freshRatio_past hk0 hd hE' measurable_const (fun _ => hR) _ h).ennreal_ofReal
  have hle (b : ℕ) : (bandPast hX b).prod
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤ mΩ.prod inferInstance :=
    sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).le b)) le_rfl
  have hrm {a b : ℕ} (h : a ≤ b) : Measurable (Function.uncurry (r a b)) :=
    (hrpast h).mono (hle b) le_rfl
  let w (ω : Ω) := ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x)
  have hw : Measurable[bandPast hX l] w :=
    (measurable_variableTilt (measurable_bandLengths hk0 hE' hΞ x) l).ennreal_ofReal
  have hw' : Measurable w := hw.mono ((bandPast hX).le l) le_rfl
  have hw1 : ∫⁻ ω, w ω ∂P = 1 := lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' hΞ hθ x l
  let P' := P.withDensity w
  have hP' : IsProbabilityMeasure P' :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, hw1]⟩
  have hden {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) : ∫⁻ ω, F ω ∂P' = ∫⁻ ω, w ω * F ω ∂P :=
    lintegral_withDensity_eq_lintegral_mul₀ hw'.aemeasurable hF
  let κ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Q)⁻¹ • volume.restrict Q
  have hκ : IsProbabilityMeasure κ :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hQ0 hQt]⟩
  have hκint (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
      ∫⁻ y, f y ∂κ = (∫⁻ y in Q, f y) / volume Q := by
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm, div_eq_mul_inv]
  let ρ (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) := κ.withDensity (r l T ω)
  have hρ : Measurable ρ := by
    refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
    simp only [ρ, withDensity_apply _ hD]
    exact Measurable.lintegral_prod_right' (hrm hlT)
  have hcond (S : Set Ω) (D : Set (EuclideanSpace ℝ (Fin d))) (hS' : MeasurableSet[bandPast hX l] S)
      (hD : MeasurableSet D) : ∫⁻ ω in id ⁻¹' S, ρ ω D ∂P' = P' (id ⁻¹' S) * κ D := by
    have hS'' := (bandPast hX).le l _ hS'
    simp only [preimage_id, ρ, withDensity_apply _ hD]
    rw [show P'.restrict S = (P.restrict S).withDensity w from restrict_withDensity hS'' _]
    refine (lintegral_withDensity_eq_lintegral_mul _ hw'
      (Measurable.lintegral_prod_right' (hrm hlT))).trans ?_
    have h1 (y : EuclideanSpace ℝ (Fin d)) : ∫⁻ ω in S, w ω * r l T ω y ∂P = P' S := by
      have h := lintegral_past_mul_freshRatio_rpow hd hS hΩ hk₀ hβ hv hE' (fun _ => hR)
        (fun _ => he) y hlT (hw.indicator hS') 1
      simp only [Real.rpow_one, one_pow, sub_self, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
        one_mul, lintegral_indicator hS''] at h
      rw [withDensity_apply _ hS'', ← h, ← lintegral_indicator hS'']
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ S <;> simp [hω, r, w]
    calc
      _ = ∫⁻ ω in S, ∫⁻ y in D, w ω * r l T ω y ∂κ ∂P :=
        lintegral_congr fun ω => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ y in D, ∫⁻ ω in S, w ω * r l T ω y ∂P ∂κ :=
        lintegral_lintegral_swap ((hw'.comp measurable_fst).mul (hrm hlT)).aemeasurable
      _ = _ := by simp only [h1, lintegral_const, Measure.restrict_apply_univ]
  have hmul (ω : Ω) : ∫⁻ y, r j l ω y ∂ρ ω = (∫⁻ y in Q, r j T ω y) / volume Q := by
    refine (lintegral_withDensity_eq_lintegral_mul κ ((hrm hlT).comp measurable_prodMk_left)
      ((hrm hjl).comp measurable_prodMk_left)).trans ?_
    rw [← hκint]
    refine lintegral_congr fun y => ?_
    refine (ENNReal.ofReal_mul (hrpos l T ω y).le).symm.trans (congrArg ENNReal.ofReal ?_)
    have hW (n : ℕ) := (variableTilt_pos hd (energyExponent d σS2 β) (fun _ => e)
      (fun i => bandLengths hE' (fun _ => hR) i ω y) n).ne'
    exact div_mul_div_cancel₀ (hW l)
  have hZT : Measurable[bandPast hX T] fun ω => ∫⁻ y in Q, r l T ω y := by
    let _ : MeasurableSpace Ω := bandPast hX T
    exact Measurable.lintegral_prod_right' (hrpast hlT)
  have hfresh (A : Set Ω) (hA : MeasurableSet[bandPast hX l] A) :
      ∫⁻ ω in A, ((∫⁻ y in Q, r l T ω y) / volume Q) ^ (-(3 : ℝ)) ∂P ≤ C * P A := by
    refine le_trans ?_ (hinv A hA)
    have hZu : ∫⁻ ω, Z ω / volume Q ∂P ≠ ∞ := by
      have h := hmean univ .univ
      have hb : ∫⁻ ω, ∫⁻ y in Q, r l T ω y ∂volume ∂P = volume Q := by
        rw [lintegral_lintegral_swap (hrm hlT).aemeasurable]
        have h1 (y : EuclideanSpace ℝ (Fin d)) : ∫⁻ ω, r l T ω y ∂P = 1 := by
          have h := lintegral_past_mul_freshRatio_rpow hd hS hΩ hk₀ hβ hv hE' (fun _ => hR)
            (fun _ => he) y hlT (g := fun _ => 1) measurable_const 1
          simpa only [Real.rpow_one, one_pow, sub_self, zero_mul, Real.exp_zero,
            ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ] using h
        simp only [h1, setLIntegral_one]
      simp only [Measure.restrict_univ] at h
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hQ0), h, hb]
      finiteness
    refine setLIntegral_rpow_neg_le_of_conditional_mean ((bandPast hX).le T) (hZ.div_const _)
      (hZT.div_const _) hZu (fun D hD => ?_) (by norm_num) ((bandPast hX).mono hlT _ hA)
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hQ0),
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hQ0), hmean D hD]
  have hρu (ω : Ω) : ρ ω univ = (∫⁻ y in Q, r l T ω y) / volume Q := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, hκint]
  have hZTm := (hZT.mono ((bandPast hX).le T) le_rfl).div_const (volume Q)
  have main := @lintegral_rpow_neg_le_of_conditional_mean Ω Ω (EuclideanSpace ℝ (Fin d)) mΩ
    (bandPast hX l) _ P' hP' id (measurable_id'' ((bandPast hX).le l)) κ hκ ρ hρ.aemeasurable
    hcond (Function.uncurry (r j l)) (hrpast hjl)
    (fun z => (ENNReal.ofReal_pos.2 (hrpos j l z.1 z.2)).ne') (fun z => ENNReal.ofReal_ne_top)
    1 2 one_pos (by norm_num) C hC (by
      simp only [hρu]
      rw [show -((1 : ℝ) * (1 + 2) / (2 - 1)) = -3 by norm_num,
        hden (hZTm.pow_const _).aemeasurable]
      refine (lintegral_mul_le_of_forall_setLIntegral_le ((bandPast hX).le l)
        (hZTm.pow_const _).aemeasurable hw hfresh).trans_eq ?_
      rw [hw1, mul_one])
  simp only [Function.uncurry_apply_pair, id_eq, hmul] at main
  have hjTm : Measurable fun ω => ((∫⁻ y in Q, r j T ω y) / volume Q) ^ (-(1 : ℝ)) :=
    ((Measurable.lintegral_prod_right' (hrm (hjl.trans hlT))).div_const _).pow_const _
  rw [hden hjTm.aemeasurable] at main
  refine main.trans ?_
  rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  gcongr
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (
        (tiltCost d hd (energyExponent d σS2 β) θ l - tiltCost d hd (energyExponent d σS2 β) θ j) +
        10 * (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) l -
          tiltCost d hd (energyExponent d σS2 β) (fun _ => e) j))) ∂κ := by
      refine lintegral_mono fun y => ?_
      have hm : Measurable fun ω => r j l ω y ^ (-(2 : ℝ)) :=
        ((hrm hjl).comp measurable_prodMk_right).pow_const _
      rw [hden hm.aemeasurable]
      have h := lintegral_rootWeight_mul_freshRatio_rpow_le hd hS hΩ hk₀ hβ hv hE' hΞ
        (fun _ => hR) hθ (fun _ => he) x y hjl (-2)
      refine (lintegral_congr fun ω => ?_).trans_le (h.trans_eq ?_)
      · simp only [r, w]
        rw [ENNReal.ofReal_rpow_of_pos (hrpos j l ω y)]
      · norm_num
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end MatrixChaos.Spectra
