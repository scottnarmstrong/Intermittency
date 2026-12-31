module

public import SpontaneousStochasticity.DisplacementMoments.CanonicalStopped
public import SpontaneousStochasticity.DisplacementMoments.PathMoments
import SpontaneousStochasticity.DisplacementMoments.Confinement
import SpontaneousStochasticity.DisplacementMoments.Reconstruction
import SpontaneousStochasticity.DisplacementMoments.SelectedError
import SpontaneousStochasticity.DisplacementMoments.WeightedMoments

/-! # The two quenched displacement moment estimates of SS §7 -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

private theorem confinement_measurable_selected {Ω : Type*} [MeasurableSpace Ω]
    {E : ℤ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) {m : Ω → ℤ} (hm : Measurable m) :
    Measurable (fun j => E (m j) j) := by
  let s := fun k => {j | m j = k}
  have hs (k : ℤ) : MeasurableSet (s k) := hm (measurableSet_singleton k)
  obtain ⟨f, hf, he⟩ := exists_measurable_piecewise s hs E hE (by
    intro k l hkl j hj
    exact (hkl (hj.1.symm.trans hj.2)).elim)
  convert hf using 1
  funext j
  exact (he (m j) (show j ∈ s (m j) from rfl)).symm

private theorem confinement_rate_le_homogenization_rate {gamma : ℝ} (hg : 0 < gamma)
    (hg1 : gamma < 1) :
    Threshold.exitThresholdRate gamma ≤ gamma⁻¹ * |Real.log gamma|⁻¹ := by
  have hlog : 0 < |Real.log gamma| := abs_pos.mpr (Real.log_neg hg hg1).ne
  let Λ := 1 + |Real.log gamma|
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hpower : |Real.log gamma| ≤ Λ ^ (6 : ℕ) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hΛ (by norm_num))
  unfold Threshold.exitThresholdRate
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog hpower) (inv_nonneg.mpr hg.le)

private theorem confinement_error_directional {p a gamma : ℝ} (ha : 0 ≤ a) :
    let Λ := 1 + |Real.log gamma|
    a * (Real.sqrt (2 * p) + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ) +
      Real.sqrt gamma * |Real.log gamma| ≤
      (4 * a + 1) * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ) := by
  intro Λ
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hs1 : 1 ≤ Real.sqrt Λ := Real.one_le_sqrt.mpr hΛ
  have hs2 : Real.sqrt (2 * p) ≤ 2 * Real.sqrt p := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg p)
  have hs : Real.sqrt (2 * p) + Real.sqrt Λ ≤ 4 * (Real.sqrt p + Real.sqrt Λ) := by
    linarith only [hs2, Real.sqrt_nonneg p, Real.sqrt_nonneg Λ]
  have hlog : |Real.log gamma| ≤ (Real.sqrt p + Real.sqrt Λ) * Λ ^ (3 : ℕ) := by
    have h := (le_add_of_nonneg_left zero_le_one : |Real.log gamma| ≤ Λ).trans
      (le_self_pow₀ hΛ (by norm_num : (3 : ℕ) ≠ 0))
    exact h.trans (le_mul_of_one_le_left (by positivity)
      (hs1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg p))))
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha) (Real.sqrt_nonneg gamma))
    (show 0 ≤ Λ ^ (3 : ℕ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg gamma)
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem confinement_error_mean {p a gamma : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hg : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    let Λ := 1 + |Real.log gamma|
    a * (Real.sqrt (4 * p) + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ) +
      gamma ^ (50 : ℕ) ≤
      (4 * a + 1) * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ) := by
  intro Λ
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpΛ : 1 ≤ p + Λ := hΛ.trans (le_add_of_nonneg_left hp0)
  have hs1 : 1 ≤ Real.sqrt (p + Λ) := Real.one_le_sqrt.mpr hpΛ
  have hs2 : Real.sqrt (4 * p) = 2 * Real.sqrt p := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hs : Real.sqrt (4 * p) + Real.sqrt Λ ≤ 4 * Real.sqrt (p + Λ) := by
    have hsp := Real.sqrt_le_sqrt (le_add_of_nonneg_right (zero_le_one.trans hΛ) : p ≤ p + Λ)
    have hsΛ := Real.sqrt_le_sqrt (le_add_of_nonneg_left hp0 : Λ ≤ p + Λ)
    rw [hs2]
    linarith only [hsp, hsΛ, Real.sqrt_nonneg (p + Λ)]
  have hγ : gamma ≤ Real.sqrt gamma := by
    have hroot := Real.sqrt_le_sqrt hg1
    rw [Real.sqrt_one] at hroot
    have h := mul_le_of_le_one_right (Real.sqrt_nonneg gamma) hroot
    rwa [Real.mul_self_sqrt hg] at h
  have hG : gamma ^ (50 : ℕ) ≤ Real.sqrt gamma :=
    (show gamma ^ (50 : ℕ) ≤ gamma ^ (1 : ℕ) from
      pow_le_pow_of_le_one hg hg1 (by norm_num)).trans (by simpa only [pow_one] using hγ)
  have hpiece := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha) (Real.sqrt_nonneg gamma))
    (by positivity : 0 ≤ Λ ^ (3 : ℕ))
  have htail : gamma ^ (50 : ℕ) ≤ Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ) :=
    hG.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg gamma) hs1).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΛ)))
  exact (add_le_add hpiece htail).trans_eq (by ring)

/-- The first two bounds of the displacement transfer in SS §7.
The estimates apply on any measurable full-probability regular carrier
and to any supplied family with the viscous characterization. -/
theorem viscous_quenched_displacement_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) {A : Set (ShellSequence d)},
        MeasurableSet A → P.toMeasure A = 1 →
        ∀ (hAreg : A ⊆ OmegaReg d gamma)
        (negative : Bool) (F : A → Vec d → PathLaw d),
        (∀ j : A, IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
          (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (F j)) →
        ∀ (t : NNReal), 0 < t → ∀ e : Vec d, vecDot e e = 1 → ∀ p : ℝ, 1 ≤ p →
          p ≤ c * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) →
          let R := intrinsicScale nu.1 cstar gamma (t : ℝ)
          let Λ := 1 + |Real.log gamma|
          let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
          (∀ᵐ j ∂μ, Integrable (fun w => w t) (F j 0).toMeasure ∧
            Integrable (fun w => (vecDot e (w t)) ^ (2 : ℕ)) (F j 0).toMeasure) ∧
          (∫⁻ j : A, ENNReal.ofReal
            |(∫ w, (vecDot e (w t)) ^ (2 : ℕ) ∂(F j 0).toMeasure) - 2 * R ^ (2 : ℕ)| ^ p ∂μ) ^ p⁻¹ ≤
              ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (4 : ℕ) * R ^ (2 : ℕ)) ∧
          (∫⁻ j : A, ENNReal.ofReal (euclideanNorm (∫ w, w t ∂(F j 0).toMeasure)) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤
            ENNReal.ofReal (C * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (7 / 2 : ℝ) * R) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨ct, Ct, Kt, gt, hct, hCt, hKt, hgt, hconf⟩ := viscous_displacement_confinement d hd cstar hcstar
  obtain ⟨gb, CB, hgb, _, hCB, hstop⟩ := viscous_stopped_displacement_inputs d hd cstar hcstar
  obtain ⟨gr, Cr, hgr, _, hCr, hscale⟩ := confinement_diffusivity_time d cstar hcstar
  obtain ⟨Dr, hDr, hrecon⟩ := confinement_reconstruct_quenched d hd0
    (show 0 < 2 * ct by positivity) hCr.le
  let c := min (ct / 4) (CB⁻¹ / 8)
  let g0 := min gt (min gb (min gr cstar))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min hgt.1 (lt_min hgb (lt_min hgr hcstar)), (min_le_left _ _).trans hgt.2⟩
  let Da := 81 * Ct * CB
  let Dm := (2187 / 2 : ℝ) * Ct ^ (2 : ℕ) * Kt
  have hDa : 0 < Da := by dsimp only [Da]; positivity
  have hDm : 0 < Dm := by dsimp only [Dm]; positivity
  let C := Dr * (4 * Da + 1) * max (Dm ^ (2 : ℕ)) Dm
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨c, C, g0, hc, hC, hg0, ?_⟩
  intro gamma hg P hP nu A hA hfull hAreg s F hF t ht e he p hp hpr R Λ μ
  have hgg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans hg0.2⟩
  have hgt' : gamma ≤ gt := hg.2.trans (min_le_left _ _)
  have hgb' : gamma ≤ gb := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgr' : gamma ≤ gr := hg.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hgc : gamma ≤ cstar := hg.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hg1 : gamma < 1 := hgg.2.trans_lt (by norm_num)
  have htR : 0 < (t : ℝ) := ht
  have hR : 0 < R := intrinsicScale_pos nu.2 hcstar hg.1 htR
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hq2 : 1 ≤ 2 * p := by linarith only [hp]
  have hq4 : 1 ≤ 4 * p := by linarith only [hp]
  let rate := Threshold.exitThresholdRate gamma
  have hrate : 0 ≤ rate := by
    dsimp only [rate, Threshold.exitThresholdRate]
    have := hg.1
    positivity
  have hpr' : p ≤ c * rate := by simpa only [rate, Threshold.exitThresholdRate, mul_assoc] using hpr
  have htRange : 4 * p ≤ ct * rate := by
    have h := hpr'.trans (mul_le_mul_of_nonneg_right (min_le_left (ct / 4) (CB⁻¹ / 8)) hrate)
    have h' := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [h']
  have hbRange : 8 * p ≤ CB⁻¹ * gamma⁻¹ * |Real.log gamma|⁻¹ := by
    have h := hpr'.trans (mul_le_mul_of_nonneg_right (min_le_right (ct / 4) (CB⁻¹ / 8)) hrate)
    have h' : 8 * p ≤ CB⁻¹ * rate := by nlinarith only [h]
    exact h'.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (confinement_rate_le_homogenization_rate hg.1 hg1) (inv_nonneg.mpr hCB.le))
  obtain ⟨S, hSm, hS0, hmm, hM, hExit⟩ := hconf gamma ⟨hg.1, hgt'⟩ P hP nu t ht
  let L := Kt * Real.sqrt Λ * R
  let m := confinementScale S L
  let r := fun j : ShellSequence d => (3 : ℝ) ^ m j
  have hL : 0 < L := by
    dsimp only [L]
    exact mul_pos (mul_pos (zero_lt_one.trans_le hKt) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΛ))) hR
  have hr0 (j : ShellSequence d) : 0 ≤ r j := by dsimp only [r]; positivity
  have hrm : Measurable r := (measurable_of_countable (fun k : ℤ => (3 : ℝ) ^ k)).comp hmm
  choose E hE0 hEm hEb hEstop using hstop gamma hgg hgb' P hP nu
  let J := fun j : ShellSequence d => E (m j) s j
  have hJ0 (j : ShellSequence d) : 0 ≤ J j := hE0 _ _ _
  have hJm : Measurable J := confinement_measurable_selected (fun k => hEm k s) hmm
  have hEa := ae_all_iff.2 hEstop
  let U := Dm * Real.sqrt Λ * R
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hrad : (∫⁻ j, ENNReal.ofReal (r j) ^ (4 * p) ∂P.toMeasure) ≤
      ENNReal.ofReal U ^ (4 * p) := by
    have hUL : U = 2187 / 2 * Ct ^ (2 : ℕ) * L := by
      dsimp only [U, Dm, L]
      ring
    rw [hUL]
    exact (hM (4 * p) hq4 htRange).2
  have hselected (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
      (∫⁻ j, ENNReal.ofReal (J j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
        ENNReal.ofReal (Da * (Real.sqrt q + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)) := by
    exact confinement_selected_error_moment P.toMeasure hSm hS0 (fun k => hEm k s) hL
      (hExit.mono (fun _ hj => hj.1)) hCt hCB.le hq
      (hM q hq (hqp.trans htRange)).1 (fun k =>
        hEb k s (2 * q) (by linarith only [hq]) ((by linarith only [hqp] : 2 * q ≤ 8 * p).trans hbRange))
  let val : A → ShellSequence d := Subtype.val
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hA
  have hmap : Measure.map val μ = P.toMeasure := by
    rw [map_comap_subtype_coe hA]
    exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hA).mpr hfull)
  have hpmap : MeasurePreserving val μ P.toMeasure := ⟨hval.measurable, hmap⟩
  have : IsProbabilityMeasure μ := ⟨by
    calc
      μ univ = Measure.map val μ univ := by rw [Measure.map_apply hval.measurable MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hmap, measure_univ]⟩
  have hpath :
      ∀ᵐ j : A ∂μ,
        Integrable (fun w => w t) (F j 0).toMeasure ∧
        euclideanNorm (∫ w, w t ∂(F j 0).toMeasure) ≤ Dr * (J j.1 + gamma ^ (50 : ℕ)) * r j.1 ∧
        Integrable (fun w => quadraticObservable e (w t)) (F j 0).toMeasure ∧
        |(∫ w, quadraticObservable e (w t) ∂(F j 0).toMeasure) - 2 * R ^ (2 : ℕ)| ≤
          Dr * (J j.1 + Real.sqrt gamma * |Real.log gamma|) * (r j.1) ^ (2 : ℕ) := by
    have hExit' := ae_of_ae_map (μ := μ) hval.measurable.aemeasurable (by rw [hmap]; exact hExit)
    have hEa' := ae_of_ae_map (μ := μ) hval.measurable.aemeasurable (by rw [hmap]; exact hEa)
    filter_upwards [hExit', hEa'] with j hj hje
    obtain ⟨hsel, _, hlog, _, _, hupper⟩ := hj
    have hRm : R ≤ r j.1 := by
      have hA1 : 1 ≤ Kt * Real.sqrt Λ :=
        hKt.trans (le_mul_of_one_le_right (zero_le_one.trans hKt) (Real.one_le_sqrt.mpr hΛ))
      exact (le_mul_of_one_le_left hR.le hA1).trans (le_three_zpow_of_isConfinementScale' le_rfl hsel)
    obtain ⟨hsize, herror⟩ := hscale gamma hg.1 hgr' P hP nu t ht (m j.1) hRm
    obtain ⟨K, hMarkov⟩ := (hF j).1
    obtain ⟨_, hst⟩ := hje (m j.1)
    have hpoint := hrecon nu.2 hcstar hgg hgc ht (m j.1) (F j) K hMarkov hRm
      (hupper s (F j) (hF j)) hlog (effectiveDiffusivity P hP (m j.1) nu).2.le
      (hJ0 j.1) hsize herror (fun f hf => hst s (F j) (hF j) f hf t)
    exact ⟨hpoint.1, hpoint.2.1, hpoint.2.2.2 e he⟩
  refine ⟨hpath.mono (fun j hj => ⟨hj.1, ?_⟩), ?_, ?_⟩
  · simpa only [quadraticObservable, pow_two] using hj.2.2.1
  · let Q := fun j : A => |(∫ w, quadraticObservable e (w t) ∂(F j 0).toMeasure) - 2 * R ^ (2 : ℕ)|
    have hJq := hselected (2 * p) hq2 (by linarith only [hp])
    let V := Da * (Real.sqrt (2 * p) + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)
    have hJq' : (∫⁻ j : A, ENNReal.ofReal (J j.1) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤
        ENNReal.ofReal V := by
      rw [hpmap.lintegral_comp (f := fun j => ENNReal.ofReal (J j) ^ (2 * p))
        ((ENNReal.measurable_ofReal.comp hJm).pow_const _)]
      exact hJq
    have hRq := confinement_square_radius_moment P.toMeasure hr0 (zero_lt_one.trans_le hp) hU hrad
    have hRq' : (∫⁻ j : A, ENNReal.ofReal ((r j.1) ^ (2 : ℕ)) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤
        ENNReal.ofReal (U ^ (2 : ℕ)) := by
      rw [hpmap.lintegral_comp (f := fun j => ENNReal.ofReal (r j ^ (2 : ℕ)) ^ (2 * p))
        ((ENNReal.measurable_ofReal.comp (hrm.pow_const _)).pow_const _)]
      exact hRq
    have hB := confinement_weighted_moment μ (hJm.comp hval.measurable)
      ((hrm.pow_const (2 : ℕ)).comp hval.measurable) hp
      (mul_nonneg (Real.sqrt_nonneg gamma) (abs_nonneg _)) hDr.le
      (show 0 ≤ V by dsimp only [V]; positivity) (fun j : A => hJ0 j.1)
      (show ∀ᵐ j ∂μ, Q j ≤ Dr * (J j.1 + _) * (r j.1) ^ (2 : ℕ) from hpath.mono fun _ h => h.2.2.2)
      hJq' hRq'
    simp_rw [Q, quadraticObservable, ← pow_two] at hB
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNum := confinement_error_directional (p := p) (gamma := gamma) hDa.le
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNum hDr.le) (sq_nonneg U)
    calc
      _ ≤ Dr * ((4 * Da + 1) * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)) *
          U ^ (2 : ℕ) := hBound
      _ = (Dr * (4 * Da + 1) * Dm ^ (2 : ℕ)) * (Real.sqrt p + Real.sqrt Λ) *
          Real.sqrt gamma * Λ ^ (4 : ℕ) * R ^ (2 : ℕ) := by
        dsimp only [U]
        rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hΛ)]
        ring
      _ ≤ _ := by
        dsimp only [C]
        gcongr
        exact le_max_left _ _
  · let Y := fun j : A => euclideanNorm (∫ w, w t ∂(F j 0).toMeasure)
    have hJq := hselected (4 * p) hq4 le_rfl
    let V := Da * (Real.sqrt (4 * p) + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)
    have hpEq : 2 * (2 * p) = 4 * p := by ring
    have hJq' : (∫⁻ j : A, ENNReal.ofReal (J j.1) ^ (2 * (2 * p)) ∂μ) ^ (2 * (2 * p))⁻¹ ≤
        ENNReal.ofReal V := by
      rw [hpEq, hpmap.lintegral_comp (f := fun j => ENNReal.ofReal (J j) ^ (4 * p))
        ((ENNReal.measurable_ofReal.comp hJm).pow_const _)]
      exact hJq
    have hRq' : (∫⁻ j : A, ENNReal.ofReal (r j.1) ^ (2 * (2 * p)) ∂μ) ^ (2 * (2 * p))⁻¹ ≤
        ENNReal.ofReal U := by
      rw [hpEq, hpmap.lintegral_comp (f := fun j => ENNReal.ofReal (r j) ^ (4 * p))
        ((ENNReal.measurable_ofReal.comp hrm).pow_const _)]
      exact (ENNReal.rpow_inv_le_iff (by positivity : 0 < 4 * p)).mpr hrad
    have hB := confinement_weighted_moment μ (hJm.comp hval.measurable) (hrm.comp hval.measurable)
      hq2 (pow_nonneg hg.1.le _) hDr.le (show 0 ≤ V by dsimp only [V]; positivity)
      (fun j : A => hJ0 j.1) (show ∀ᵐ j ∂μ, Y j ≤ Dr * (J j.1 + _) * r j.1 from
        hpath.mono fun _ h => h.2.1) hJq' hRq'
    refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNum := confinement_error_mean hp hDa.le hg.1.le hg1.le
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNum hDr.le) hU
    calc
      _ ≤ Dr * ((4 * Da + 1) * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (3 : ℕ)) * U := hBound
      _ = (Dr * (4 * Da + 1) * Dm) * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (7 / 2 : ℝ) * R := by
        dsimp only [U]
        have hpow : Λ ^ (3 : ℕ) * Real.sqrt Λ = Λ ^ (7 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hΛ)]
          norm_num
        rw [← hpow]
        ring
      _ ≤ _ := by
        dsimp only [C]
        gcongr
        exact le_max_right _ _

end SpontaneousStochasticity.DisplacementMoments
