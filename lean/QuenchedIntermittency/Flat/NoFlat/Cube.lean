module

public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Flat.NoFlat.Test
import QuenchedIntermittency.Ext.Flat.GramFibre
import QuenchedIntermittency.Flat.NoFlat.Fibre
import QuenchedIntermittency.Flat.NoFlat.Resample
import QuenchedIntermittency.Flat.Analytic.Main.Proposition
import QuenchedIntermittency.Flat.Analytic.Main.Measurable
import AnomalousScaling.Exports.CutoffP3
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Inviscid.Balance.Flux.Admiss
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The Gram determinant is nonzero almost surely on a fixed interior cube -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric Homogenization
open AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private theorem qinoflat_choose_depth {s lam K : ℝ} (hs : 0 < s) (hK : 0 < K) :
    ∃ L : ℕ, 1 ≤ L ∧ lam * (3 : ℝ) ^ (-s * (L : ℝ)) ≤ K := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-s))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (neg_neg_of_pos hs))).const_mul lam
  have ht' : ∀ᶠ n : ℕ in atTop, lam * ((3 : ℝ) ^ (-s)) ^ n < K :=
    ht.eventually_lt_const (by simpa using hK)
  obtain ⟨L, hL⟩ := eventually_atTop.1 ht'
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  exact (hL _ (le_max_right _ _)).le

private theorem qinoflat_fibre_seed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A)
    {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) (hZ : (∫⁻ ω, Z ω ∂P) ≤ ENNReal.ofReal A) :
    ∃ ω ∈ G, Z ω < ENNReal.ofReal (A + 1) := by
  by_contra! h
  have hle : (∫⁻ _ : Ω, ENNReal.ofReal (A + 1) ∂P) ≤ ∫⁻ ω, Z ω ∂P :=
    lintegral_mono_ae (hG.mono h)
  rw [lintegral_const, measure_univ, mul_one] at hle
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one A)))
    (hle.trans hZ)

/-- On every fixed cube contained in the unit cube, the inviscid basis profiles
have nonsingular centred Gram matrix almost surely under (AN) or a
positive Gaussian component. -/
theorem qinoflat_ae_det_ne_zero_of_an_or_gaussian (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ → Metric.ball c (ℓ / 2) ⊆ cube (0 : Vec d) 0 →
      ∀ᵐ ω ∂M.P.toMeasure,
        (qigramMatrix (Metric.ball c (ℓ / 2))
          (fun i ↦ inviscidSolution 0 (basisVec i) ω)).det ≠ 0 := by
  obtain ⟨C1, Creg, s, γP, kC, _, _, _, hs, hγP, HP⟩ := qiflatE_proposition_quotient d hd cstar hc
  obtain ⟨γm, hγm, Hm⟩ := qiflatC_exists_measurable_inviscid_profile d hd cstar hc
  obtain ⟨γI, hγI, HI⟩ := existsUnique_isInviscidLimit d hd cstar hc
  refine ⟨min γP (min γm γI), lt_min hγP (lt_min hγm hγI), ?_⟩
  intro γ hγ hsmall M hM hrot hlaw c ℓ hℓ hQD
  have hPγ : γ ≤ γP := hsmall.trans (min_le_left _ _)
  have hmγ : γ ≤ γm := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hIγ : γ ≤ γI := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B, hB, HP⟩ := HP γ hγ hPγ
  obtain ⟨S, hS, hSc, hSd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (qiflatS1_ball d)).exists_countable_dense_subset
  obtain ⟨_, _, hMom, hResp⟩ := HP M hM hrot S hSc hS hSd
  choose v hvm hv using fun i : Fin d ↦ Hm γ hγ hmγ M hM hrot (basisVec i)
  let D := cube (0 : Vec d) 0
  let Q := Metric.ball c (ℓ / 2)
  let : IsFiniteMeasure (volume.restrict Q) := ⟨(Measure.restrict_apply_univ _).trans_lt measure_ball_lt_top⟩
  have hle : volume.restrict Q ≤ volume.restrict D := Measure.restrict_mono_set volume hQD
  have hle' : volume.restrict Q ≤ (1 : ℝ≥0∞) • volume.restrict D := by simpa only [one_smul] using hle
  let R : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict Q) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle'
  let V := fun ω (i : Fin d) ↦ R (v i ω)
  let F := {ω | qinoflat_det Q (V ω) = 0}
  let : MeasurableSpace (Lp ℝ 2 (volume.restrict D)) := borel _
  let : BorelSpace (Lp ℝ 2 (volume.restrict D)) := ⟨rfl⟩
  let : MeasurableSpace (Lp ℝ 2 (volume.restrict Q)) := borel _
  let : BorelSpace (Lp ℝ 2 (volume.restrict Q)) := ⟨rfl⟩
  have hFm : MeasurableSet F :=
    measurableSet_eq_fun ((qinoflat_det_analytic Q).continuous.measurable.comp
      (Measurable.of_eval fun i ↦ R.continuous.measurable.comp (hvm i).measurable)) measurable_const
  have hvQ : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, (V ω i : Vec d → ℝ) =ᵐ[volume.restrict Q]
      inviscidSolution 0 (basisVec i) ω := by
    filter_upwards [ae_all_iff.2 hv] with ω hω i
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle' (v i ω)).trans (ae_mono hle (hω i))
  have hInv : ∀ᵐ ω ∂M.P.toMeasure, ∀ i : Fin d,
      IsInviscidLimit 0 (basisVec i) ω (inviscidSolution 0 (basisVec i) ω) := by
    filter_upwards [HI γ hγ hIγ M hM hrot] with ω hω i
    exact ivbal_inviscidSolution_spec (hω 0 (basisVec i))
  suffices h0 : M.P.toMeasure F = 0 by
    have hFae : ∀ᵐ ω ∂M.P.toMeasure, ω ∉ F := ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using h0)
    filter_upwards [hvQ, hFae] with ω hω hne
    rw [← qinoflat_det_eq Q (V ω) _ hω]
    exact hne
  by_contra h0
  have hFtop : M.P.toMeasure F ≠ ⊤ := measure_ne_top _ _
  let η := (M.P.toMeasure F).toReal / 2
  have hη : 0 < η := half_pos (ENNReal.toReal_pos h0 hFtop)
  have hηF : ENNReal.ofReal η < M.P.toMeasure F := by
    rw [← ENNReal.ofReal_toReal hFtop, ENNReal.ofReal_lt_ofReal_iff]
    · exact half_lt_self (ENNReal.toReal_pos h0 hFtop)
    · exact ENNReal.toReal_pos h0 hFtop
  let A := B.toReal / η + 1
  let lam := A + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hBA : B / ENNReal.ofReal A ≤ ENNReal.ofReal η := by
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_toReal hB.ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [A]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hη.ne']
    exact le_add_of_nonneg_right hη.le
  let K := (4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)
  obtain ⟨L, hL, hlam⟩ := qinoflat_choose_depth (lam := lam) hs.1
    (show 0 < K by dsimp [K]; positivity)
  have hGood := (Cutoff.ae_lowerTailGood M).and (hvQ.and (hInv.and hResp))
  refine hηF.not_ge ((qinoflat_measure_le_of_fibre M L hFm (hMom L).1
    hGood (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top ?_).trans
      ((ENNReal.div_le_div_right (hMom L).2.2.2 _).trans hBA))
  intro x hx hcost
  obtain ⟨y₀, hy₀, hycost⟩ := qinoflat_fibre_seed hA.le hx hcost
  let ω₀ := qinoflat_replace L x y₀
  obtain ⟨j, hj, hjZ⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hycost))
  obtain ⟨_, _, R₀, u₀, _, -, hΦ, _, _, hidentify, hrem⟩ :=
    hy₀.2.2.2.2 L lam j hycost hj (fun k ↦ (hjZ k).le)
  let Φ (b : SkewC2 d) (i : Fin d) :=
    Ring.inverse (1 - qiflatQuotientT R₀ ((divergenceKernel d).mkQL b)) (u₀ i)
  let f := fun b ↦ qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (b - topShellSum L ω₀) i))
  have hremQ : ∑ i, eLpNorm (fun z ↦ Φ (-topShellSum L ω₀) i (qiflatS1_clamp z) - z i) 2
      (volume.restrict Q) ≤ ENNReal.ofReal K :=
    ((Finset.sum_le_sum fun i _ ↦ eLpNorm_mono_measure _ hle).trans hrem).trans
      (ENNReal.ofReal_le_ofReal hlam)
  have hnull : ∀ᵐ y ∂M.P.toMeasure, f (topShellSum L y) ≠ 0 := by
    rcases hlaw with hAN | ⟨cG, hcG, hG⟩
    · have hf : IsRealAnalytic f := qinoflat_gram_test_analytic Q hΦ _
      have hf0 : f 0 ≠ 0 := by
        change qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (0 - topShellSum L ω₀) i)) ≠ 0
        rw [zero_sub]
        exact qinoflat_gram_test_ne_zero c hℓ _ hremQ
      exact ae_iff.2 (by simpa only [not_not] using hAN L hL f hf hf0)
    · apply qinoflat_gaussian_gram_fibre_ae_ne_zero hd hcG hG hL (topShellSum L ω₀) c hℓ
        (Φ := Φ) hΦ _ hremQ
      intro a b hab
      funext i
      unfold Φ
      rw [hab]
  filter_upwards [hx, hnull] with y hy hyne
  let ω := qinoflat_replace L x y
  let h := topShellSum L ω - topShellSum L ω₀
  have hcoef z : h.1.1 z = (coeffField 0 0 ω z - coeffField 0 0 ω₀ z : Mat d) :=
    qinoflat_coeffField_sub_of_prefix L hy₀.1 hy.1
      (fun k hk ↦ (qinoflat_replace_prefix L x y hk).trans (qinoflat_replace_prefix L x y₀ hk).symm) z
  have hid (i : Fin d) : (qinoflat_profile Q (Φ h i) : Vec d → ℝ) =ᵐ[volume.restrict Q]
      inviscidSolution 0 (basisVec i) ω := by
    filter_upwards [qinoflat_profile_ae Q (Φ h i), ae_restrict_mem isOpen_ball.measurableSet] with z hz hzQ
    have hzD : z ∈ qiholder_Dbar d := by
      change z ∈ closedBall (0 : Vec d) (1 / 2)
      rw [← qiflatS1_closure_cube]
      exact subset_closure (hQD hzQ)
    have hzclamp : qiflatS1_clamp z = ⟨z, hzD⟩ := Subtype.ext (qiflatS1_clamp_of_mem hzD)
    rw [hz, hzclamp]
    exact hidentify ω h hcoef i (hy.2.2.1 i) ⟨z, hzD⟩
  have he : f (topShellSum L y) = qinoflat_det Q (V ω) := by
    have ht : topShellSum L y = topShellSum L ω := (qinoflat_replace_topShellSum L x y).symm
    change qinoflat_det Q (fun i ↦ qinoflat_profile Q (Φ (topShellSum L y - topShellSum L ω₀) i)) = _
    rw [ht, qinoflat_det_eq Q _ _ hid, qinoflat_det_eq Q _ _ hy.2.1]
  exact fun hmem ↦ hyne (he.trans hmem)

/-- Fixed-cube Gram nonsingularity under (AN). -/
theorem qinoflat_ae_det_ne_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ (c : Vec d) (ℓ : ℝ), 0 < ℓ → Metric.ball c (ℓ / 2) ⊆ cube (0 : Vec d) 0 →
      ∀ᵐ ω ∂M.P.toMeasure,
        (qigramMatrix (Metric.ball c (ℓ / 2))
          (fun i ↦ inviscidSolution 0 (basisVec i) ω)).det ≠ 0 := by
  obtain ⟨γA, hγA, H⟩ := qinoflat_ae_det_ne_zero_of_an_or_gaussian d hd cstar hc
  exact ⟨γA, hγA, fun γ hγ hsmall M hM hrot hAN ↦ H γ hγ hsmall M hM hrot (Or.inl hAN)⟩

end QuenchedIntermittency.Flat
