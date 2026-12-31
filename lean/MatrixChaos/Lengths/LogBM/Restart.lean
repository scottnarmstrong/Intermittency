module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.Probability.BrownianMotion.Basic
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.det_leftBrownian
import MatrixChaos.Frozen.hasLaw_log_norm_leftBrownian
import MatrixChaos.Frozen.indep_log_norm_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec

/-! # Brownian log-lengths from the Euler-product restart -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem length_mulVec_pos {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    0 < euclidNorm (M *ᵥ e) := by
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at he
  have hv : M *ᵥ e ≠ 0 := fun h =>
    he₀ (mulVec_injective_of_det_ne_zero hM (h.trans (mulVec_zero M).symm))
  apply Real.sqrt_pos.2
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((M *ᵥ e) i))
    (Ne.symm fun h => hv (dotProduct_self_eq_zero.1 h))

private theorem continuous_length_mulVec (e : Fin d → ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => euclidNorm (M *ᵥ e)) := by
  unfold euclidNorm mulVec dotProduct
  fun_prop

/-- Adapted processes with increments independent of the past have independent increments. -/
theorem logBM_indepIncrements_of_past {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hZ : ∀ t, Measurable[𝓕 t] (Z t))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (Z t - Z s) inferInstance) (𝓕 s) P) :
    HasIndepIncrements Z P := by
  intro n times htimes
  classical
  rw [iIndepFun_iff]
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro f hf
    by_cases hS : S.Nonempty
    · let j := S.max' hS
      have hj : j ∈ S := S.max'_mem hS
      have hsplit := Finset.insert_erase hj
      have hleft : MeasurableSet[𝓕 (times j.castSucc)] (⋂ i ∈ S.erase j, f i) := by
        apply MeasurableSet.biInter (S.erase j).countable_toSet
        intro i hi
        have hmem := Finset.mem_erase.mp hi
        have hij : i < j := lt_of_le_of_ne (S.le_max' i hmem.2) hmem.1
        have htime := htimes (Fin.succ_le_castSucc_iff.mpr hij)
        have hm₁ := (hZ _).mono (𝓕.mono htime) le_rfl
        have hm₂ := (hZ (times i.castSucc)).mono
          (𝓕.mono ((htimes (Fin.castSucc_le_succ i)).trans htime)) le_rfl
        exact (hm₁.sub hm₂).comap_le _ (hf i hmem.2)
      calc
        P (⋂ i ∈ S, f i) = P (f j ∩ ⋂ i ∈ S.erase j, f i) := by
          rw [← Finset.set_biInter_insert, hsplit]
        _ = P (f j) * P (⋂ i ∈ S.erase j, f i) :=
          (Indep_iff _ _ _).1 (hind _ _ (htimes (Fin.castSucc_le_succ j))) _ _ (hf j hj) hleft
        _ = ∏ i ∈ S, P (f i) := by
          rw [ih _ (Finset.erase_ssubset hj) (fun i hi => hf i (Finset.mem_of_mem_erase hi)),
            ← Finset.prod_insert (f := fun i => P (f i)) (Finset.notMem_erase j S), hsplit]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Centering and scaling the Euler log-length gives a pre-Brownian motion when the scale is nonzero. -/
theorem logBM_preBrownian_log_length {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 : ℝ} (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ}
    (hscale : β * Real.sqrt (tensorB d σS2) ≠ 0)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    IsPreBrownianReal (fun t ω => (Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ e)) -
      β ^ 2 * tensorA d σS2 σΩ2 * t) / (β * Real.sqrt (tensorB d σS2))) P := by
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let L (t : ℝ≥0) (ω : Ω) := Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ e))
  let a := β ^ 2 * tensorA d σS2 σΩ2
  let b := tensorB d σS2
  let c := β * Real.sqrt b
  let B (t : ℝ≥0) (ω : Ω) := (L t ω - a * t) / c
  let 𝓕 := augmentedFiltration P G hG.measurable
  have hb : 0 ≤ b := by dsimp [b, tensorB]; positivity
  have hc : c ≠ 0 := hscale
  have hL (t : ℝ≥0) : Measurable[𝓕 t] (L t) :=
    (Real.measurable_log.comp (continuous_length_mulVec e).measurable).comp
      (measurable_leftBrownian_augmentedFiltration hG β t)
  have hB (t : ℝ≥0) : Measurable[𝓕 t] (B t) :=
    ((hL t).sub measurable_const).div_const _
  have hpos (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 < euclidNorm (leftBrownian hG β t ω *ᵥ e) :=
    (Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1).mono
      fun _ h => length_mulVec_pos (h.trans_ne (Real.exp_ne_zero _)) he
  change IsPreBrownianReal B P
  apply HasIndepIncrements.isPreBrownianReal_of_hasLaw
  · intro t
    have law : HasLaw (L t) (gaussianReal (a * t) (Real.toNNReal (β ^ 2 * b * t))) P :=
      (hasLaw_log_norm_leftBrownian hd hS hΩ hne hG β he t).1
    have hv : 0 ≤ β ^ 2 * b * (t : ℝ) := by positivity
    have hc₂ : c ^ 2 = β ^ 2 * b := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt hb]
    have hv' : Real.toNNReal (β ^ 2 * b * (t : ℝ)) / NNReal.mk (c ^ 2) (sq_nonneg _) = t := by
      apply NNReal.eq
      change (Real.toNNReal (β ^ 2 * b * (t : ℝ)) : ℝ) / c ^ 2 = t
      rw [Real.coe_toNNReal _ hv, ← hc₂, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]
    have h := gaussianReal_div_const (gaussianReal_sub_const law (a * t)) c
    rw [sub_self, zero_div, hv'] at h
    exact h
  · refine logBM_indepIncrements_of_past hB fun s t hst => ?_
    let u := t - s
    have htime : s + u = t := add_tsub_cancel_of_le hst
    obtain ⟨hrestart, hind⟩ := leftBrownian_restart hG β u s
    let H := leftBrownian (hG.shift s) β u
    let v := fun ω => leftBrownian hG β s ω *ᵥ e
    let R := fun ω => Real.log (euclidNorm (H ω *ᵥ v ω) / euclidNorm (v ω))
    have hv : Measurable[𝓕 s] v := by
      have hm : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ e) := by
        unfold mulVec dotProduct
        fun_prop
      exact hm.measurable.comp (measurable_leftBrownian_augmentedFiltration hG β s)
    have hv₀ : ∀ᵐ ω ∂P, v ω ≠ 0 := (hpos s).mono fun ω hω hzero => by
      change 0 < euclidNorm (v ω) at hω
      simp [hzero, euclidNorm] at hω
    have hH : IdentDistrib H H P P := .refl H.measurable.aemeasurable
    have hR : Indep (MeasurableSpace.comap R inferInstance) (𝓕 s) P :=
      (indep_log_norm_leftBrownian hd hS hΩ hne (hG.shift s) β u (𝓕.le s) hH
        (indep_of_indep_of_le_left hind (le_iSup
          (fun r => MeasurableSpace.comap (leftBrownian (hG.shift s) β r) inferInstance) u))
        hv hv₀).1
    have hmR : Measurable[MeasurableSpace.comap R inferInstance] R :=
      Measurable.of_comap_le le_rfl
    have hm : Measurable[MeasurableSpace.comap R inferInstance]
        (fun ω => (R ω - a * u) / c) :=
      (hmR.sub measurable_const).div_const _
    have heq : (B t - B s) =ᵐ[P] fun ω => (R ω - a * u) / c := by
      filter_upwards [hrestart, hpos t, hpos s] with ω hr ht hs
      rw [htime] at hr
      have hmul : H ω *ᵥ v ω = leftBrownian hG β t ω *ᵥ e := by
        rw [hr, ← mulVec_mulVec]
      dsimp only [Pi.sub_apply, B, R]
      rw [hmul, Real.log_div ht.ne' hs.ne', NNReal.coe_sub hst]
      change (L t ω - a * t) / c - (L s ω - a * s) / c =
        (L t ω - L s ω - a * ((t : ℝ) - s)) / c
      rw [← sub_div]
      congr 1
      ring
    have hRm : Measurable R := by
      unfold R v H euclidNorm mulVec dotProduct
      have hm₁ := (leftBrownian (hG.shift s) β u).measurable
      have hm₂ := (leftBrownian hG β s).measurable
      fun_prop
    have hdiff : Measurable (B t - B s) :=
      ((hB t).mono (𝓕.le t) le_rfl).sub ((hB s).mono (𝓕.le s) le_rfl)
    exact indep_of_indep_of_le_left (Indep.sup_nullSets hR.symm).symm
      (measurable_sup_nullSets_of_ae_eq hRm.comap_le hdiff hm heq).comap_le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {β : ℝ} {e : Fin d → ℝ}

/-- The length along a unit vector stays positive for all times on the determinant event. -/
theorem logBM_ae_length_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (he : e ⬝ᵥ e = 1)
    (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∀ᵐ ω ∂P, ∀ t, 0 < euclidNorm (Y t ω *ᵥ e) :=
  (det_leftBrownian hd hS hΩ hne hG β hY).mono
    fun _ h t => length_mulVec_pos ((h t).trans_ne (Real.exp_ne_zero _)) he

/-- Standardizing the log-length of a continuous version gives Brownian motion. -/
theorem logBM_isBrownianReal (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2)
    (hscale : β * Real.sqrt (tensorB d σS2) ≠ 0) (he : e ⬝ᵥ e = 1)
    (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    IsBrownianReal (fun t ω => (Real.log (euclidNorm (Y t ω *ᵥ e)) -
      β ^ 2 * tensorA d σS2 σΩ2 * t) / (β * Real.sqrt (tensorB d σS2))) P := by
  refine ⟨(logBM_preBrownian_log_length hd hS hΩ hne hG hscale he).congr ?_,
    (logBM_ae_length_pos hd hS hΩ hne hG he hY).mono ?_⟩
  · intro t
    filter_upwards [hY.2.2 t] with ω hω
    simp only [hω]
  · intro ω hω
    have hm := (continuous_length_mulVec e).comp (hY.2.1 ω)
    exact ((hm.log fun t => (hω t).ne').sub
      (continuous_const.mul NNReal.continuous_coe)).div_const _

end MatrixChaos
