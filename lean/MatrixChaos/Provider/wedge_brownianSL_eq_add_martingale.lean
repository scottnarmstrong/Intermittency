module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.wedgeNorm
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL
import MatrixChaos.Lengths.Law.Brownian
import MatrixChaos.Lengths.Law.Frames
import MatrixChaos.Lengths.Mart.CenteredIncrements
import MatrixChaos.Lengths.Mart.IndependentObservable

/-! Proof of `MatrixChaos.wedge_brownianSL_eq_add_martingale`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

open Lengths

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def volume {k : ℕ} (e : Fin k → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  wedgeNorm (fun a => M *ᵥ e a)

private theorem continuous_volume {k : ℕ} (e : Fin k → Fin d → ℝ) : Continuous (volume e) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
    Matrix.of fun a b => ∑ i, (∑ j, M i j * e a j) * (∑ j, M i j * e b j))
  fun_prop

private theorem centered_transpose_log_volume_law (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {e : Fin k → Fin d → ℝ} (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0)
    (s : ℝ≥0) :
    HasLaw (fun ω => Real.log (volume e (brownianSL hG s ω)ᵀ) - aK d k * s)
      (gaussianReal 0 (Real.toNNReal (bK d k * s))) P := by
  have hm := Real.measurable_log.comp (continuous_volume e).measurable
  have h := (identDistrib_transpose_brownianSL hd hG s).comp hm
  have hl := (brownianSL_wedge_fixed_time hd hG hk hkd he s).1
  have hl' : HasLaw (fun ω => Real.log (volume e (brownianSL hG s ω)ᵀ))
      (gaussianReal (aK d k * s) (Real.toNNReal (bK d k * s))) P :=
    ⟨h.aemeasurable_fst, h.map_eq.trans hl.map_eq⟩
  simpa only [sub_self] using gaussianReal_sub_const hl' (aK d k * s)

private theorem ae_unit_det_transpose_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, IsUnit ((brownianSL hG s ω)ᵀ).det := by
  obtain ⟨Y, hY⟩ := exists_isContinuousVersion_brownianSL hG
  filter_upwards [det_brownianSL hd hG hY, hY.2.2 s] with ω hdet heq
  rw [det_transpose, ← heq, hdet s]
  exact isUnit_one

private theorem log_volume_increment_law (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t s : ℝ≥0) :
    ∃ D : Ω → ℝ, Measurable D ∧
      (D =ᵐ[P] fun ω => Real.log (volume e (brownianSL hG (t + s) ω)ᵀ) -
        Real.log (volume e (brownianSL hG t ω)ᵀ) - aK d k * s) ∧
      HasLaw D (gaussianReal 0 (Real.toNNReal (bK d k * s))) P ∧
      Indep (MeasurableSpace.comap D inferInstance) (augmentedFiltration P G hG.measurable t) P := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let ℱ := augmentedFiltration P G hG.measurable
  let A : Ω → Matrix (Fin d) (Fin d) ℝ := brownianSL (hG.shift t) s
  let B : Ω → Matrix (Fin d) (Fin d) ℝ := brownianSL hG t
  let f : Ω × Matrix (Fin d) (Fin d) ℝ → ℝ := fun z =>
    Real.log (volume e (z.2ᵀ * (B z.1)ᵀ)) - Real.log (volume e (B z.1)ᵀ) - aK d k * s
  have hB : Measurable[ℱ t] B := measurable_brownianSL_augmentedFiltration hG t
  have hA : Measurable A := (brownianSL (hG.shift t) s).measurable
  have hTr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hlog := Real.measurable_log.comp (continuous_volume e).measurable
  have hf : @Measurable (Ω × Matrix (Fin d) (Fin d) ℝ) ℝ
      (@Prod.instMeasurableSpace Ω _ (ℱ t) _) _ f := by
    have hBfst := hTr.comp (hB.comp (@measurable_fst Ω (Matrix (Fin d) (Fin d) ℝ) (ℱ t) inferInstance))
    have hAsnd := hTr.comp (@measurable_snd Ω (Matrix (Fin d) (Fin d) ℝ) (ℱ t) inferInstance)
    let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have hmul : Measurable (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
        z.1 * z.2) := (continuous_fst.matrix_mul continuous_snd).measurable
    exact ((hlog.comp (hmul.comp (hAsnd.prodMk hBfst))).sub (hlog.comp hBfst)).sub
      measurable_const
  obtain ⟨hRestart, hInd⟩ := brownianSL_restart hd hG s t
  have hIndA : Indep (MeasurableSpace.comap A inferInstance) (ℱ t) P :=
    indep_of_indep_of_le_left hInd
      (le_iSup (fun u => MeasurableSpace.comap (brownianSL (hG.shift t) u) inferInstance) s)
  have hSec : ∀ᵐ ω ∂P, HasLaw (fun M => f (ω, M))
      (gaussianReal 0 (Real.toNNReal (bK d k * s))) (P.map A) := by
    filter_upwards [ae_unit_det_transpose_brownianSL hd hG t] with ω hω
    obtain ⟨v, hv, hratio⟩ := exists_frame_wedgeNorm_mul (B ω)ᵀ hω he
    have hvLaw := centered_transpose_log_volume_law hd (hG.shift t) hk hkd hv s
    have hMv : Measurable (fun M => f (ω, M)) :=
      hf.comp (@measurable_prodMk_left Ω _ (ℱ t) _ ω)
    have hEq : (fun η => f (ω, A η)) =ᵐ[P]
        fun η => Real.log (volume v (A η)ᵀ) - aK d k * s := by
      filter_upwards [ae_unit_det_transpose_brownianSL hd (hG.shift t) s] with η hη
      change Real.log (volume e ((A η)ᵀ * (B ω)ᵀ)) -
        Real.log (volume e (B ω)ᵀ) - aK d k * s =
          Real.log (volume v (A η)ᵀ) - aK d k * s
      have hposA : 0 < volume v (A η)ᵀ := wedgeNorm_mulVec_pos hη hv
      have hposB : 0 < volume e (B ω)ᵀ := wedgeNorm_mulVec_pos hω he
      rw [show volume e ((A η)ᵀ * (B ω)ᵀ) =
          volume v (A η)ᵀ * volume e (B ω)ᵀ from hratio _,
        Real.log_mul hposA.ne' hposB.ne',
        add_sub_cancel_right]
    refine ⟨hMv.aemeasurable, ?_⟩
    rw [Measure.map_map hMv hA]
    exact (hvLaw.congr hEq).map_eq
  obtain ⟨hLaw, hIndD⟩ := hasLaw_indep_of_sections (ℱ.le t) hA hIndA hf hSec
  have hid : @Measurable Ω Ω _ (ℱ t) id := fun _ h => ℱ.le t _ h
  refine ⟨fun ω => f (ω, A ω), hf.comp (hid.prodMk hA), ?_, hLaw, hIndD⟩
  filter_upwards [hRestart] with ω hω
  change Real.log (volume e ((A ω)ᵀ * (B ω)ᵀ)) - Real.log (volume e (B ω)ᵀ) -
    aK d k * s = _
  rw [hω, transpose_mul]

/-- Proposition 2.6(ii), (e.bm.wedge), for any continuous version of the right Brownian
Euler limit. -/
theorem wedge_brownianSL_eq_add_martingale (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∃ N : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => N t ω) ∧
      Martingale N (augmentedFiltration P G hG.measurable) P ∧
      Martingale (fun t ω => N t ω ^ 2 - bK d k * t) (augmentedFiltration P G hG.measurable) P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Real.log (wedgeNorm fun a => (Y t ω)ᵀ *ᵥ e a) = aK d k * t + N t ω := by
  classical
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let ℱ := augmentedFiltration P G hG.measurable
  have hdet := det_brownianSL hd hG hY
  obtain ⟨bad, hbad, hbm, hb0⟩ := exists_measurable_superset_of_null (ae_iff.1 hdet)
  have hgood : ∀ᵐ ω ∂P, ω ∉ bad := by
    rw [ae_iff, show {ω | ¬ω ∉ bad} = bad from Set.ext fun _ => not_not]
    exact hb0
  let N : ℝ≥0 → Ω → ℝ := fun t ω =>
    if ω ∈ bad then 0 else Real.log (volume e (Y t ω)ᵀ) - aK d k * t
  have hNpath : ∀ ω, Continuous fun t => N t ω := by
    intro ω
    by_cases hω : ω ∈ bad
    · simpa only [N, ite_eq_left hω] using (continuous_const : Continuous fun _ : ℝ≥0 => (0 : ℝ))
    · have hpositive (t : ℝ≥0) : 0 < volume e (Y t ω)ᵀ := by
        have hωdet : ∀ t, (Y t ω).det = 1 := by
          by_contra hn
          exact hω (hbad hn)
        apply wedgeNorm_mulVec_pos _ he
        rw [det_transpose, hωdet t]
        exact isUnit_one
      have hc := (continuous_volume e).comp (hY.2.1 ω).matrix_transpose
      simp only [N, ite_eq_right hω]
      exact (hc.log (fun t => (hpositive t).ne')).fun_sub
        (continuous_const.fun_mul NNReal.continuous_coe)
  have hTr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hlog := Real.measurable_log.comp ((continuous_volume e).measurable.comp hTr)
  have hNeq (t : ℝ≥0) : N t =ᵐ[P]
      fun ω => Real.log (volume e (brownianSL hG t ω)ᵀ) - aK d k * t := by
    filter_upwards [hgood, hY.2.2 t] with ω hω heq
    simp only [N, ite_eq_right hω, heq]
  have hNm (t : ℝ≥0) : Measurable (N t) :=
    measurable_const.ite hbm (((hlog.comp (hY.1 t)).sub measurable_const))
  have hNadapt : StronglyAdapted ℱ N := by
    intro t
    have hFt := measurable_brownianSL_augmentedFiltration hG t
    have h := ((hlog.comp hFt).sub (measurable_const (a := aK d k * t))).stronglyMeasurable
    have hm := measurable_sup_nullSets_of_ae_eq (ℱ.le t) (hNm t) h.measurable (hNeq t)
    have hle : (ℱ t) ⊔ MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} ≤ ℱ t :=
      sup_le le_rfl le_sup_right
    exact (hm.mono hle le_rfl).stronglyMeasurable
  have hN₂ (t : ℝ≥0) : MemLp (N t) 2 P :=
    ((centered_transpose_log_volume_law hd hG hk hkd he t).congr (hNeq t)).memLp
      (memLp_id_gaussianReal' 2 (by simp))
  have hb : 0 ≤ bK d k := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
    unfold bK
    positivity
  obtain ⟨hMart, hQuad⟩ := martingales_of_gaussian_increments hb hNadapt hN₂
    (fun t s => by
      obtain ⟨D, hm, hD, hl, hi⟩ := log_volume_increment_law hd hG hk hkd he t s
      refine ⟨D, hm, ?_, hl, hi⟩
      filter_upwards [hNeq (t + s), hNeq t, hD] with ω hts ht hω
      simp only [Pi.sub_apply, hts, ht, hω, NNReal.coe_add]
      ring)
  refine ⟨N, hNpath, hMart, hQuad, ?_⟩
  filter_upwards [hgood] with ω hω
  intro t
  change Real.log (volume e (Y t ω)ᵀ) = aK d k * t + N t ω
  simp only [N, ite_eq_right hω]
  ring

end MatrixChaos.Provider
