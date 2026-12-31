module

public import MatrixChaos.Angular.Dynkin.Derivative
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
import MatrixChaos.Angular.Dynkin.Continuity
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Common.Law.NullSets
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Prod

/-! # Dynkin's martingale for the column of the transposed Euler limit -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularDynkin_measurable_version
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (brownianSL hG)) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (Y t) := by
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm := measurable_sup_nullSets_of_ae_eq
    ((augmentedFiltration P G hG.measurable).le t) (hY.1 t)
    (measurable_brownianSL_augmentedFiltration hG t) (hY.2.2 t)
  change Measurable[((⨆ u ≤ t, MeasurableSpace.comap (G u) inferInstance) ⊔
    MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}) ⊔
    MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}] (Y t) at hm
  rw [sup_assoc, sup_idem] at hm
  exact hm

private theorem angularDynkin_integral_adapted {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), X r.toNNReal ω) := by
  let b (r : ℝ) (ω : Ω) := X (min r.toNNReal t) ω
  let : MeasurableSpace Ω := ℱ t
  have hbm : Measurable (Function.uncurry b) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (hXc ω).comp (continuous_real_toNNReal.min continuous_const))
      (fun r => (hXm (min r.toNNReal t)).mono (ℱ.mono (min_le_right _ _)) le_rfl)
  have hbI : StronglyMeasurable (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), b r ω) := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact hbm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 (t : ℝ)))
  convert hbI using 1
  funext ω
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  change X r.toNNReal ω = X (min r.toNNReal t) ω
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

private theorem angularDynkin_setIntegral_transition (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (ξ : Fin d → ℝ) (s u : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[augmentedFiltration P G hG.measurable s] A)
    {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) {B : ℝ} (hB : ∀ y, ‖k y‖ ≤ B) :
    ∫ ω in A, k ((Y (s + u) ω)ᵀ *ᵥ ξ) ∂P =
      ∫ ω in A, angularTransition hG u k ((Y s ω)ᵀ *ᵥ ξ) ∂P := by
  let ℱ := augmentedFiltration P G hG.measurable
  let η (t : ℝ≥0) (ω : Ω) := (Y t ω)ᵀ *ᵥ ξ
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hact : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  have hi : Integrable (fun ω => k (η (s + u) ω)) P :=
    (integrable_const B).mono' (hk.measurable.comp (hact.measurable.comp (hY.1 _))).aestronglyMeasurable
      (ae_of_all _ fun ω => hB _)
  have hηeq (r : ℝ≥0) : η r =ᵐ[P] fun ω => (brownianSL hG r ω)ᵀ *ᵥ ξ :=
    (hY.2.2 r).mono fun ω hω => congrArg (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) hω
  have hh := (condExp_congr_ae (m := ℱ s) ((hηeq (s + u)).mono
    fun ω hω => congrArg k hω)).trans
    ((condExp_angularTransition hd hG u s ξ hk.measurable hB).trans
      ((hηeq s).symm.mono fun ω hω => congrArg (angularTransition hG u k) hω))
  exact (setIntegral_condExp (ℱ.le s) hi hA).symm.trans
    (setIntegral_congr_ae ((ℱ.le s) A hA) (hh.mono fun _ h _ => h))

/-- Dynkin's formula for compactly supported twice continuously differentiable tests, along
any continuous version of the transposed column process. -/
theorem martingale_angularDynkin (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (ξ : Fin d → ℝ) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) :
    Martingale (fun t ω => g ((Y t ω)ᵀ *ᵥ ξ) - g ξ -
      ∫ r in (0 : ℝ)..(t : ℝ), angularGenerator g ((Y r.toNNReal ω)ᵀ *ᵥ ξ))
      (augmentedFiltration P G hG.measurable) P := by
  let ℱ := augmentedFiltration P G hG.measurable
  let η (t : ℝ≥0) (ω : Ω) : Fin d → ℝ := (Y t ω)ᵀ *ᵥ ξ
  let f (t : ℝ≥0) (ω : Ω) := g (η t ω)
  let a (r : ℝ) (ω : Ω) := angularGenerator g (η r.toNNReal ω)
  let I (t : ℝ≥0) (ω : Ω) := ∫ r in (0 : ℝ)..(t : ℝ), a r ω
  let M (t : ℝ≥0) (ω : Ω) := f t ω - g ξ - I t ω
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hact : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => Xᵀ *ᵥ ξ) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  have hηm (u : ℝ≥0) : Measurable[ℱ u] (η u) :=
    hact.measurable.comp (angularDynkin_measurable_version hG hY u)
  have hηc (ω : Ω) : Continuous (fun u => η u ω) := hact.comp (hY.2.1 ω)
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous (f := g) hc hg.continuous
  obtain ⟨hLc, hLk⟩ := continuous_hasCompactSupport_angularGenerator (g := g) hg hc
  have hex : ∃ L : ℝ, ∀ y, ‖angularGenerator g y‖ ≤ L :=
    HasCompactSupport.exists_bound_of_continuous (f := angularGenerator g) hLk hLc
  obtain ⟨L, hL⟩ := hex
  have hLa (ω : Ω) : Continuous (fun r => a r ω) :=
    hLc.comp ((hηc ω).comp continuous_real_toNNReal)
  have hI (t : ℝ≥0) : StronglyMeasurable[ℱ t] (I t) :=
    angularDynkin_integral_adapted (X := fun r ω => angularGenerator g (η r ω))
      (fun r => hLc.measurable.comp (hηm r)) (fun ω => hLc.comp (hηc ω)) t
  have hM (t : ℝ≥0) : StronglyMeasurable[ℱ t] (M t) :=
    (((hg.continuous.measurable.comp (hηm t)).stronglyMeasurable).sub
      stronglyMeasurable_const).sub (hI t)
  have hi {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) {B : ℝ}
      (hB : ∀ y, ‖k y‖ ≤ B) (t : ℝ≥0) : Integrable (fun ω => k (η t ω)) P :=
    (integrable_const B).mono'
      (hk.measurable.comp ((hηm t).mono (ℱ.le t) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun ω => hB _)
  have hIi (t : ℝ≥0) : Integrable (I t) P := by
    refine (integrable_const ((t : ℝ) * L)).mono' ((hI t).mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simpa only [I, sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => a r ω)
        (a := 0) (b := (t : ℝ)) (fun r _ => hL (η r.toNNReal ω))
  have hMi (t : ℝ≥0) : Integrable (M t) P :=
    ((hi hg.continuous hC t).sub (integrable_const (g ξ))).sub (hIi t)
  refine ⟨hM, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hMi t)
    (fun A _ _ => (hMi s).integrableOn) (fun A hA _ => ?_) (hM s).aestronglyMeasurable).symm
  let u := t - s
  have hu : s + u = t := add_tsub_cancel_of_le hst
  let b (r : ℝ) (ω : Ω) := angularGenerator g (η (s + r.toNNReal) ω)
  have hbm : Measurable (Function.uncurry b) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => hLc.comp ((hηc ω).comp (continuous_const.add continuous_real_toNNReal)))
      (fun r => hLc.measurable.comp ((hηm _).mono (ℱ.le _) le_rfl))
  let p (r : ℝ) (ω : Ω) := angularTransition hG r.toNNReal (angularGenerator g) (η s ω)
  have hpc (ω : Ω) : Continuous (fun r => p r ω) := by
    let arg (r : ℝ) : ℝ≥0 × (Fin d → ℝ) := (r.toNNReal, η s ω)
    have harg : Continuous arg := continuous_real_toNNReal.prodMk continuous_const
    have hh : Continuous ((fun q : ℝ≥0 × (Fin d → ℝ) =>
        angularTransition hG q.1 (angularGenerator g) q.2) ∘ arg) :=
      (continuous_angularTransition hG hLc hL).comp harg
    exact hh
  have hpm : Measurable (Function.uncurry p) :=
    measurable_uncurry_of_continuous_of_measurable hpc (fun r =>
      (measurable_angularTransition hG _ hLc.measurable).comp
        ((hηm s).mono (ℱ.le s) le_rfl))
  have hpB (r : ℝ) (ω : Ω) : ‖p r ω‖ ≤ L :=
    by simpa only [p, angularTransition, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P)
        (f := fun ω' => angularGenerator g ((brownianSL hG r.toNNReal ω')ᵀ *ᵥ η s ω))
        (ae_of_all _ fun ω' => hL ((brownianSL hG r.toNNReal ω')ᵀ *ᵥ η s ω)))
  let : IsFiniteMeasure (volume.restrict (uIoc 0 (u : ℝ))) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  have hswap {k : ℝ → Ω → ℝ} (hm : Measurable (Function.uncurry k))
      (hb : ∀ r ω, ‖k r ω‖ ≤ L) :
      ∫ r in (0 : ℝ)..(u : ℝ), ∫ ω in A, k r ω ∂P =
        ∫ ω in A, (∫ r in (0 : ℝ)..(u : ℝ), k r ω) ∂P :=
    intervalIntegral_integral_swap ((integrable_const L).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => hb x.1 x.2))
  have htime : (∫ ω in A, (∫ r in (0 : ℝ)..(u : ℝ), p r ω) ∂P) =
      ∫ ω in A, (I t ω - I s ω) ∂P := by
    calc
      _ = ∫ r in (0 : ℝ)..(u : ℝ), ∫ ω in A, p r ω ∂P := (hswap hpm hpB).symm
      _ = ∫ r in (0 : ℝ)..(u : ℝ), ∫ ω in A, b r ω ∂P := by
        apply intervalIntegral.integral_congr
        intro r _
        exact (angularDynkin_setIntegral_transition hd hG hY ξ s r.toNNReal hA hLc hL).symm
      _ = ∫ ω in A, (∫ r in (0 : ℝ)..(u : ℝ), b r ω) ∂P := hswap hbm (fun _ _ => hL _)
      _ = _ := by
        congr 1
        funext ω
        have htranslate := intervalIntegral.integral_comp_add_right (f := fun r => a r ω)
          (a := 0) (b := (u : ℝ)) (s : ℝ)
        have hut : (s : ℝ) + (u : ℝ) = t := by exact_mod_cast hu
        simp only [zero_add, add_comm (u : ℝ), hut] at htranslate
        calc
          _ = ∫ r in (0 : ℝ)..(u : ℝ), a (r + s) ω := by
            apply intervalIntegral.integral_congr
            intro r hr
            rw [uIcc_of_le u.coe_nonneg] at hr
            simp only [b, a, Real.toNNReal_add hr.1 s.coe_nonneg, Real.toNNReal_coe, add_comm s]
          _ = ∫ r in (s : ℝ)..(t : ℝ), a r ω := htranslate
          _ = I t ω - I s ω := by
            dsimp only [I]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              ((hLa ω).intervalIntegrable 0 s) ((hLa ω).intervalIntegrable s t)]
            ring
  have hdiff : ∫ ω in A, (f t ω - f s ω) ∂P = ∫ ω in A, (I t ω - I s ω) ∂P := by
    rw [integral_sub ((hi hg.continuous hC t).integrableOn) ((hi hg.continuous hC s).integrableOn)]
    have he := angularDynkin_setIntegral_transition hd hG hY ξ s u hA hg.continuous hC
    rw [hu] at he
    rw [show (∫ ω in A, f t ω ∂P) = ∫ ω in A, angularTransition hG u g (η s ω) ∂P from he]
    rw [← htime]
    have hpoint (ω : Ω) : angularTransition hG u g (η s ω) =
        f s ω + ∫ r in (0 : ℝ)..(u : ℝ), p r ω :=
      angularTransition_eq_add_integral hd hG hg hc (η s ω) u
    have hpi : IntegrableOn (fun ω => ∫ r in (0 : ℝ)..(u : ℝ), p r ω) A P := by
      have h := (integrable_const L :
        Integrable (fun _ : ℝ × Ω => L) ((volume.restrict (uIoc 0 (u : ℝ))).prod (P.restrict A))).mono'
        hpm.aestronglyMeasurable (ae_of_all _ fun x => hpB x.1 x.2)
      simpa only [IntegrableOn, Function.uncurry_def, intervalIntegral.integral_of_le u.coe_nonneg,
        uIoc_of_le u.coe_nonneg] using h.integral_prod_right
    simp_rw [hpoint]
    rw [integral_add (hi hg.continuous hC s).integrableOn hpi, add_sub_cancel_left]
  have hzero : (∫ ω in A, M t ω - M s ω ∂P) = 0 := by
    have heq (ω : Ω) : M t ω - M s ω = (f t ω - f s ω) - (I t ω - I s ω) := by
      dsimp only [M]; ring
    simp_rw [heq]
    have hfi : IntegrableOn (fun ω => f t ω - f s ω) A P :=
      ((hi hg.continuous hC t).sub (hi hg.continuous hC s)).integrableOn
    have hIi' : IntegrableOn (fun ω => I t ω - I s ω) A P :=
      ((hIi t).sub (hIi s)).integrableOn
    rw [integral_sub hfi hIi', hdiff, sub_self]
  rw [integral_sub (hMi t).integrableOn (hMi s).integrableOn, sub_eq_zero] at hzero
  exact hzero.symm

end MatrixChaos
