module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Occupation.NullThreshold.SmallSets
import SpontaneousStochasticity.Energyform.CubeLimits
import SpontaneousStochasticity.Exitcont.Continuity
import SpontaneousStochasticity.Viscous.Exist.Occupation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Null occupation at the standing smallness threshold

On the occupation event, killed occupation of a Lebesgue-null set vanishes by
outer regularity and the small-set estimate. Monotone convergence along the
triadic exhaustion then gives the full discounted occupation identity.
-/

public section

namespace SpontaneousStochasticity.Occupation

open Filter Homogenization Interfaces.Event MarkovProcess MeasureTheory Set Viscous
open scoped ENNReal NNReal

private theorem nullThreshold_discount_integrable :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  simpa only [IntegrableOn, neg_one_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) 0

private theorem nullThreshold_eval_measurable {d : ℕ} :
    Measurable (fun p : ContinuousPath (Vec d) × ℝ => p.1 p.2.toNNReal) :=
  ContinuousEval.continuous_eval.measurable.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

private theorem nullThreshold_survival_measurable {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q) :
    MeasurableSet {p : ContinuousPath (Vec d) × ℝ |
      ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1} :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst)

open _root_.Classical in
private theorem nullThreshold_killed_eq {d : ℕ} {Q U : Set (Vec d)}
    (hQ : IsOpen Q) (hU : MeasurableSet U) (law : PathLaw d) :
    (∫⁻ w, (∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w},
        ENNReal.ofReal (Real.exp (-t)) * U.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
      ∂law.toMeasure) =
      ENNReal.ofReal (∫ w, occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w
        ∂law.toMeasure) := by
  let S : Set (ContinuousPath (Vec d) × ℝ) :=
    {p | ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1}
  let f (p : ContinuousPath (Vec d) × ℝ) :=
    Real.exp (-p.2) * U.indicator (fun _ => (1 : ℝ)) (p.1 p.2.toNNReal)
  have hS : MeasurableSet S := nullThreshold_survival_measurable hQ
  have hf : Measurable f :=
    (Real.continuous_exp.comp continuous_snd.neg).measurable.mul
      ((measurable_const.indicator hU).comp nullThreshold_eval_measurable)
  have hf₀ (p) : 0 ≤ f p := by
    apply mul_nonneg (Real.exp_pos _).le
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hf₁ (p) : ‖f p‖ ≤ Real.exp (-p.2) := by
    rw [Real.norm_of_nonneg (hf₀ p), ← mul_one (Real.exp (-p.2))]
    exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  let σ : Measure ℝ := volume.restrict (Ici 0)
  have hdom (w : ContinuousPath (Vec d)) (t : ℝ) :
      ‖S.indicator f (w, t)‖ ≤ Real.exp (-t) := by
    by_cases ht : (w, t) ∈ S
    · rw [indicator_of_mem ht]
      exact hf₁ (w, t)
    · rw [indicator_of_notMem ht, norm_zero]
      exact (Real.exp_pos _).le
  have hpath (w : ContinuousPath (Vec d)) :
      Integrable (fun t => S.indicator f (w, t)) σ :=
    nullThreshold_discount_integrable.mono' ((hf.indicator hS).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hdom w))
  have heq (w : ContinuousPath (Vec d)) :
      occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w =
        ∫ t, S.indicator f (w, t) ∂σ := by
    have hw : MeasurableSet {t : ℝ | (w, t) ∈ S} := measurable_prodMk_left hS
    change _ = ∫ t, {t : ℝ | (w, t) ∈ S}.indicator (fun t => f (w, t)) t ∂σ
    rw [integral_indicator hw, Measure.restrict_restrict hw, occupationIntegral]
    rw [inter_comm]
    simp only [neg_one_mul]
    rfl
  have hnonneg (w : ContinuousPath (Vec d)) : 0 ≤
      occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w := by
    rw [heq]
    exact integral_nonneg (fun _ => indicator_nonneg (fun p _ => hf₀ p) _)
  have hInt : Integrable (occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))))
      law.toMeasure := by
    refine (integrable_const (∫ t, Real.exp (-t) ∂σ)).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact (hf.indicator hS).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.congr
        (ae_of_all _ fun w => (heq w).symm)
    rw [heq]
    exact norm_integral_le_of_norm_le nullThreshold_discount_integrable (ae_of_all _ (hdom w))
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnonneg)]
  apply lintegral_congr
  intro w
  rw [heq, ofReal_integral_eq_lintegral_ofReal (hpath w)
    (ae_of_all _ fun _ => indicator_nonneg (fun p _ => hf₀ p) _)]
  have hw : MeasurableSet {t : ℝ | (w, t) ∈ S} := measurable_prodMk_left hS
  have he : (fun t => ENNReal.ofReal (S.indicator f (w, t))) =
      {t : ℝ | (w, t) ∈ S}.indicator
        (fun t => ENNReal.ofReal (Real.exp (-t)) *
          U.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal)) := by
    funext t
    by_cases ht : (w, t) ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ {t : ℝ | (w, t) ∈ S} from ht)]
      dsimp only [f]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      by_cases hu : w t.toNNReal ∈ U
      · simp only [indicator_of_mem hu, ENNReal.ofReal_one]
      · simp only [indicator_of_notMem hu, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem ht, ENNReal.ofReal_zero, indicator_of_notMem
        (show t ∉ {t : ℝ | (w, t) ∈ S} from ht)]
  rw [he, lintegral_indicator hw, Measure.restrict_restrict hw, inter_comm]
  rfl

open _root_.Classical in
private theorem nullThreshold_killed_zero {d : ℕ} {Q Z : Set (Vec d)} (hQ : IsOpen Q)
    (hZ : MeasurableSet Z) (hnull : volume Z = 0) (law : PathLaw d)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ U : Set (Vec d), IsOpen U → U ⊆ Q →
      (∫ w, occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w
          ∂law.toMeasure) ≤ C * (volume U).toReal ^ a) :
    (∫⁻ w, (∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w},
        ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
      ∂law.toMeasure) = 0 := by
  let I := ∫ w, occupationIntegral Q 1 (Z.indicator (fun _ => (1 : ℝ))) w ∂law.toMeasure
  rw [nullThreshold_killed_eq hQ hZ]
  apply ENNReal.ofReal_eq_zero.mpr
  change I ≤ 0
  by_contra! hI
  let δ : ℝ := (I / C) ^ a⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hI hC) _
  obtain ⟨V, hZV, hV, hVδ⟩ := Z.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal δ)
    (by rw [hnull]; exact ENNReal.ofReal_pos.mpr hδ)
  let U := V ∩ Q
  have hU : IsOpen U := hV.inter hQ
  have hvol : volume U < ENNReal.ofReal δ := (measure_mono inter_subset_left).trans_lt hVδ
  have hr : (volume U).toReal < δ := by
    rw [← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hvol
  have hbound' := hbound U hU inter_subset_right
  have hmono : ENNReal.ofReal I ≤ ENNReal.ofReal (∫ w,
      occupationIntegral Q 1 (U.indicator (fun _ => (1 : ℝ))) w ∂law.toMeasure) := by
    rw [show I = _ from rfl, ← nullThreshold_killed_eq hQ hZ, ← nullThreshold_killed_eq hQ hU.measurableSet]
    refine lintegral_mono fun w => setLIntegral_mono' ?_ fun t ht => ?_
    · exact measurableSet_Ici.inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    apply mul_le_mul_right
    by_cases hz : w t.toNNReal ∈ Z
    · have hq := ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal ht.2
      rw [indicator_of_mem hz, indicator_of_mem (show w t.toNNReal ∈ U from ⟨hZV hz, hq⟩)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hδpow : δ ^ a = I / C := Real.rpow_inv_rpow (div_nonneg hI.le hC.le) ha.ne'
  have hlt : C * (volume U).toReal ^ a < I := by
    calc
      _ < C * δ ^ a := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow ENNReal.toReal_nonneg hr ha) hC
      _ = I := by rw [hδpow, mul_div_cancel₀ _ hC.ne']
  exact hmono.not_gt ((ENNReal.ofReal_lt_ofReal_iff hI).mpr (hbound'.trans_lt hlt))

open _root_.Classical in
private theorem nullThreshold_exhaustion {d : ℕ} (x : Vec d) (Z : Set (Vec d))
    (hZ : MeasurableSet Z) (law : PathLaw d)
    (hzero : ∀ M : ℕ+, x ∈ (triadicCube d M : Set (Vec d)) →
      (∫⁻ w, (∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t <
            ContinuousPath.exitTime (triadicCube d M : Set (Vec d)) w},
          ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
        ∂law.toMeasure) = 0) :
    (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
      ∂law.toMeasure) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Energyform.eventually_subset_energyform_triadicCube (isCompact_singleton (x := x)))
  let M (n : ℕ) : ℕ+ := ⟨n + N + 1, Nat.succ_pos _⟩
  let Q (n : ℕ) := triadicCube d (M n)
  have hstart (n : ℕ) : x ∈ (Q n : Set (Vec d)) :=
    hN (n + N) (Nat.le_add_left N n) (mem_singleton x)
  let S (n : ℕ) : Set (ContinuousPath (Vec d) × ℝ) :=
    {p | ENNReal.ofReal p.2 < ContinuousPath.exitTime (Q n : Set (Vec d)) p.1}
  have hS (n : ℕ) : MeasurableSet (S n) := nullThreshold_survival_measurable (Q n).isOpen
  have hmono : Monotone S := by
    intro m n hmn p hp
    change ENNReal.ofReal p.2 < ContinuousPath.exitTime (Q m : Set (Vec d)) p.1 at hp
    change ENNReal.ofReal p.2 < ContinuousPath.exitTime (Q n : Set (Vec d)) p.1
    have hmn' : (M m).val ≤ (M n).val := by
      change m + N + 1 ≤ n + N + 1
      omega
    exact hp.trans_le (Exitcont.monotone_cube_exitTime 0 p.1
      (pow_le_pow_right₀ (by norm_num) hmn'))
  have hsome (p : ContinuousPath (Vec d) × ℝ) : ∃ n, p ∈ S n := by
    let t := p.2.toNNReal
    have hc : IsCompact (p.1 '' Iic t) := by
      rw [← Icc_bot]
      exact isCompact_Icc.image p.1.continuous
    obtain ⟨k, hk⟩ := eventually_atTop.mp (Energyform.eventually_subset_energyform_triadicCube hc)
    refine ⟨k, ?_⟩
    change (t : ℝ≥0∞) < ContinuousPath.exitTime (Q k : Set (Vec d)) p.1
    apply lt_of_not_ge
    intro h
    obtain ⟨s, hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (Q k).isOpen t p.1).mp h
    exact hs (hk (k + N) (Nat.le_add_right k N) ⟨s, s.property, rfl⟩)
  let f (p : ContinuousPath (Vec d) × ℝ) :=
    ENNReal.ofReal (Real.exp (-p.2)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 p.2.toNNReal)
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg).measurable).mul
      ((measurable_const.indicator hZ).comp nullThreshold_eval_measurable)
  let σ : Measure ℝ := volume.restrict (Ici 0)
  let F (n : ℕ) (w : ContinuousPath (Vec d)) := ∫⁻ t, (S n).indicator f (w, t) ∂σ
  have hF (n : ℕ) : Measurable (F n) := (hf.indicator (hS n)).lintegral_prod_right'
  have hFn : Monotone F := fun _ _ hmn _ =>
    lintegral_mono fun t => indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) _
  have hF0 (n : ℕ) : (∫⁻ w, F n w ∂law.toMeasure) = 0 := by
    convert hzero (M n) (hstart n) using 1
    apply lintegral_congr
    intro w
    have hw : MeasurableSet {t : ℝ | (w, t) ∈ S n} := measurable_prodMk_left (hS n)
    change (∫⁻ t, {t : ℝ | (w, t) ∈ S n}.indicator (fun t => f (w, t)) t ∂σ) = _
    rw [lintegral_indicator hw, Measure.restrict_restrict hw, inter_comm]
    rfl
  have hs (w : ContinuousPath (Vec d)) :
      (⨆ n, F n w) = ∫⁻ t, f (w, t) ∂σ := by
    rw [← lintegral_iSup (μ := σ) (f := fun n t => (S n).indicator f (w, t))
      (fun n => (hf.indicator (hS n)).comp
      (measurable_const.prodMk measurable_id))
      (fun _ _ hmn _ => indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le) _)]
    apply lintegral_congr
    intro t
    apply le_antisymm (iSup_le fun n => indicator_le_self _ _ _)
    obtain ⟨n, hn⟩ := hsome (w, t)
    exact (indicator_of_mem hn f).symm.le.trans (le_iSup (fun n => (S n).indicator f (w, t)) n)
  change (∫⁻ w, (∫⁻ t, f (w, t) ∂σ) ∂law.toMeasure) = 0
  simp_rw [← hs]
  rw [lintegral_iSup hF hFn]
  simp only [hF0, iSup_const]

open _root_.Classical in
/-- Discounted occupation of each Borel Lebesgue-null set vanishes on the occupation event
under the standing smallness threshold (sections/08-limit.tex:195–201). -/
theorem occupationModulusNullOnOccupation_threshold :
    ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
      ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
        ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1),
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (C1 Creg : ℝ) (kC : ℕ), 0 < Creg → Creg * Real.sqrt gamma ≤ 1 / 4 →
          ∀ (V : OmegaReg d gamma → {r : ℝ // 0 < r} → Vec d → PathLaw d),
            (∀ j nu, IsViscousPathFamily hg j nu (V j nu)) →
          ∀ (Acc Asel : Set (ShellSequence d)),
            Interfaces.Closed.isClosedCubeEvent hd hg P Acc → Asel ⊆ Acc →
          ∀ holderEvents : ℕ+ → ℕ+ → Set (ShellSequence d),
            (∀ M l, isOccupationHolderEvent hg P hP Creg C1 kC M l (holderEvents M l)) →
            let X := fun (M l : ℕ+) => CutoffRegularity.literalCutoffDepth hP (Cellprob.cellDyadicViscosity l.val)
              C1 (1 - Creg * Real.sqrt gamma) kC (M.val : ℤ) 0
            let Aocc := omegaOcc gamma Asel X holderEvents
            ∀ (hSel : Asel ⊆ OmegaReg d gamma)
              (L : Asel → Vec d → PathLaw d), IsInviscidLimitFamily P V Asel hSel L →
            ∀ (j : Aocc) (x : Vec d) (Z : Set (Vec d)), MeasurableSet Z → volume Z = 0 →
              (∫⁻ w, (∫⁻ t in Set.Ici (0 : ℝ),
                  ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
                  ∂(L ⟨j.1, Set.mem_of_mem_inter_left j.2⟩ x).toMeasure) = 0 := by
  intro d inst hd cstar hcstar
  obtain ⟨gamma0, hsmall⟩ := occupation_small_sets_uniform_threshold d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hg hg32 P hP C1 Creg kC hCreg hβ V hV Acc Asel hcc hsub holderEvents hE X Aocc
    hSel L hL j x Z hZ hnull
  let law := L ⟨j.1, Set.mem_of_mem_inter_left j.2⟩ x
  apply nullThreshold_exhaustion x Z hZ law
  intro M hx
  obtain ⟨C, hC, hbound⟩ := hsmall gamma hg Creg hCreg hβ P hP C1 kC Acc Asel hcc hsub
    holderEvents hE V hV hSel L hL j M
  let a := (1 - Creg * Real.sqrt gamma) / ((d : ℝ) + (1 - Creg * Real.sqrt gamma))
  have hα : 0 < 1 - Creg * Real.sqrt gamma := by linarith only [hβ]
  have ha : 0 < a := div_pos hα (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα)
  exact nullThreshold_killed_zero (triadicCube d M).isOpen hZ hnull law hC ha (hbound x hx)

end SpontaneousStochasticity.Occupation
