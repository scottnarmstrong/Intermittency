module

public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import Mathlib.Probability.Martingale.Basic
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Process.Quadratic.Dissipation
import LagrangianIntermittency.Stochastic.Sampling.LayerCake
import LagrangianIntermittency.Stochastic.Sampling.OptionalTime

/-!
# The Garsia–Neveu bound `E[A_t^q] ≤ (4q)^q E[(𝖬*_t)^{2q}]` (Step 5 of Proposition 4.4(d), 07:59)

If `𝖬` is a bounded martingale, `𝖬² - A` is a martingale and `E[A_t] < ∞`, then for the optional
time `ς = inf {s : ε ≤ A_s}` (no augmentation of the filtration is needed)
`E[(A_t - ε)₊] ≤ E[A_t - A_{ς ∧ t}] = E[(𝖬_t - 𝖬_{ς ∧ t})²] ≤ 4 E[(𝖬*_t)² 1_{ε ≤ A_t}]`,
and the layer-cake inequality gives the second inequality of `e.process.gn`.
-/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling Homogenization Set
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The Garsia–Neveu bound for abstract processes: `M` bounded with continuous paths, `A`
nondecreasing, adapted, null at `0`, continuous where finite, `M` and `M² - A` martingales, and `S`
a majorant of `|M|` on `[0, t]`. -/
private theorem ljgn_lintegral_rpow_le_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ≥0 m} {Mp : ℝ≥0 → Ω → ℝ}
    {A : ℝ≥0 → Ω → ℝ≥0∞} {S : Ω → ℝ≥0∞} {C : ℝ} {t : ℝ≥0}
    (hC : ∀ s p, |Mp s p| ≤ C) (hMcont : ∀ p, Continuous fun s ↦ Mp s p)
    (had : ∀ s, Measurable[ℱ s] (A s)) (hmono : ∀ p, Monotone fun s ↦ A s p)
    (hcont : ∀ p, (∀ s, A s p < ⊤) → Continuous fun s ↦ A s p)
    (hA0 : ∀ p, A 0 p = 0) (hM0 : ∀ p, Mp 0 p = 0)
    (hM : Martingale Mp ℱ μ) (hZ : Martingale (fun s p ↦ Mp s p ^ 2 - (A s p).toReal) ℱ μ)
    (hfin : ∀ s, ∫⁻ p, A s p ∂μ < ⊤) (hSm : Measurable S)
    (hS : ∀ s ≤ t, ∀ p, ENNReal.ofReal |Mp s p| ≤ S p) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ p, A t p ^ q ∂μ ≤ ENNReal.ofReal ((4 * q) ^ q) * ∫⁻ p, S p ^ (2 * q) ∂μ := by
  have hAm (s : ℝ≥0) : Measurable (A s) := (had s).mono (ℱ.le s) le_rfl
  have hgood : ∀ᵐ p ∂μ, ∀ s, A s p < ⊤ := by
    have h : ∀ᵐ p ∂μ, ∀ n : ℕ, A n p < ⊤ :=
      ae_all_iff.2 fun n ↦ ae_lt_top (hAm n) (hfin n).ne
    filter_upwards [h] with p hp s
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact (hmono p hn).trans_lt (hp n)
  refine Stochastic.ljstop_lintegral_rpow_le (A := A t) (S := S)
    (hAm t).aemeasurable hSm.aemeasurable (fun ε ↦ ?_) hq
  -- the optional time `ς ∧ t`
  set T : Ω → ℝ≥0 := fun p ↦ sInf {s | ε ≤ A s p ∨ t ≤ s} with hTdef
  have hne (p : Ω) : {s | ε ≤ A s p ∨ t ≤ s}.Nonempty := ⟨t, Or.inr le_rfl⟩
  have hTt (p : Ω) : T p ≤ t :=
    csInf_le (OrderBot.bddBelow _) (Or.inr le_rfl)
  have hTopt (s : ℝ≥0) :
      MeasurableSet[ℱ s] {p | T p < s} := by
    set r : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
    have h : {p | T p < s} = ⋃ n, ⋃ _ : r n < s, {p | ε ≤ A (r n) p ∨ t ≤ r n} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn, h⟩ ↦
        (csInf_le (OrderBot.bddBelow {s | ε ≤ A s p ∨ t ≤ s}) h).trans_lt hn⟩
      obtain ⟨a, ha, has⟩ := exists_lt_of_csInf_lt (hne p) h
      obtain ⟨_, ⟨n, rfl⟩, han, hns⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between has
      exact ⟨n, hns, ha.imp (fun h ↦ h.trans (hmono p han.le)) fun h ↦ h.trans han.le⟩
    rw [h]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun hn ↦ ?_
    exact (ℱ.mono hn.le _
      (had (r n) (measurableSet_Ici (a := ε)))).union (MeasurableSet.const _)
  have hAT (p : Ω) (hp : ∀ s, A s p < ⊤) : A (T p) p ≤ ε := by
    rcases eq_or_ne (T p) 0 with h0 | h0
    · rw [h0, hA0]
      exact zero_le
    have : (𝓝[<] (T p)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    refine le_of_tendsto ((hcont p hp).continuousWithinAt (s := Iio (T p))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (not_le.1 fun h ↦ notMem_of_lt_csInf (s := {s | ε ≤ A s p ∨ t ≤ s}) hs
      (OrderBot.bddBelow _) (Or.inl h)).le
  have hTeq (p : Ω) (hp : ¬ε ≤ A t p) : T p = t := by
    refine le_antisymm (hTt p) (le_csInf (hne p) fun s hs ↦ ?_)
    exact hs.elim (fun h ↦ le_of_not_ge fun hst ↦ hp (h.trans (hmono p hst))) id
  -- optional sampling for `𝖬² - A` and for `𝖬`
  set Z : ℝ≥0 → Ω → ℝ := fun s p ↦ Mp s p ^ 2 - (A s p).toReal with hZdef
  have hZright : ∀ᵐ p ∂μ, ∀ v, ContinuousWithinAt (fun s ↦ Z s p) (Ici v) v := by
    filter_upwards [hgood] with p hp v
    exact (((hMcont p).pow 2).sub (ENNReal.continuousOn_toReal.comp_continuous (hcont p hp)
      fun s ↦ (hp s).ne)).continuousWithinAt
  have hAi (s : ℝ≥0) : Integrable (fun p ↦ (A s p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hAm s).aemeasurable (hfin s).ne
  have hMsq (s : ℝ≥0) (p : Ω) : ‖Mp s p ^ 2‖ ≤ C ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s p) 2
  have hG (v : ℝ≥0) : Integrable (fun p ↦ C ^ 2 + (A v p).toReal) μ :=
    (integrable_const _).add (hAi v)
  have hdom (v : ℝ≥0) : ∀ᵐ p ∂μ, ∀ s ≤ v, |Z s p| ≤ C ^ 2 + (A v p).toReal := by
    filter_upwards [hgood] with p hp s hs
    refine (abs_sub _ _).trans (add_le_add (hMsq s p) ?_)
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (hp v).ne (hmono p hs)
  have hZTi : Integrable (fun p ↦ Z (T p) p) μ :=
    Stochastic.ljstop_integrable_stoppedValue hZ hZright hG hdom hTopt hTt
  have hZ0 (p : Ω) : Z 0 p = 0 := by
    simp [Z, hM0, hA0]
  have hZT : ∫ p, Z (T p) p ∂μ = 0 := by
    rw [Stochastic.ljstop_integral_stoppedValue_eq hZ hZright hG hdom hTopt hTt]
    simp only [hZ0, integral_zero]
  have hZt : ∫ p, Z t p ∂μ = 0 := by
    have h : ∫ p in univ, Z 0 p ∂μ = ∫ p in univ, Z t p ∂μ :=
      hZ.setIntegral_eq (zero_le : 0 ≤ t) MeasurableSet.univ
    simpa only [setIntegral_univ, hZ0, integral_zero, eq_comm] using h
  have hMright : ∀ᵐ p ∂μ, ∀ v, ContinuousWithinAt (fun s ↦ Mp s p) (Ici v) v :=
    ae_of_all _ fun p _ ↦ (hMcont p).continuousWithinAt
  have horth : ∫ p, (Mp t p - Mp (T p) p) ^ 2 ∂μ =
      (∫ p, Mp t p ^ 2 ∂μ) - ∫ p, Mp (T p) p ^ 2 ∂μ :=
    Stochastic.ljstop_integral_sq_sub_stoppedValue hM hMright (ae_of_all _ fun p s ↦ hC s p)
      hTopt hTt
  have hMTm : AEStronglyMeasurable (fun p ↦ Mp (T p) p) μ :=
    (Stochastic.ljstop_integrable_stoppedValue hM hMright (G := fun _ _ ↦ C)
      (fun _ ↦ integrable_const _) (fun _ ↦ ae_of_all _ fun p s _ ↦ hC s p)
      hTopt hTt).aestronglyMeasurable
  have hMm : AEStronglyMeasurable (Mp t) μ := (hM.integrable t).aestronglyMeasurable
  have hMti : Integrable (fun p ↦ Mp t p ^ 2) μ :=
    .of_bound (hMm.pow 2) (C ^ 2) (ae_of_all _ fun p ↦ hMsq t p)
  have hMTi : Integrable (fun p ↦ Mp (T p) p ^ 2) μ :=
    .of_bound (hMTm.pow 2) (C ^ 2) (ae_of_all _ fun p ↦ hMsq (T p) p)
  have hATi : Integrable (fun p ↦ (A (T p) p).toReal) μ :=
    (hMTi.sub hZTi).congr (ae_of_all _ fun p ↦ sub_sub_cancel _ _)
  have hdiff : ∫ p, (A t p).toReal - (A (T p) p).toReal ∂μ =
      ∫ p, (Mp t p - Mp (T p) p) ^ 2 ∂μ := by
    have h1 : ∫ p, (A t p).toReal ∂μ = ∫ p, Mp t p ^ 2 ∂μ := by
      rw [integral_sub hMti (hAi t), sub_eq_zero] at hZt
      exact hZt.symm
    have h2 : ∫ p, (A (T p) p).toReal ∂μ = ∫ p, Mp (T p) p ^ 2 ∂μ := by
      have h : ∫ p, Mp (T p) p ^ 2 - (A (T p) p).toReal ∂μ = 0 := hZT
      rw [integral_sub hMTi hATi, sub_eq_zero] at h
      exact h.symm
    rw [integral_sub (hAi t) hATi, h1, h2, horth]
  have hiW : Integrable (fun p ↦ (Mp t p - Mp (T p) p) ^ 2) μ := by
    refine .of_bound ((hMm.sub hMTm).pow 2) ((C + C) ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC _ p) (hC _ p))) 2
  calc ∫⁻ p, (A t p - ε) ∂μ
      ≤ ∫⁻ p, ENNReal.ofReal ((A t p).toReal - (A (T p) p).toReal) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgood] with p hp
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hp t).ne,
          ENNReal.ofReal_toReal (hp (T p)).ne]
        exact tsub_le_tsub_left (hAT p hp) _
    _ = ENNReal.ofReal (∫ p, (A t p).toReal - (A (T p) p).toReal ∂μ) := by
        refine (ofReal_integral_eq_lintegral_ofReal ((hAi t).sub hATi) ?_).symm
        filter_upwards [hgood] with p hp
        exact sub_nonneg.2 (ENNReal.toReal_mono (hp t).ne (hmono p (hTt p)))
    _ = ∫⁻ p, ENNReal.ofReal ((Mp t p - Mp (T p) p) ^ 2) ∂μ := by
        rw [hdiff, ofReal_integral_eq_lintegral_ofReal hiW (ae_of_all _ fun _ ↦ sq_nonneg _)]
    _ ≤ ∫⁻ p, 4 * {p | ε ≤ A t p}.indicator (fun p ↦ S p ^ 2) p ∂μ := by
        refine lintegral_mono fun p ↦ ?_
        by_cases h : ε ≤ A t p
        · rw [indicator_of_mem (show p ∈ {p | ε ≤ A t p} from h), ← sq_abs,
            ENNReal.ofReal_pow (abs_nonneg _),
            show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow, two_mul]
          refine pow_le_pow_left' ?_ 2
          exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
            (ENNReal.ofReal_add_le.trans (add_le_add (hS t le_rfl p) (hS _ (hTt p) p)))
        · simp [hTeq p h]
    _ = 4 * ∫⁻ p, {p | ε ≤ A t p}.indicator (fun p ↦ S p ^ 2) p ∂μ :=
        lintegral_const_mul' _ _ (by norm_num)

/-- **The second inequality of `e.process.gn`**: if `𝖬` is bounded, `𝖬` and `𝖬² - A` are
martingales and `A` is integrable, then `E[A_t^q] ≤ (4q)^q E[(𝖬*_t)^{2q}]` for every `q ≥ 1`. -/
theorem ljgn_lintegral_dissipation_rpow_le {U : Set (Vec d)} (hU : IsOpen U) (ν : ℝ)
    {g : Vec d → Vec d} (hg : Measurable g) {u : Vec d → ℝ} (hu : Continuous u)
    {μ : Measure (ContinuousPath (Vec d))} [IsFiniteMeasure μ] {C : ℝ}
    (hC : ∀ t p, |pathIncrement U u t p| ≤ C)
    (hM : Martingale (fun t p ↦ pathIncrement U u t p) ContinuousPath.canonicalFiltration μ)
    (hZ : Martingale (fun t p ↦ pathIncrement U u t p ^ 2 - (pathDissipation U ν g t p).toReal)
      ContinuousPath.canonicalFiltration μ)
    (hfin : ∀ t, ∫⁻ p, pathDissipation U ν g t p ∂μ < ⊤) (t : ℝ≥0) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ p, pathDissipation U ν g t p ^ q ∂μ ≤
      ENNReal.ofReal ((4 * q) ^ q) * ∫⁻ p, pathMaxIncrement U u t p ^ (2 * q) ∂μ := by
  obtain ⟨had, hmono, hcont⟩ := ljmartB_adapted_A hU ν hg
  have hMcont (p : ContinuousPath (Vec d)) : Continuous fun s ↦ pathIncrement U u s p := by
    have hT : Continuous fun s : ℝ≥0 ↦ stoppedTime U s p :=
      ENNReal.continuousOn_toNNReal.comp_continuous
        (ENNReal.continuous_coe.min continuous_const)
        fun s ↦ ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
    exact (hu.comp ((map_continuous p).comp hT)).sub continuous_const
  have hSm : Measurable (pathMaxIncrement U u t) := by
    rw [funext (Paths.pathMaxIncrement_eq_iSup_rat hu t)]
    exact Measurable.iSup fun r ↦ ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hu.measurable.comp (Paths.measurable_eval_stoppedTime hU _)).sub
        (hu.measurable.comp (ContinuousPath.measurable_coordinateProcess 0))))
  have h0 (p : ContinuousPath (Vec d)) : stoppedTime U 0 p = 0 := by simp [stoppedTime]
  refine ljgn_lintegral_rpow_le_of_martingale (Mp := fun s p ↦ pathIncrement U u s p)
    (A := fun s p ↦ pathDissipation U ν g s p) (S := pathMaxIncrement U u t) hC hMcont had
    hmono hcont (fun p ↦ by simp [pathDissipation, h0]) (fun p ↦ by simp [pathIncrement, h0]) hM hZ hfin hSm
    (fun s hs p ↦ ?_) hq
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0 : ℝ≥0) t) ↦
    ENNReal.ofReal |pathIncrement U u s p|) s ⟨zero_le, hs⟩

end LagrangianIntermittency.Process
