module

public import SpontaneousStochasticity.Interfaces.Reversal
public import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Finiteness and measurability of quenched means -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Weak-Borel measurability of laws gives measurable evaluation on every Borel set. -/
theorem measurable_reversal_toMeasure {d : ℕ} {S : Type*} [MeasurableSpace S]
    {F : S → PathLaw d} (hF : @Measurable _ _ inferInstance (borel (PathLaw d)) F) :
    Measurable (fun z => (F z).toMeasure) := by
  let : ∀ z, IsProbabilityMeasure (F z).toMeasure := fun z => (F z).2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
  intro U hU
  have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
      (fun mu : PathLaw d => mu.toMeasure U) := by
    let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
    let : BorelSpace (PathLaw d) := ⟨rfl⟩
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro mu
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (show Tendsto id (𝓝 mu) (𝓝 mu) from tendsto_id) hU
  exact hEval.comp hF

private theorem reversal_integrable_of_log_tail {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ} (hf : Measurable f)
    (hf0 : ∀ w, 0 ≤ f w) {q c : ℝ} (hq : 1 ≤ q) (hc : 0 < c)
    (h : limsup (fun r : ℝ => ((r ^ (-q) : ℝ) : EReal) *
      ENNReal.log (μ {w | r < f w})) atTop ≤ ((-c) : EReal)) :
    Integrable f μ := by
  let a := c / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hlim : limsup (fun r : ℝ => ((r ^ (-q) : ℝ) : EReal) *
      ENNReal.log (μ {w | r < f w})) atTop < ((-a : ℝ) : EReal) :=
    h.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [a]; linarith only [hc]))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlim)
  let B := max T 1
  have htail (r : ℝ) : μ {w | r < f w} ≤ ENNReal.ofReal (Real.exp (a * B + (-a) * r)) := by
    by_cases hr : B ≤ r
    · have h1 : 1 ≤ r := (le_max_right _ _).trans hr
      have hr0 : 0 < r := zero_lt_one.trans_le h1
      have hp : 0 < r ^ q := Real.rpow_pos_of_pos hr0 _
      have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
      have hrq : r ≤ r ^ q := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hq
      have hlog := (hT r ((le_max_left _ _).trans hr)).le
      change ((r ^ (-q) : ℝ) : EReal) * ENNReal.log (μ {w | r < f w}) ≤
        ((-a : ℝ) : EReal) at hlog
      rw [Real.rpow_neg hr0.le, EReal.coe_inv, mul_comm, ← div_eq_mul_inv] at hlog
      have hlog' := (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hp) (EReal.coe_ne_top _)).mp hlog
      apply ENNReal.log_le_log_iff.mp
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      rw [← EReal.coe_mul] at hlog'
      exact hlog'.trans (EReal.coe_le_coe_iff.mpr (by
        calc
          r ^ q * (-a) ≤ r * (-a) := mul_le_mul_of_nonpos_right hrq (neg_nonpos.mpr ha.le)
          _ ≤ a * B + (-a) * r := by rw [mul_comm r]; exact le_add_of_nonneg_left (mul_nonneg ha.le hB)))
    · have hnonneg : 0 ≤ a * B + (-a) * r := by
        have hprod := mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_ge hr))
        linarith only [hprod]
      calc
        μ {w | r < f w} ≤ 1 := prob_le_one
        _ ≤ ENNReal.ofReal (Real.exp (a * B + (-a) * r)) := by
          rw [← ENNReal.ofReal_one, ← Real.exp_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hnonneg)
  have he : IntegrableOn (fun r : ℝ => Real.exp (a * B + (-a) * r)) (Ioi 0) := by
    simp_rw [Real.exp_add]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul _
  have hfinite := (hasFiniteIntegral_iff_ofReal
    (ae_of_all (volume.restrict (Ioi (0 : ℝ))) (fun _ => (Real.exp_pos _).le))).1 he.2
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf0) hf.aemeasurable]
  exact (lintegral_mono htail).trans_lt hfinite

private theorem reversal_integrable_displacement {d : ℕ} (law : PathLaw d)
    (x : Vec d) (t : ℝ≥0) {R q c : ℝ} (hR : 0 < R) (hq : 1 ≤ q) (hc : 0 < c)
    (h : limsup (fun r : ℝ => ((r ^ (-q) : ℝ) : EReal) *
      ENNReal.log (law.toMeasure {w | r * R < euclideanNorm (w t - x)})) atTop ≤
        ((-c) : EReal)) :
    Integrable (fun w => w t - x) law.toMeasure := by
  have hw : Continuous (fun w : ContinuousPath (Vec d) => w t - x) :=
    (ContinuousPath.continuous_eval t).sub continuous_const
  have he : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm vecNormSq vecDot
    exact Real.continuous_sqrt.comp
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i)))
  let f (w : ContinuousPath (Vec d)) := euclideanNorm (w t - x) / R
  have hf : Measurable f := ((he.comp hw).div_const R).measurable
  have hf0 : ∀ w, 0 ≤ f w := fun _ => div_nonneg (euclideanNorm_nonneg _) hR.le
  have hset (r : ℝ) : {w | r < f w} = {w | r * R < euclideanNorm (w t - x)} :=
    Set.ext (fun _ => lt_div_iff₀ hR)
  have hi := reversal_integrable_of_log_tail law.toMeasure hf hf0 hq hc (by simpa only [hset] using h)
  refine (hi.const_mul R).mono' hw.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  change ‖w t - x‖ ≤ R * (euclideanNorm (w t - x) / R)
  rw [mul_div_cancel₀ _ hR.ne']
  exact Algsuperdiff.Section5.Support.norm_le_sqrt_vecNormSq _

private theorem reversal_measurable_mean {d : ℕ} {A : Set (ShellSequence d)}
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (t : ℝ≥0) (R : ℝ) :
    Measurable (fun p : A × Vec d => ∫ w, w t - R • p.2 ∂(L p.1 (R • p.2)).toMeasure) := by
  let K : ProbabilityTheory.Kernel (A × Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L p.1 (R • p.2)).toMeasure,
      measurable_reversal_toMeasure (hL.comp (measurable_fst.prodMk (measurable_snd.const_smul R)))⟩
  have hK : ProbabilityTheory.IsMarkovKernel K := ⟨fun p => (L p.1 (R • p.2)).2⟩
  have hm : Measurable (fun z : (A × Vec d) × ContinuousPath (Vec d) => z.2 t - R • z.1.2) :=
    ((ContinuousPath.continuous_eval t).measurable.comp measurable_snd).sub
      ((measurable_snd.comp measurable_fst).const_smul R)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

/-- The normalized mean on a common event, using `t.tails` (quenched upper). -/
theorem bulkNormalizedMeanStmt_cond
    (h_tail : Interfaces.Tailroot.tailsQuenchedUpperStmt) :
    Interfaces.Reversal.bulkNormalizedMeanStmt := by
  intro d hd cstar hcstar
  obtain ⟨gamma0, c, hc, h⟩ := h_tail d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL hMeas
  obtain ⟨B, hBA, hsign, hB, hfull, hbound⟩ := h gamma hgamma P hP viscous hV A hAreg L hL
  refine ⟨B, hBA, hsign, hB, hfull, ?_⟩
  intro t ht R
  have hR : 0 < R := by
    unfold R inviscidSpreadingLength
    exact Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos_of_pos (div_pos hcstar hg.1)) ht) _
  have hq : 1 ≤ (2 - gamma) / (1 - gamma) :=
    (le_div_iff₀ (by linarith only [hg.2])).2 (by linarith)
  refine ⟨fun j x => reversal_integrable_displacement _ _ _ hR hq hc
    (hbound j.1 j.2 (R • x) t ht), ?_⟩
  change Measurable (fun p : B × Vec d => R⁻¹ • (∫ w, w t - R • p.2
    ∂(L ⟨p.1.1, hBA p.1.2⟩ (R • p.2)).toMeasure))
  have hemb : Measurable (fun j : B => (⟨j.1, hBA j.2⟩ : A)) :=
    measurable_subtype_coe.subtype_mk
  exact ((reversal_measurable_mean hMeas t R).const_smul R⁻¹).comp
    ((hemb.comp measurable_fst).prodMk measurable_snd)

/-- The selected means are finite for both signs on one common event, using
`t.tails` (quenched upper). The joint translation and stationarity are supplied by the shell law. -/
theorem reversalEnvironmentStmt_cond
    (h_tail : Interfaces.Tailroot.tailsQuenchedUpperStmt) :
    Interfaces.Reversal.reversalEnvironmentStmt := by
  intro d hd cstar hcstar
  obtain ⟨gamma0, c, hc, h⟩ := h_tail d hd cstar hcstar
  refine ⟨gamma0, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL _hMeas
  obtain ⟨B, hBA, hsign, hB, hfull, hbound⟩ := h gamma hgamma P hP viscous hV A hAreg L hL
  refine ⟨Shell.measurable_translate_joint, Shell.measurePreserving_translate hP,
    B, hBA, hsign, hB, hfull, ?_⟩
  intro j s hs negative
  let R := inviscidSpreadingLength hg hcstar s
  have hR : 0 < R := by
    unfold R inviscidSpreadingLength
    exact Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos_of_pos (div_pos hcstar hg.1)) hs) _
  have hq : 1 ≤ (2 - gamma) / (1 - gamma) :=
    (le_div_iff₀ (by linarith only [hg.2])).2 (by linarith)
  have hi (k : B) : Integrable (fun w => w s) (L ⟨k.1, hBA k.2⟩ 0).toMeasure := by
    simpa only [sub_zero] using reversal_integrable_displacement _ _ _ hR hq hc
      (hbound k.1 k.2 0 s hs)
  cases negative
  · exact hi j
  · exact hi ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩

end SpontaneousStochasticity.Reversal
