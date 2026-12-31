module

public import SpontaneousStochasticity.AnnealedMoments.Scale
public import SpontaneousStochasticity.Frozen.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Gauge.Cutoff
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Threshold.Transfer
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import MarkovProcess.Path.ExitTime

/-! # Averaging the centered exit tail over the shell law -/

public section

namespace SpontaneousStochasticity.AnnealedMoments

open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

theorem continuous_annealed_displacement {d : ℕ} (t : NNReal) :
    Continuous (fun w : ContinuousPath (Vec d) => euclideanNorm (w t)) := by
  have h : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm vecNormSq vecDot
    exact Real.continuous_sqrt.comp
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i)))
  exact h.comp (ContinuousPath.continuous_eval t)

private theorem measurable_annealed_pathLaw_toMeasure {d : ℕ} {A : Set (ShellSequence d)}
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)) :
    Measurable (fun j => (L j 0).toMeasure) := by
  let : ∀ j, IsProbabilityMeasure (L j 0).toMeasure := fun j => (L j 0).2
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
      (show Filter.Tendsto id (nhds mu) (nhds mu) from Filter.tendsto_id) hU
  exact hEval.comp (hL.comp (measurable_id.prodMk measurable_const))

/-- Integration under the annealed law is iterated integration over shells
and paths. -/
theorem lintegral_annealedPathLaw {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {f : ContinuousPath (Vec d) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂(annealedPathLaw P hA hfull L hL).toMeasure) =
      ∫⁻ j : A, (∫⁻ w, f w ∂(L j 0).toMeasure) ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
  change (∫⁻ w, f w ∂((P.toMeasure.comap ((↑) : A → ShellSequence d)).bind
    (fun j => (L j 0).toMeasure))) = _
  exact Measure.lintegral_bind (measurable_annealed_pathLaw_toMeasure hL).aemeasurable hf.aemeasurable

private theorem measure_annealedPathLaw_le_of_exception {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A B : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) (hB : MeasurableSet B)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {E : Set (ContinuousPath (Vec d))} (hE : MeasurableSet E) {q : ℝ≥0∞}
    (h : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      (j : ShellSequence d) ∉ B → (L j 0).toMeasure E ≤ q) :
    (annealedPathLaw P hA hfull L hL).toMeasure E ≤ P.toMeasure B + q := by
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let B' : Set A := ((↑) : A → ShellSequence d) ⁻¹' B
  have hB' : MeasurableSet B' := measurable_subtype_coe hB
  have hprob : μ univ = 1 := by
    dsimp only [μ]
    rw [(MeasurableEmbedding.subtype_coe hA).comap_apply, image_univ, Subtype.range_coe, hfull]
  change ((μ.bind fun j => (L j 0).toMeasure) E) ≤ _
  rw [Measure.bind_apply hE (measurable_annealed_pathLaw_toMeasure hL).aemeasurable]
  calc
    _ ≤ ∫⁻ j : A, B'.indicator 1 j + q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with j hj
      by_cases hjB : j ∈ B'
      · rw [indicator_of_mem hjB]
        exact ((measure_mono (subset_univ E)).trans_eq (measure_univ)).trans (le_self_add)
      · rw [indicator_of_notMem hjB, zero_add]
        exact hj hjB
    _ = μ B' + q := by
      have hI : Measurable (B'.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hB'
      rw [lintegral_add_left hI, lintegral_indicator_one hB', lintegral_const, hprob, mul_one]
    _ ≤ _ := by
      dsimp only [μ]
      rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
      have hmono : P.toMeasure (((↑) : A → ShellSequence d) '' B') ≤ P.toMeasure B :=
        measure_mono (image_preimage_subset _ _)
      exact add_le_add_left hmono _

private theorem sq_norm_le_of_mem_centered_openCube {d : ℕ} {x : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hx : x ∈ openCube 0 r) : (euclideanNorm x) ^ (2 : ℕ) ≤ (d : ℝ) * r ^ (2 : ℕ) := by
  rw [euclideanNorm_sq, vecNormSq, vecDot]
  calc
    _ ≤ ∑ _ : Fin d, r ^ (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hx i (mem_univ i)
      change (0 : ℝ) - r / 2 < x i ∧ x i < 0 + r / 2 at hi
      have habs : |x i| ≤ r := abs_le.mpr ⟨by linarith only [hi.1, hr], by linarith only [hi.2, hr]⟩
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = _ := by simp

/-- The quenched decay and the probability of failing the threshold give
separate terms in the annealed tail. The constants are independent of
viscosity, time and sign. -/
theorem viscous_annealed_sq_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) {A : Set (ShellSequence d)}
        (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) (hAreg : A ⊆ OmegaReg d gamma)
        (negative : Bool) (L : A → Vec d → PathLaw d)
        (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
        (∀ j : A, IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
          (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (L j)) →
        ∀ (t : NNReal), 0 < t → ∀ u ≥ 1,
          let R := 3 * Real.sqrt (d : ℝ) * intrinsicScale nu.1 cstar gamma (t : ℝ)
          (annealedPathLaw P hA hfull L hL).toMeasure
            {w | u < (euclideanNorm (w t) / R) ^ (2 : ℕ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * u))) + ENNReal.ofReal (Real.exp (-(c * u))) := by
  obtain ⟨c, C, _, delta, gT, hc, hC, _, _, hgT, hthreshold⟩ :=
    Threshold.viscous_exit_threshold d hd cstar hcstar
  let g0 := min gT cstar
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) := ⟨lt_min hgT.1 hcstar, (min_le_left _ _).trans hgT.2⟩
  refine ⟨c, C, g0, hc, hC, hg0, ?_⟩
  intro gamma hg P hP nu A hA hfull hAreg negative L hL hcharacter t ht u hu
  have hgT' : 0 < gamma ∧ gamma ≤ gT := ⟨hg.1, hg.2.trans (min_le_left _ _)⟩
  have hgc : gamma ≤ cstar := hg.2.trans (min_le_right _ _)
  let R := intrinsicScale nu.1 cstar gamma (t : ℝ)
  let V := 3 * Real.sqrt (d : ℝ) * R
  let E : Set (ContinuousPath (Vec d)) := {w | u < (euclideanNorm (w t) / V) ^ (2 : ℕ)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_annealed_displacement t).measurable.div_const V |>.pow_const 2)
  have hR : 0 < R := intrinsicScale_pos nu.2 hcstar hg.1 ht
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hV : 0 < V := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hdR)) hR
  have hsu : 1 ≤ Real.sqrt u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  obtain ⟨m, hm, hm'⟩ := exists_auxiliaryScale
    (show 0 < 3 * (Real.sqrt u * R) from by positivity)
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hrlo : Real.sqrt u * R ≤ r := by
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hm'
    linarith only [hm']
  have hmR : R ≤ r := (le_mul_of_one_le_left hR.le hsu).trans hrlo
  let b := displacementMinScale nu.1 cstar gamma (t : ℝ) m
  have hub : u ≤ b := by
    have h := (le_div_iff₀ hR).2 hrlo
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg u) h 2
    rw [Real.sq_sqrt (zero_le_one.trans hu)] at hs
    exact hs.trans (sq_ratio_le_displacementMinScale nu.2 hcstar ⟨hg.1, hg.2.trans hg0.2⟩ hgc ht m hmR)
  have hsubset : E ⊆ {w | ContinuousPath.exitTime (openCube (0 : Vec d) r) w ≤ (t : ℝ≥0∞)} := by
    intro w hw
    apply ContinuousPath.exitTime_le_of_notMem
    intro hmem
    have hs := sq_norm_le_of_mem_centered_openCube hr.le hmem
    have hrhi : r ^ (2 : ℕ) ≤ (3 * (Real.sqrt u * R)) ^ (2 : ℕ) := pow_le_pow_left₀ hr.le hm 2
    have huV : (d : ℝ) * (3 * (Real.sqrt u * R)) ^ (2 : ℕ) = u * V ^ (2 : ℕ) := by
      dsimp only [V]
      rw [mul_pow, mul_pow (Real.sqrt u), mul_pow, mul_pow (3 : ℝ),
        Real.sq_sqrt (zero_le_one.trans hu), Real.sq_sqrt hdR.le]
      ring
    change u < (euclideanNorm (w t) / V) ^ (2 : ℕ) at hw
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hV)] at hw
    exact hw.not_ge (hs.trans ((mul_le_mul_of_nonneg_left hrhi hdR.le).trans_eq huV))
  obtain ⟨Y, _, _, hY⟩ := hthreshold gamma hgT' P hP nu m
  let S := fun j => Threshold.exitThreshold delta gamma (Y 0 j)
  obtain ⟨hSm, _, _, hStail, _, _, hExit⟩ := hY 0
  let B : Set (ShellSequence d) := {j | ENNReal.ofReal b < S j}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hSm
  have hRestrict : P.toMeasure.restrict A = P.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hA).2 hfull)
  have hExitA := (ae_restrict_iff_subtype hA).1 (hRestrict ▸ hExit)
  have hzero : (0 : Vec d) ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)) := by
    intro i _
    change (0 : ℝ) - (3 : ℝ) ^ (m - 1) / 2 < 0 ∧ 0 < 0 + (3 : ℝ) ^ (m - 1) / 2
    have hp : (0 : ℝ) < (3 : ℝ) ^ (m - 1) := zpow_pos (by norm_num) _
    constructor <;> linarith only [hp]
  have hsplit := measure_annealedPathLaw_le_of_exception P hA hfull hB hL hE
    (q := ENNReal.ofReal (Real.exp (-c * b))) (by
      filter_upwards [hExitA] with j hj hjB
      obtain ⟨hjreg, _, hjExit⟩ := hj
      have htrigger : S j.1 ≤ ENNReal.ofReal b := le_of_not_gt hjB
      refine (measure_mono hsubset).trans (hjExit negative (L j) ?_ t ht htrigger 0 hzero)
      exact hcharacter j)
  have hexp : Real.exp (-c * b) ≤ Real.exp (-(c * u)) :=
    Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left hub hc.le))
  exact hsplit.trans (add_le_add
    ((hStail b ((zero_le_one.trans hu).trans hub)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using hexp) hC.le)))
    (ENNReal.ofReal_le_ofReal hexp))

end SpontaneousStochasticity.AnnealedMoments
