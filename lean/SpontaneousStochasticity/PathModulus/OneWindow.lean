module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.PathModulus.TimeScale
import SpontaneousStochasticity.Limitexits.Exits
import SpontaneousStochasticity.Markov.Assembly
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice

/-! # The small-scale one-window displacement estimate -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
  (triadicLattice triadicGridPoint triadicGridPoint_mem_triadicLattice
    norm_sub_triadicGridPoint_lt norm_triadicGridPoint_le)
open Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

/-- A displacement larger than the prescribed size occurs within the window. -/
@[expose] def modulusWindowFailure {d : ℕ} (T : ℝ≥0) (r : ℝ) :
    Set (ContinuousPath (Vec d)) :=
  {w | ∃ u : ℝ≥0, u ≤ T ∧ r < dist (w u) (w 0)}

theorem modulusWindowFailure_isOpen {d : ℕ} (T : ℝ≥0) (r : ℝ) :
    IsOpen (modulusWindowFailure (d := d) T r) := by
  have heq : modulusWindowFailure (d := d) T r =
      ⋃ u : Iic T, {w | r < dist (w u.1) (w 0)} := by
    ext w
    simp only [modulusWindowFailure, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩, fun ⟨u, h⟩ => ⟨u.1, u.2, h⟩⟩
  rw [heq]
  exact isOpen_iUnion fun u => isOpen_lt continuous_const
    ((ContinuousPath.continuous_eval u.1).dist (ContinuousPath.continuous_eval 0))

private theorem modulus_nearbyGridCube {d : ℕ} (m : ℤ) (R : ℕ+) (y : Vec d)
    (hy : y ∈ triadicCube d R) :
    ∃ z ∈ limitExitGrid d m R,
      y ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))) ∧
      ∀ p ∈ closure (openCube z ((3 : ℝ) ^ m)), dist p y ≤ (3 : ℝ) ^ m := by
  let s : ℝ := (3 : ℝ) ^ (m - 2)
  let z := triadicGridPoint s y
  have hs : 0 < s := by dsimp [s]; positivity
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hprev : (3 : ℝ) ^ (m - 1) = s * 3 := by
    change _ = (3 : ℝ) ^ (m - 2) * 3
    rw [← zpow_add_one₀ h3, show m - 2 + 1 = m - 1 by omega]
  have hscale : (3 : ℝ) ^ m = s * 9 := by
    change _ = (3 : ℝ) ^ (m - 2) * 9
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ h3,
      show m - 2 + 2 = m by omega]
  have hdist : dist y z < s := by
    rw [dist_eq_norm]
    exact norm_sub_triadicGridPoint_lt hs y
  refine ⟨z, ⟨triadicGridPoint_mem_triadicLattice s y, ?_⟩, ?_, ?_⟩
  · change y ∈ openCube 0 ((3 : ℝ) ^ R.val) at hy
    rw [← zpow_natCast, Classical.openCube_eq_supBall _ (by positivity),
      Metric.mem_ball, dist_zero_right] at hy
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
    have hpow : (3 : ℝ) ^ (R.val : ℤ) ≤ (3 : ℝ) ^ ((R.val : ℤ) + m.natAbs) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (norm_triadicGridPoint_le hs y).trans_lt
      (hy.trans_le (div_le_div_of_nonneg_right hpow (by norm_num)))
  · apply subset_closure
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, hprev]
    linarith only [hdist, hs]
  · intro p hp
    rw [Classical.closure_openCube_eq_supClosedBall _ (by positivity),
      Metric.mem_closedBall, hscale] at hp
    have htriangle := dist_triangle p z y
    rw [dist_comm z y] at htriangle
    rw [hscale]
    linarith only [htriangle, hp, hdist, hs]

/-- The gap condition gives the scale-dependent error in the last inequality
of `sections/08-limit.tex:216`. -/
theorem modulus_window_error_le {d : ℕ} {c : ℝ} (hc : 0 < c)
    {m : ℤ} {k : ℕ} (hk : isLimitGridGap d c m k) :
    ENNReal.ofReal (Real.exp (-(c / 2 * (3 : ℝ) ^ k))) ≤
      ENNReal.ofReal (Real.exp (-(4 * d * m.natAbs : ℝ))) := by
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have hmul := (div_le_iff₀ hc).mp hk.1.2
  linarith only [hmul]

/-- The window estimate of `sections/08-limit.tex:213–217`.
The time-zero law follows from the selected-law characterization. -/
theorem measure_modulusWindowFailure_le
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)) (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P cc)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A))
    (neg : Bool) (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L) :
    ∀ R : ℕ+, ∃ mR : ℕ+, ∀ (m : {m : ℤ // m ≠ 0}), m.1 ≤ -(mR.val : ℤ) →
      ∀ y ∈ (triadicCube d R : Set (Vec d)),
        (L y).toMeasure (modulusWindowFailure
            (2 * (modulusGridTime gamma c m.1 (k m)).toNNReal) ((3 : ℝ) ^ m.1)) ≤
          ENNReal.ofReal (Real.exp (-(c / 2 * (3 : ℝ) ^ (k m)))) := by
  intro R
  have hEx : j.1 ∈ omegaEx k A := by
    change j.1 ∈ selectionSymmetryHull gamma (cc ∩ omegaTight cc A ∩ omegaEx k A) at hj
    have h := mem_iInter.mp (mem_iInter.mp hj (0 : ℤ)) false
    change Shell.dilate gamma 0 j.1 ∈ (cc ∩ omegaTight cc A) ∩ omegaEx k A at h
    rw [Shell.dilate_zero] at h
    exact h.2
  obtain ⟨mR, hR⟩ := Limitexits.limitExits hd hg P c hc hc1 A hA k hk j hEx neg L hL R
  refine ⟨mR, ?_⟩
  intro m hm y hy
  let t := 2 * (modulusGridTime gamma c m.1 (k m)).toNNReal
  have htpos := modulusGridTime_pos (gamma := gamma) hc m.1 (k m)
  have ht : 0 < t := by dsimp [t]; positivity
  have htval : (t : ℝ) = 2 * modulusGridTime gamma c m.1 (k m) := by
    simp only [t, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ htpos.le]
  have hmabs : mR.val ≤ m.1.natAbs := by omega
  obtain ⟨z, hz, hyinner, hgeom⟩ := modulus_nearbyGridCube m.1 R y hy
  have hstart := (Markov.selectionCompactUniformStmt_holds hd hg P cc hcc c hc hc1 A hA k hk j hj neg L hL).1 y
  have hstartSet : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = y} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  have hstartAE := (mem_ae_iff_prob_eq_one hstartSet).mpr hstart
  calc
    _ ≤ (L y).toMeasure {w : ContinuousPath (Vec d) |
        ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure (openCube z ((3 : ℝ) ^ m.1))} := by
      apply measure_mono_ae
      filter_upwards [hstartAE] with w hw
      rintro ⟨u, hu, hdist⟩
      have hw0 : w 0 = y := hw
      exact ⟨u, hu, fun hmem => not_lt_of_ge (hgeom (w u) hmem) (hw0 ▸ hdist)⟩
    _ ≤ _ := by
      refine (hR m hmabs z hz y hyinner t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.exp_le_exp, htval, modulusGridTime_discount_mul_two]
      ring_nf
      exact le_rfl

end SpontaneousStochasticity.PathModulus
