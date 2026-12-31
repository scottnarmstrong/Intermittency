module

public import SpontaneousStochasticity.Chain.Step
public import Mathlib.Data.List.Chain
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The probability that all steps of a directed chain succeed -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MarkovProcess MeasureTheory
open Localexit
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem chain_isOpen_unitCube (y : Vec d) : IsOpen (openCube y 1) := by
  rw [Classical.openCube_eq_supBall y (by norm_num : (0 : ℝ) < 1)]
  exact Metric.isOpen_ball

/-- Success at every listed center, obtained by restarting at each step's
truncated first visit. The list records the successive target centers. -/
@[expose] noncomputable def chainSuccess (a b : ℝ≥0) (y : Vec d) (ys : List (Vec d)) :
    Set (ContinuousPath (Vec d)) :=
  match ys with
  | [] => Set.univ
  | z :: zs =>
    goodCubeWindowEvent a b (openCube y 1) (goodCubeBall z) ∩
      (fun w => w.shift ((chainStepStop a b (goodCubeBall z) w).untopD 0)) ⁻¹'
        chainSuccess a b z zs

theorem measurableSet_chainSuccess (a b : ℝ≥0) (y : Vec d) (ys : List (Vec d)) :
    MeasurableSet (chainSuccess a b y ys) := by
  induction ys generalizing y with
  | nil => exact MeasurableSet.univ
  | cons z zs ih =>
    have hF := isClosed_goodCubeBall z
    have hU := chain_isOpen_unitCube y
    exact (measurableSet_goodCubeWindowEvent a b hU hF).inter ((ih z).preimage
      (ContinuousPath.measurable_shift_untopD_stoppingTime _ (chainStepStop_isStoppingTime a b hF)))

/-- Under the strong Markov property, each good cube multiplies the all-success
lower bound by (p₀), with the first start anywhere in the initial ball. -/
theorem chainSuccess_measure {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hL : IsStrongMarkovPathFamily L K) (D delta₁ delta₂ p₀ : ℝ) (e y : Vec d)
    (ys : List (Vec d))
    (hys : List.IsChain (fun u v =>
      IsGoodCube L D u e delta₁ delta₂ p₀ ∧
        v - u ∈ ({0, (1 / 8 : ℝ) • e} : Set (Vec d))) (y :: ys))
    (x : Vec d) (hx : x ∈ goodCubeBall y) :
    (ENNReal.ofReal p₀) ^ ys.length ≤ (L x).toMeasure
      (chainSuccess (Real.toNNReal (delta₁ / D)) (Real.toNNReal (delta₂ / D)) y ys) := by
  let a := Real.toNNReal (delta₁ / D)
  let b := Real.toNNReal (delta₂ / D)
  induction ys generalizing y x with
  | nil => simp only [List.length_nil, pow_zero, chainSuccess, measure_univ, le_refl]
  | cons z zs ih =>
    obtain ⟨⟨hg, hdir⟩, htail⟩ := List.isChain_cons_cons.mp hys
    let U := openCube y 1
    let F := goodCubeBall z
    let E := goodCubeWindowEvent a b U F
    have hF := isClosed_goodCubeBall z
    have hU := chain_isOpen_unitCube y
    let t := fun w => (chainStepStop a b F w).untopD 0
    have hE : MeasurableSet E := measurableSet_goodCubeWindowEvent a b hU hF
    have h₁ : ENNReal.ofReal p₀ ≤ (L x).toMeasure E := by
      have h := hg x hx (z - y) hdir
      simpa only [add_sub_cancel, add_comm y z] using h
    have h₂ : (ENNReal.ofReal p₀) ^ zs.length * (L x).toMeasure E ≤
        ∫⁻ w in E, (L (w (t w))).toMeasure (chainSuccess a b z zs) ∂(L x).toMeasure := by
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      refine (ae_restrict_iff' hE).mpr (Filter.Eventually.of_forall fun w hw => ?_)
      exact ih z htail (w (t w)) (chainStepStop_success hF hw).2.2.1
    change (ENNReal.ofReal p₀) ^ (zs.length + 1) ≤
      (L x).toMeasure (E ∩ (fun w => w.shift (t w)) ⁻¹' chainSuccess a b z zs)
    rw [chainStep_restart hL x a b hU hF (measurableSet_chainSuccess a b z zs), pow_succ]
    refine le_trans ?_ h₂
    gcongr

/-- The portion before a continuation consists of successful steps, with
total duration between the sum of the lower and upper window lengths. -/
theorem chainSuccess_append_duration (a b : ℝ≥0) (y : Vec d) (ys zs : List (Vec d))
    {w : ContinuousPath (Vec d)} (hw : w ∈ chainSuccess a b y (ys ++ zs)) :
    ∃ t : ℝ≥0, (ys.length : ℝ≥0) * a ≤ t ∧ t ≤ (ys.length : ℝ≥0) * b ∧
      w.shift t ∈ chainSuccess a b ((y :: ys).getLast (by simp)) zs := by
  induction ys generalizing y w with
  | nil => exact ⟨0, by simp, by simp, by simpa only [List.nil_append, List.getLast_singleton,
      ContinuousPath.shift_zero] using hw⟩
  | cons z ys ih =>
    obtain ⟨hs, hc⟩ := hw
    let t := (chainStepStop a b (goodCubeBall z) w).untopD 0
    have hstep := chainStepStop_success (isClosed_goodCubeBall z) hs
    obtain ⟨s, ha, hb, hs'⟩ := ih z hc
    refine ⟨t + s, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simpa only [add_comm] using add_le_add ha hstep.1
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simpa only [add_comm] using add_le_add hb hstep.2.1
    · rwa [← ContinuousPath.shift_add]

/-- Successful consecutive returns keep the whole path in the final cube
for at least the sum of their lower window lengths. -/
theorem chainSuccess_replicate_stays (a b : ℝ≥0) (z : Vec d) (k : ℕ)
    {w : ContinuousPath (Vec d)} (hw : w ∈ chainSuccess a b z (List.replicate k z)) :
    ∀ t < (k : ℝ≥0) * a, w t ∈ openCube z 1 := by
  induction k generalizing w with
  | zero =>
    intro t ht
    exact (not_lt_zero (by simpa only [Nat.cast_zero, zero_mul] using ht)).elim
  | succ k ih =>
    intro t ht
    obtain ⟨hs, hc⟩ := hw
    let r := (chainStepStop a b (goodCubeBall z) w).untopD 0
    have hstep := chainStepStop_success (isClosed_goodCubeBall z) hs
    by_cases htr : t ≤ r
    · exact hstep.2.2.2 t htr
    · have hrt : r ≤ t := (lt_of_not_ge htr).le
      have hrest : t - r < (k : ℝ≥0) * a := by
        have htl : t < r + (k : ℝ≥0) * a := by
          refine ht.trans_le ?_
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          simpa only [add_comm] using add_le_add hstep.1 (le_refl ((k : ℝ≥0) * a))
        exact (tsub_lt_iff_left hrt).2 (by simpa only [add_comm] using htl)
      have := ih hc (t - r) hrest
      change w (r + (t - r)) ∈ openCube z 1 at this
      rwa [add_tsub_cancel_of_le hrt] at this

end SpontaneousStochasticity.Chain
