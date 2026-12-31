module

public import LagrangianIntermittency.Frozen.Defs.startAverage
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
import LagrangianIntermittency.Paths.Measurable.Path
import SpontaneousStochasticity.Viscous.Killed.Cube
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The occupation weight `w` (`sections/08-two.tex:18`, `e.two.occupation`)

`w(x) = t⁻¹ 𝔼^x[∫_0^{t∧T(U)} 1_V(X_s) ds]` for a family of path laws `x ↦ 𝖯^x`: it lies in
`[0,1]`, it is Borel in `x`, and it is compared with the exit probabilities from sets `W`
contained in `V` (from below) or disjoint from `V` (from above).
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess SpontaneousStochasticity Homogenization Set
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The normalized occupation time `t⁻¹ 𝔼^x[∫_0^{t∧T(U)} 1_V(X_s) ds]` of the set `V` by the path
started at `x`, up to the time `t` and the exit from `U` (`e.two.occupation`). -/
@[expose] noncomputable def ljtwo_weight (L : Vec d → PathLaw d) (U V : Set (Vec d)) (t : ℝ≥0)
    (x : Vec d) : ℝ≥0∞ :=
  (t : ℝ≥0∞)⁻¹ * ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), V.indicator 1 (p s.toNNReal))
    ∂(L x).toMeasure

/-- The occupation time up to `t ∧ T(U)` is at most `t`. -/
private theorem ljtwo_occupation_le (U V : Set (Vec d)) (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
    ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), V.indicator 1 (p s.toNNReal) ≤ t := by
  have hT : stoppedTime U t p ≤ t := by
    unfold stoppedTime
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans (by simp)
  refine le_trans (lintegral_mono (g := fun _ ↦ 1) fun s ↦ ?_) ?_
  · exact indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le)
  rw [setLIntegral_one, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.2 hT

/-- `w ≤ 1`. -/
theorem ljtwo_weight_le_one (L : Vec d → PathLaw d) (U V : Set (Vec d)) (t : ℝ≥0) (x : Vec d) :
    ljtwo_weight L U V t x ≤ 1 := by
  have : IsProbabilityMeasure (L x).toMeasure := (L x).2
  refine (mul_le_mul_right ((lintegral_mono fun p ↦ ljtwo_occupation_le U V t p).trans_eq
    (by simp)) _).trans (ENNReal.inv_mul_le_one _)

/-- For `t ≠ 0`, `t w(x)` is the expected occupation time. -/
theorem ljtwo_mul_weight (L : Vec d → PathLaw d) (U V : Set (Vec d)) {t : ℝ≥0} (ht : t ≠ 0)
    (x : Vec d) :
    (t : ℝ≥0∞) * ljtwo_weight L U V t x =
      ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), V.indicator 1 (p s.toNNReal))
        ∂(L x).toMeasure := by
  rw [ljtwo_weight, ← mul_assoc, ENNReal.mul_inv_cancel (by simpa) ENNReal.coe_ne_top, one_mul]


/-- **Lower bound for `w`**: for an open `W` inside `U` and `V`, a path which stays in `W` longer
than `t₀ ≤ t` has spent at least the time `t₀` in `V`. -/
theorem ljtwo_exit_le_weight (L : Vec d → PathLaw d) {U V W : Set (Vec d)} (hW : IsOpen W)
    (hWU : W ⊆ U) (hWV : W ⊆ V) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (x : Vec d) :
    (t₀ : ℝ≥0∞) / t * (L x).toMeasure {p | (t₀ : ℝ≥0∞) < ContinuousPath.exitTime W p} ≤
      ljtwo_weight L U V t x := by
  rw [ljtwo_weight, ENNReal.div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_indicator_const
    (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime W hW))]
  refine lintegral_mono fun p ↦ indicator_apply_le' (fun (hp : (t₀ : ℝ≥0∞) < _) ↦ ?_)
    (fun _ ↦ zero_le)
  have hT : t₀ ≤ stoppedTime U t p := by
    rw [← ENNReal.coe_le_coe]
    unfold stoppedTime
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact le_min (ENNReal.coe_le_coe.2 ht)
      (hp.le.trans (ContinuousPath.exitTime_mono hWU p))
  have h1 : ∫⁻ _ in Ico (0 : ℝ) t₀, (1 : ℝ≥0∞) = t₀ := by
    rw [setLIntegral_one, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]
  rw [← h1]
  refine le_trans ?_ (lintegral_mono_set (Ico_subset_Ico_right (NNReal.coe_le_coe.2 hT)))
  refine setLIntegral_mono' measurableSet_Ico fun s hs ↦ ?_
  have hmem : p s.toNNReal ∈ V := hWV (ContinuousPath.mem_of_lt_exitTime W p _
    ((ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2)).trans hp))
  rw [indicator_of_mem hmem, Pi.one_apply]

/-- **Upper bound for `w`**: if `W` does not meet `V`, then `w(x)` is at most the probability to
leave `W` by the time `t`. -/
theorem ljtwo_weight_le_exit (L : Vec d → PathLaw d) (U : Set (Vec d)) {V W : Set (Vec d)}
    (hWV : Disjoint W V) (t : ℝ≥0) (x : Vec d) :
    ljtwo_weight L U V t x ≤ (L x).toMeasure {p | ContinuousPath.exitTime W p ≤ t} := by
  have key (p : ContinuousPath (Vec d)) :
      ∫⁻ s in Ico (0 : ℝ) (stoppedTime U t p), V.indicator 1 (p s.toNNReal) ≤
        {p : ContinuousPath (Vec d) | ContinuousPath.exitTime W p ≤ t}.indicator
          (fun _ ↦ (t : ℝ≥0∞)) p := by
    by_cases hp : ContinuousPath.exitTime W p ≤ t
    · rw [indicator_of_mem (show p ∈ {p : ContinuousPath (Vec d) |
        ContinuousPath.exitTime W p ≤ t} from hp)]
      exact ljtwo_occupation_le U V t p
    · refine le_of_eq_of_le (setLIntegral_eq_zero measurableSet_Ico fun s hs ↦ ?_) zero_le
      have hst : s.toNNReal < t := by
        refine ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2).trans_le ?_
        unfold stoppedTime
        exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans (by simp)
      have hmem : p s.toNNReal ∈ W := ContinuousPath.mem_of_lt_exitTime W p _
        ((ENNReal.coe_lt_coe.2 hst).trans (not_le.1 hp))
      exact indicator_of_notMem (disjoint_left.1 hWV hmem) _
  refine (mul_le_mul_right ((lintegral_mono key).trans (lintegral_indicator_const_le _ _)) _).trans
    ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

end LagrangianIntermittency.PathMoments
