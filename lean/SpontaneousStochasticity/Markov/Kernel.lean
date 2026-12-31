module

public import SpontaneousStochasticity.Markov.LimitMarkov
public import SpontaneousStochasticity.Frozen.Defs.PathTransition
import SpontaneousStochasticity.Markov.Stopping
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The conservative transition semigroup of the selected path family -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

private theorem markov_kernel_eval_joint {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q] :
    Measurable (fun p : ℝ≥0 × Vec d => Q.map (ContinuousPath.eval p.1) p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have he : Measurable (fun p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => p.2 p.1.1) :=
    (continuous_snd.eval continuous_fst.fst).measurable
  let G (p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d)) :=
    ((fun z : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => z.2 z.1.1) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) p
  have hG : Measurable G := measurable_const.indicator (he hB)
  convert hG.lintegral_kernel_prod_right' (κ := Q.prodMkLeft ℝ≥0) using 1
  funext p
  rw [Kernel.map_apply' _ (ContinuousPath.continuous_eval p.1).measurable _ hB]
  change (Q p.2) ((ContinuousPath.eval p.1) ⁻¹' B) =
    ∫⁻ w, G (p, w) ∂Q.prodMkLeft ℝ≥0 p
  rw [Kernel.prodMkLeft_apply]
  have htest (w : ContinuousPath (Vec d)) :
      G (p, w) = ((ContinuousPath.eval p.1) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) w := rfl
  simp only [htest, lintegral_indicator ((ContinuousPath.continuous_eval p.1).measurable hB),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]

private theorem markov_kernel_eval_zero {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q]
    (hstart : ∀ x, Q x {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
    Q.map (ContinuousPath.eval 0) = Kernel.id := by
  ext x : 1
  rw [Kernel.map_apply _ (ContinuousPath.continuous_eval 0).measurable, Kernel.id_apply]
  have hS : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  have he : ContinuousPath.eval 0 =ᵐ[Q x] fun _ => x :=
    (mem_ae_iff_prob_eq_one hS).mpr (hstart x)
  rw [Measure.map_congr he]
  simp

private theorem markov_kernel_eval_add {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) (t s : ℝ≥0)
    (hR : ∀ x, (Q x).map (ContinuousPath.shift t) =
      (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ Q x) :
    Q.map (ContinuousPath.eval (t + s)) =
      (Q.map (ContinuousPath.eval s)).comp (Q.map (ContinuousPath.eval t)) := by
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hs := (ContinuousPath.continuous_eval (alpha := Vec d) s).measurable
  have hts := (ContinuousPath.continuous_eval (alpha := Vec d) (t + s)).measurable
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  ext x B hB
  have h := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ.map (ContinuousPath.eval s) B)
    (hR x)
  rw [Measure.map_map hs hshift, Measure.map_comp _ _ hs] at h
  have hcomp : ContinuousPath.eval s ∘ ContinuousPath.shift t =
      ContinuousPath.eval (alpha := Vec d) (t + s) :=
    funext fun w => ContinuousPath.shift_apply t s w
  rw [hcomp] at h
  rw [Kernel.map_apply' _ hts _ hB, ← Measure.map_apply hts hB, h,
    Kernel.comp_apply' _ _ _ hB, Kernel.map_apply _ ht, lintegral_map]
  · rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    congr with w
    rw [Kernel.map_apply' _ hs _ hB, Kernel.map_apply' _ hs _ hB, Kernel.comap_apply]
  · exact (Q.map (ContinuousPath.eval s)).measurable_coe hB
  · exact ht

/-- The selected laws admit a conservative transition semigroup and satisfy
the strong Markov property on the finite part of each raw stopping time. -/
theorem selectedStrongMarkov {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    {L : Vec d → PathLaw d} (hfixed : isSelectedPathLaw hd hg j L)
    (hmove : selectedFromMovingStarts hd hg j L) (hT : viscousTightFromCompacts hd hg j) :
    ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K := by
  have hL := continuous_selected_of_moving hd hg hfixed hmove
  have hLm := measurable_selected_of_continuous hL
  let Q := selectedPathKernel L hLm
  have hstart := selectedPathLaw_starts hd hg hfixed
  have hR := selected_deterministic_restart hd hg hfixed hmove hT hLm
  let : ∀ t : ℝ≥0, IsMarkovKernel (Q.map (ContinuousPath.eval t)) :=
    fun t => Kernel.IsMarkovKernel.map Q (ContinuousPath.continuous_eval t).measurable
  let K : SubMarkovKernelSemigroup (Vec d) :=
    { kernel := fun t => Q.map (ContinuousPath.eval t)
      measurable_kernel := markov_kernel_eval_joint Q
      kernel_zero := markov_kernel_eval_zero Q hstart
      kernel_add := fun t s => markov_kernel_eval_add Q t s (fun x => by
        simpa only [Q, selectedPathKernel_apply, Measure.restrict_univ] using hR x t univ MeasurableSet.univ)
      isSubMarkovKernel := fun t x => by
        rw [Kernel.map_apply' _ (ContinuousPath.continuous_eval t).measurable x MeasurableSet.univ,
          preimage_univ, measure_univ] }
  refine ⟨K, hLm, ?_, hstart, ?_, ?_⟩
  · intro t x
    change Q.map (ContinuousPath.eval t) x univ = 1
    let : IsMarkovKernel (Q.map (ContinuousPath.eval t)) :=
      Kernel.IsMarkovKernel.map Q (ContinuousPath.continuous_eval t).measurable
    exact measure_univ
  · intro t x
    exact (Kernel.map_apply Q (ContinuousPath.continuous_eval t).measurable x).symm
  · intro x τ hτ A hA
    exact selected_restart_lt_top L hL hLm x (hR x) τ hτ A hA

/-- The transition of the definition agrees with the full-space marginal integral when the killing
set is the whole space. -/
theorem pathTransition_univ_eq_marginal {d : ℕ} (L : Vec d → PathLaw d)
    (t : ℝ≥0) (f : Vec d → ℝ) (x : Vec d)
    (hf : Integrable (fun w : ContinuousPath (Vec d) => f (w t))
      ((L x).toMeasure.restrict
        {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (⊤ : TopologicalSpace.Opens (Vec d)) w})) :
    pathTransition L ⊤ t f x hf = ∫ w, f (w t) ∂(L x).toMeasure := by
  unfold pathTransition
  have h : {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) <
      ContinuousPath.exitTime (⊤ : TopologicalSpace.Opens (Vec d)) w} = univ := by
    ext w
    simp [ContinuousPath.exitTime]
  rw [h, Measure.restrict_univ]

end SpontaneousStochasticity.Markov
