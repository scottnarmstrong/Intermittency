module

public import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Invariance.InviscidMeasure
import SpontaneousStochasticity.Invariance.InviscidRestart
import SpontaneousStochasticity.Invariance.ViscousL2
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Markov.CompactUniform
import SpontaneousStochasticity.Markov.LimitMarkov
import SpontaneousStochasticity.Markov.Stopping
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The whole-space L² semigroup on the supplied inviscid locus -/

public section

namespace SpontaneousStochasticity.Invariance

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open LimitSelection Viscous
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem diss_measurable_endpoint_kernel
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
  rw [Kernel.map_apply' _ (ContinuousPath.continuous_eval p.1).measurable _ hB, Kernel.prodMkLeft_apply]
  exact (lintegral_indicator_one ((ContinuousPath.continuous_eval p.1).measurable hB)).symm

private theorem diss_endpoint_kernel_zero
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
  rw [Measure.map_const, measure_univ, one_smul]

private theorem diss_endpoint_kernel_add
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

private theorem diss_inviscid_strongMarkov (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (L j) K := by
  obtain ⟨hc, htest⟩ := diss_inviscid_deterministic_restart hd hg hL j
  have hm := Markov.measurable_selected_of_continuous hc
  have hweak := isSelectedPathLaw_of_isInviscidLimitFamily hd hg
    (livePathLawFor_isViscousPathFamily hd hg) hL j
  have hstart := Markov.selectedPathLaw_starts hd hg hweak
  let Q := Markov.selectedPathKernel (L j) hm
  have hR (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
      (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) :
      ((Q x).restrict B).map (ContinuousPath.shift t) =
        (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ
          ((Q x).restrict B) := by
    apply Markov.restart_of_stoppedPath_tests Q x t _ B hB
    intro Xi F
    have hS : Measurable[ContinuousPath.canonicalFiltration t]
        (ContinuousPath.stoppedPath (alpha := Vec d) t) :=
      Measurable.of_comap_le (Markov.markov_stoppedPath_comap t).le
    exact htest t x
      (Xi.compContinuous ⟨ContinuousPath.stoppedPath t, ContinuousPath.continuous_stoppedPath_operator t⟩)
      F (Xi.continuous.measurable.comp hS)
  let : ∀ t : ℝ≥0, IsMarkovKernel (Q.map (ContinuousPath.eval t)) :=
    fun t => Kernel.IsMarkovKernel.map Q (ContinuousPath.continuous_eval t).measurable
  let K : SubMarkovKernelSemigroup (Vec d) :=
    { kernel := fun t => Q.map (ContinuousPath.eval t)
      measurable_kernel := diss_measurable_endpoint_kernel Q
      kernel_zero := diss_endpoint_kernel_zero Q hstart
      kernel_add := fun t s => diss_endpoint_kernel_add Q t s (fun x => by
        simpa only [Measure.restrict_univ] using hR x t univ MeasurableSet.univ)
      isSubMarkovKernel := fun t x => le_of_eq (measure_univ (μ := Q.map (ContinuousPath.eval t) x)) }
  refine ⟨K, hm, fun t x => measure_univ (μ := Q.map (ContinuousPath.eval t) x), hstart, ?_, ?_⟩
  · intro t x
    exact (Kernel.map_apply Q (ContinuousPath.continuous_eval t).measurable x).symm
  · intro x τ hτ B hB
    exact Markov.selected_restart_lt_top (L j) hc hm x (hR x) τ hτ B hB

private theorem diss_subinvariant_of_path_invariance {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hK : IsStrongMarkovPathFamily L K)
    (hI : Interfaces.Invariance.hasDissipationLebesgueInvariance L) :
    K.IsSubInvariant (volume : Measure (Vec d)) := by
  intro t
  apply le_of_eq
  ext B hB
  let f : Vec d → ℝ≥0∞ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  change (volume : Measure (Vec d)).bind (K t) B = volume B
  rw [Measure.bind_apply hB (K t).aemeasurable]
  have he (x : Vec d) : (∫⁻ w, f (w t) ∂(L x).toMeasure) = K t x B := by
    calc
      (∫⁻ w, f (w t) ∂(L x).toMeasure) =
          ∫⁻ y, f y ∂((L x).toMeasure.map (ContinuousPath.eval t)) :=
        (lintegral_map hf (ContinuousPath.continuous_eval t).measurable).symm
      _ = K t x B := by rw [hK.2.2.2.1 t x]; exact lintegral_indicator_one hB
  exact (lintegral_congr fun x => (he x).symm).trans
    ((hI t f hf).trans (lintegral_indicator_one hB))

/-- The semigroups of sections/02-ideas.tex:352 and sections/11-dissipation.tex:32–37.
The Markov and duality steps are proved on the supplied locus by taking viscous limits. -/
theorem ideasCurrentsSemigroupsStmt_cond : Interfaces.Invariance.ideasCurrentsSemigroupsStmt := by
  intro d hd gamma hg viscous
  refine ⟨diss_viscous_whole_space_semigroup hd hg, ?_⟩
  intro P A hreg L hL j
  obtain ⟨K, hK⟩ := diss_inviscid_strongMarkov hd hg hL j
  have hI := (dissInvarianceStmt_cond d hd gamma hg).2 P A hreg L hL j
  exact diss_whole_space_path_semigroup_of_subinvariant (K := K) hK
    (diss_subinvariant_of_path_invariance hK hI)

/-- Borel invariance and strong L² continuity in sections/11-dissipation.tex:32–37. -/
theorem dissInvarianceIiStmt_cond : Interfaces.Invariance.dissInvarianceIiStmt :=
  ⟨dissInvarianceStmt_cond, ideasCurrentsSemigroupsStmt_cond⟩

end SpontaneousStochasticity.Invariance
