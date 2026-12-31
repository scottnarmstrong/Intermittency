module

public import SpontaneousStochasticity.Reinsert.Close.LocalInputs
public import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Spatial square integrability of the signed centered loads -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Interfaces.Blocksetup Algsuperdiff.Section3.Cutoff
open scoped ENNReal

private theorem reinsertion_load_term_l2 {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (H : CoeffField d)
    (hH : Continuous (blockColumnDivergence H)) (u : H1Function U) :
    MemLp (fun x => HilbertVec.ofVec (reinsertionCenteredLoad U H u.toFun x)) 2 (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  let J := fun x => HilbertVec.ofVec (blockColumnDivergence H x)
  have hc : Continuous J := (HilbertVec.ofVecL d).continuous.comp hH
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hJ : MemLp J ∞ (volume.restrict U) :=
    memLp_top_of_bound hc.aestronglyMeasurable C ((ae_restrict_mem hU.isOpen.measurableSet).mono
      fun x hx => hC x (subset_closure hx))
  have hu : MemLp (fun x => u x - volumeAverage U u.toFun) 2 (volume.restrict U) :=
    u.memL2.sub (memLp_const _)
  have he : (fun x => HilbertVec.ofVec (reinsertionCenteredLoad U H u.toFun x)) =
      (fun x => u x - volumeAverage U u.toFun) • J := by
    funext x
    exact (HilbertVec.ofVecL d).map_smul (u x - volumeAverage U u.toFun) (blockColumnDivergence H x)
  rw [he]
  exact MemLp.smul (p := 2) (q := ∞) (r := 2) hu hJ

/-- The spatial L² data in the radial application follow from the Sobolev
potential and the smooth finite shell increments, in both cube measures. -/
theorem reinsertion_first_load_spatial_l2 {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (ω : ShellSequence d) (m h h₀ : ℤ) (reverse : Bool) :
    let U := openCube z r
    ∀ (u v : H1Function U),
      let K : CoeffField d := finiteShellIncrement ω m (m + h₀)
      let B : CoeffField d := finiteShellIncrement ω (m + h₀) (m + h)
      let g := reinsertionFirstLoad U reverse K B u.toFun v.toFun
      MemVectorL2 U g ∧ MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) := by
  intro U u v K B g
  have hU := Resolvent.killed_openCube_domain z r
  have hK := reinsertion_load_term_l2 hU K (reinsertion_finite_band_divergence_continuous ω m (m + h₀)) u
  have hB := reinsertion_load_term_l2 hU B (reinsertion_finite_band_divergence_continuous ω (m + h₀) (m + h)) v
  have he : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (volume.restrict U) := by
    cases reverse
    · convert hK.add hB using 1
      funext x
      exact (HilbertVec.ofVecL d).map_add _ _
    · convert hK.neg.add hB using 1
      funext x
      exact ((HilbertVec.ofVecL d).map_add _ _).trans
        (congrArg (· + HilbertVec.ofVec (reinsertionCenteredLoad U B v.toFun x))
          ((HilbertVec.ofVecL d).map_neg _))
  refine ⟨?_, ?_⟩
  · have H := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' he
    have heq : (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap ∘
        (fun x => HilbertVec.ofVec (g x)) = g :=
      funext fun x => HilbertVec.toVec_ofVec (g x)
    rw [heq] at H
    exact H
  · rw [necas_cube_measure_eq_restrict z hr]
    exact he.smul_measure ENNReal.ofReal_ne_top

end SpontaneousStochasticity.Reinsert
