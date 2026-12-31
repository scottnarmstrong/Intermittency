module

public import SpontaneousStochasticity.Reinsert.Close.LocalInputs
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section5.Support.SolutionScaling

/-! # The centered correction load extends to the closed parent cube -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The potentials chosen on two nested cubes give the same centered
load on the inside cube. This also supplies an extension continuous
on its closure when the outer cube contains the closure. -/
theorem reinsertion_first_load_closed_version {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hv : closure U ⊆ V) (hvol : (volume U).toReal ≠ 0)
    (u w : H1Function U) (u' w' : H1Function V)
    (hu : u.grad =ᵐ[volumeMeasureOn U] u'.grad) (hw : w.grad =ᵐ[volumeMeasureOn U] w'.grad)
    (huc : ContinuousOn u.toFun U) (hwc : ContinuousOn w.toFun U)
    (hu'c : ContinuousOn u'.toFun V) (hw'c : ContinuousOn w'.toFun V)
    (K B : CoeffField d)
    (hK : Continuous (blockColumnDivergence K)) (hB : Continuous (blockColumnDivergence B))
    (s : Bool) :
    let F := reinsertionFirstLoad U s K B u.toFun w.toFun
    let G := reinsertionFirstLoad U s K B u'.toFun w'.toFun
    Set.EqOn F G U ∧ ContinuousOn G (closure U) := by
  intro F G
  have hUV : U ⊆ V := subset_closure.trans hv
  have hu₀ := reinsertion_centered_values_eqOn hU u (u'.restrict hU.isOpen hUV) hu hvol
    huc (hu'c.mono hUV)
  have hw₀ := reinsertion_centered_values_eqOn hU w (w'.restrict hU.isOpen hUV) hw hvol
    hwc (hw'c.mono hUV)
  have hterm (H : CoeffField d) (v : H1Function V) (hc : ContinuousOn v.toFun V)
      (hH : Continuous (blockColumnDivergence H)) :
      ContinuousOn (reinsertionCenteredLoad U H v.toFun) (closure U) :=
    ((hc.mono hv).sub continuousOn_const).smul hH.continuousOn
  refine ⟨?_, ?_⟩
  · intro x hx
    have hu₁ : u x - volumeAverage U u.toFun = u' x - volumeAverage U u'.toFun := hu₀ hx
    have hw₁ : w x - volumeAverage U w.toFun = w' x - volumeAverage U w'.toFun := hw₀ hx
    cases s <;> simp only [F, G, reinsertionFirstLoad, Bool.false_eq_true, ite_false, ite_true,
      Pi.neg_apply, Pi.add_apply, reinsertionCenteredLoad, hu₁, hw₁]
  · have H := hterm K u' hu'c hK
    have H' := hterm B w' hw'c hB
    cases s
    · exact H.add H'
    · exact H.neg.add H'

/-- The closure-continuous load version preserves the weak equation
and both seminorms on the parent. -/
theorem reinsertion_closed_load_transfer {d : ℕ} (m j : ℤ) (z : Vec d) (σ β : ℝ)
    (A : CoeffField d) :
    let U := openCube z ((3 : ℝ) ^ j)
    ∀ (w : H1Function U) (F G : Vec d → Vec d),
    Set.EqOn F G U →
    IsDivFormWeakSolutionOn A U w F →
    IsDivFormWeakSolutionOn A U w G ∧
      reinsertionScaledLoadSeminorm m j z σ β F = reinsertionScaledLoadSeminorm m j z σ β G := by
  intro U w F G hFG hw
  have hU := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isOpen.measurableSet
  have he := (ae_restrict_mem (μ := volume) hU).mono fun _ hx => hFG hx
  refine ⟨(Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_ae he).1 hw, ?_⟩
  have hH : Set.EqOn (HilbertVec.ofVec ∘ F) (HilbertVec.ofVec ∘ G) U :=
    fun _ hx => congrArg HilbertVec.ofVec (hFG hx)
  rw [reinsertionScaledLoadSeminorm, reinsertionScaledLoadSeminorm, reinsertion_holder_congr hH,
    reinsertion_frac_load_eqOn z j hFG]

end SpontaneousStochasticity.Reinsert
