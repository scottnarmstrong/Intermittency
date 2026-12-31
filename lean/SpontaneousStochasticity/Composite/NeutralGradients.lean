module

public import SpontaneousStochasticity.Composite.BlockClass
public import SpontaneousStochasticity.Grad.StationaryGradients
public import Algsuperdiff.Section3.Cutoff.Finite

/-! # The neutral coefficient and its gradients use only the retained shells -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory ProbabilityTheory SpontaneousStochasticity.Grad

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem composite_lower_increment_measurable (m h₀ : ℤ) :
    @Measurable (ShellSequence d) (Vec d → Mat d)
      (shellIndexSigma (Set.Ioc m (m + h₀))) MeasurableSpace.pi
      (fun j x => finiteShellIncrement j m (m + h₀) x) := by
  let : MeasurableSpace (ShellSequence d) := shellIndexSigma (Set.Ioc m (m + h₀))
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  apply Measurable.of_eval
  intro x
  simp only [finiteShellIncrement_apply]
  apply Finset.measurable_sum
  intro k hk
  exact (ShellField.measurable_eval x).comp (measurable_shellCoordinate_shellIndexSigma
    (show k ∈ Set.Ioc m (m + h₀) from Finset.mem_Ioc.mp hk))

/-- The neutral coefficient has the prescribed range. Both stationary
gradient fluctuations admit representatives measurable with respect to the
retained shells. Adding the deterministic slope gives the corresponding
gradient representatives. The coefficient and the pair are jointly
independent of the lower block. -/
theorem composite_neutralBlock_stationary_gradients (hP : ShellLaw d gamma cstar P)
    (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    let I : Set ℤ := {k | k ≤ m ∨ m + h₀ < k ∧ k ≤ m + h}
    let κ := fun (j : ShellSequence d) (x : Vec d) =>
      Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ j x
    let a := fun ω => ν.1 • (1 : Mat d) + κ ω 0
    Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) ∧
    @Measurable (ShellSequence d) (Vec d → Mat d) (shellIndexSigma I) MeasurableSpace.pi κ ∧
      ∃ F Ft : ShellGradientL2 P,
        IsShellStationaryGradient P a e F ∧
        IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft ∧
        @AEStronglyMeasurable _ _ _ (shellIndexSigma I) _ (F : ShellSequence d → HilbertVec d)
          P.toMeasure ∧
        @AEStronglyMeasurable _ _ _ (shellIndexSigma I) _ (Ft : ShellSequence d → HilbertVec d)
          P.toMeasure ∧
        @IndepFun (ShellSequence d) ((Vec d → Mat d) × HilbertVec d × HilbertVec d)
          (Vec d → Mat d) _ (@Prod.instMeasurableSpace _ _ MeasurableSpace.pi _) MeasurableSpace.pi
          (fun ω => (κ ω, HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + Ft ω))
          (fun (ω : ShellSequence d) (x : Vec d) => finiteShellIncrement ω m (m + h₀) x)
          P.toMeasure := by
  intro I κ a
  let G : {G : MeasurableSpace (ShellSequence d) // G ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  have hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) :=
    composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
  have hm := composite_neutralBlock_measurable (d := d) m h h₀ hh₀ hh
  have hm0 : @Measurable _ _ G.1 _ (fun ω => κ ω 0) := (measurable_pi_apply 0).comp hm
  obtain ⟨hshift, hind⟩ := retained_block_sigma hP m h h₀
  obtain ⟨F, hF, _, hFm, _, _⟩ :=
    existsUnique_shell_stationary_gradient hP G hshift hκ hm0 ν.1 ν.2 e
  obtain ⟨Ft, hFt, _, hFtm, _, _⟩ :=
    existsUnique_shell_adjoint_stationary_gradient hP G hshift hκ hm0 ν.1 ν.2 e
  refine ⟨hκ, hm, F, Ft, hF, hFt, hFm, hFtm, ?_⟩
  let g := hFm.mk F
  let gt := hFtm.mk Ft
  let V := fun ω => (κ ω, HilbertVec.ofVec e + g ω, HilbertVec.ofVec e + gt ω)
  have hg : @Measurable _ _ (shellIndexSigma I) _
      (fun ω => HilbertVec.ofVec e + g ω) := measurable_const.add hFm.measurable_mk
  have hgt : @Measurable _ _ (shellIndexSigma I) _
      (fun ω => HilbertVec.ofVec e + gt ω) := measurable_const.add hFtm.measurable_mk
  let : MeasurableSpace (Vec d → Mat d) := MeasurableSpace.pi
  have hV : @Measurable _ _ (shellIndexSigma I) _ V :=
    hm.prodMk (hg.prodMk hgt)
  have hl := composite_lower_increment_measurable (d := d) m h₀
  have hhV : IndepFun V (fun ω x => finiteShellIncrement ω m (m + h₀) x) P.toMeasure :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hV.comap_le) hl.comap_le)
  apply hhV.congr _ Filter.EventuallyEq.rfl
  filter_upwards [hFm.ae_eq_mk, hFtm.ae_eq_mk] with ω hω hωt
  change (κ ω, HilbertVec.ofVec e + g ω, HilbertVec.ofVec e + gt ω) = _
  dsimp only [g, gt]
  rw [← hω, ← hωt]

end SpontaneousStochasticity.Composite
