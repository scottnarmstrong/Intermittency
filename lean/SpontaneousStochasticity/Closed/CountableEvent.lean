module

public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Closed.DyadicTails
import SpontaneousStochasticity.Closed.Oscillation
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable closed-cube convergence events

Summability on dyadic intervals gives convergence at a regular sample.
A countable family of such tests can use one full-measure event.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Interfaces.Closed
open MeasureTheory Resolvent Set
open scoped ENNReal Topology

/-- Summable dyadic oscillations for an iterate give its closed-cube limit. -/
theorem closedCube_limit_of_dyadic_oscillation {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (adjoint : Bool) (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let j' := if adjoint then killedNegateSample j else j
    let U (nu : Ioi (0 : ℝ)) := killedIteratedResolventRep hd hg j' z hr nu lam f tail
    (∑' n : ℕ, ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
      ⨆ (_ : (mu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n)),
      ⨆ (_ : (nu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n)),
      ⨆ x, ENNReal.ofReal |U mu x - U nu x|) ≠ ⊤ →
    ∃! u, isClosedCubeIterateLimit hd hg j adjoint z hr lam f tail u := by
  intro j' U hs
  let hQ := killed_openCube_domain z r
  let : CompactSpace (closure (openCube z r)) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let s (n : ℕ) := ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
    ⨆ (_ : (mu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n)),
    ⨆ (_ : (nu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n)),
    ⨆ x, ENNReal.ofReal |U mu x - U nu x|
  obtain ⟨u, hu⟩ := closed_tendsto_of_dyadic_oscillation U s hs (by
    intro n mu nu hmu hnu
    rw [ContinuousMap.edist_eq_iSup]
    apply iSup_le
    intro x
    rw [edist_dist, Real.dist_eq]
    exact le_iSup_of_le mu (le_iSup_of_le nu (le_iSup_of_le hmu
      (le_iSup_of_le hnu (le_iSup (fun y => ENNReal.ofReal |U mu y - U nu y|) x)))))
  let L := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have : L.NeBot := by
    apply comap_neBot
    intro t ht
    obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem
      (inter_mem ht (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))
    exact ⟨⟨x, hx⟩, hxt⟩
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => tendsto_nhds_unique hv.1 hu⟩
  intro x hx
  have he (nu : Ioi (0 : ℝ)) : U nu x = 0 :=
    (killedIteratedResolventRep_spec hd hg j' z hr nu lam f tail).1 x hx
  exact tendsto_nhds_unique
    ((continuous_eval_const x).tendsto u |>.comp hu)
    (tendsto_const_nhds.congr (fun nu => (he nu).symm))

/-- Countably many tests whose expected dyadic oscillations have summable
bounds have one measurable summability event inside the regularity event. -/
theorem closedCube_countableSummabilityEvent {d : ℕ} {gamma : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hreg : P.toMeasure (OmegaReg d gamma) = 1)
    {I : Type*} [Countable I] (s : I → ℕ → ShellSequence d → ℝ≥0∞)
    (hm : ∀ i n, Measurable (s i n))
    (hfin : ∀ i, ∑' n, ∫⁻ j, s i n j ∂P.toMeasure ≠ ⊤) :
    ∃ E, MeasurableSet E ∧ P.toMeasure E = 1 ∧ E ⊆ OmegaReg d gamma ∧
      ∀ j ∈ E, ∀ i, ∑' n, s i n j ≠ ⊤ := by
  choose D hDm hDp hDs using (fun i =>
    closed_dyadicSummabilityEvent P.toMeasure (s i) (hm i) (hfin i))
  let E := OmegaReg d gamma ∩ ⋂ i, D i
  have hEm : MeasurableSet E :=
    (Model.omegaReg_measurableSet gamma).inter (MeasurableSet.iInter hDm)
  have haereg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (ae_iff_measure_eq (Model.omegaReg_measurableSet gamma).nullMeasurableSet).mpr
      (hreg.trans (measure_univ (μ := P.toMeasure)).symm)
  have haeD : ∀ᵐ j ∂P.toMeasure, ∀ i, j ∈ D i :=
    ae_all_iff.mpr fun i => (ae_iff_measure_eq (hDm i).nullMeasurableSet).mpr
      ((hDp i).trans (measure_univ (μ := P.toMeasure)).symm)
  have hae : ∀ᵐ j ∂P.toMeasure, j ∈ E := by
    filter_upwards [haereg, haeD] with j hj hDj
    exact ⟨hj, mem_iInter.mpr hDj⟩
  exact ⟨E, hEm, ((ae_iff_measure_eq hEm.nullMeasurableSet).mp hae).trans measure_univ,
    inter_subset_left, fun j hj i => hDs i j (mem_iInter.mp hj.2 i)⟩

end SpontaneousStochasticity.Closed
