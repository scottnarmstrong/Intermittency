module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.Blocks.RetainedSums
import SpontaneousStochasticity.Depth.Sublevel
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import Algsuperdiff.Section5.Support.FieldSolutionMap
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationInterior

/-! # Applying the local depth bound to the realized signed coefficient -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set CutoffRegularity Holdercut
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open SpontaneousStochasticity.Classical
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {μ : ProbabilityMeasure (ShellSequence d)}

/-- The local depth controls the Hölder estimate on the actual cutoff,
for either sign and any continuous representative of the solution. -/
theorem perturb_local_depth_holder (hμ : ShellLaw d gamma cstar μ) (hγ : 0 < gamma)
    (ω : OmegaReg d gamma) (nu : {r : ℝ // 0 < r}) {α Creg : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ Creg)
    (j m : ℤ) (y : Vec d) (N : ℕ)
    (hN : localCutoffDepth hμ nu α Creg j m y ω.1 ≤ (N : ℕ∞)) (sign : Bool)
    {g : Vec d → Vec d} (hg : holdercutDataSeminorm (openCube y (3 ^ j)) g < ∞)
    {u : H1Function (openCube y (3 ^ j))}
    (hu : IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) +
      (if sign then (1 : ℝ) else -1) • Blocks.retainedShellSum m ∅ ∅ ω.1 x)
        (openCube y (3 ^ j)) u g)
    {v : Vec d → ℝ} (hvc : ContinuousOn v (openCube y (3 ^ (j - 1))))
    (hva : v =ᵐ[volume.restrict (openCube y (3 ^ (j - 1)))] u.toFun) :
    ∀ x ∈ openCube y (3 ^ (j - 1)), ∀ z ∈ openCube y (3 ^ (j - 1)),
      (3 : ℝ) ^ (α * (j : ℝ)) * |v x - v z| ≤
        Creg * (3 : ℝ) ^ ((1 - α) * (N : ℝ)) *
          holdercutEstimateDatum j y (effectiveDiffusivity μ hμ j nu) u.toFun g *
            euclideanDist x z ^ α := by
  classical
  let Q := openCube y ((3 : ℝ) ^ j)
  let V := openCube y ((3 : ℝ) ^ (j - 1))
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  obtain ⟨_, _, htest⟩ :=
    (Depth.localCutoffDepth_le_coe_iff hμ nu α Creg j m y ω.1 N hα.2 hC).mp hN
  have hQm : MeasurableSet Q := by
    change MeasurableSet (openCube y ((3 : ℝ) ^ j))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  let a (x : Vec d) := (nu : ℝ) • (1 : Mat d) +
    if hx : x ∈ Q then
      if sign then CoarseObservables.localCutoff Q m ω.1 ⟨x, subset_closure hx⟩
      else -CoarseObservables.localCutoff Q m ω.1 ⟨x, subset_closure hx⟩
    else 0
  have ha : IsDivFormWeakSolutionOn a Q u g := by
    apply Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff hQm _ hu
    intro x hx
    dsimp only [a]
    have he : CoarseObservables.localCutoff Q m ω.1 ⟨x, subset_closure hx⟩ =
        cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x :=
      CoarseObservables.localCutoff_eq_abk_cutoff Q m (Gauge.cutoffSampleOfOmegaReg hγ ω) _
    rw [dite_eq_left hx, Blocks.retainedShellSum_eq_abk_cutoff hγ ω, he]
    cases sign <;> simp
  obtain ⟨⟨w, hwa, hw⟩, _⟩ := htest sign g hg u ha
  have hp : 0 < (3 : ℝ) ^ (α * (j : ℝ)) := by positivity
  let B := Creg * (3 : ℝ) ^ ((1 - α) * (N : ℝ)) *
    holdercutEstimateDatum j y (effectiveDiffusivity μ hμ j nu) u.toFun g
  have hbound : EuclideanHolderBoundOn V α (B / (3 : ℝ) ^ (α * (j : ℝ))) w := by
    intro x hx z hz
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm |w x - w z|]
    exact hw x hx z hz
  have hV : IsOpen V := by
    change IsOpen (openCube y ((3 : ℝ) ^ (j - 1)))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  have hEq := eqOn_of_continuousOn_of_ae_eq hV
    (continuousOn_of_euclideanHolderBoundOn hα.1 hbound) hvc
    (hwa.trans hva.symm)
  intro x hx z hz
  rw [← hEq hx, ← hEq hz]
  exact hw x hx z hz

end SpontaneousStochasticity.Perturb
