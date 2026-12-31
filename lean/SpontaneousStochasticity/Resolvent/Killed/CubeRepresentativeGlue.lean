module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryClosedCubeRepresentative

/-!
# Gluing local representatives on a closed cube

Local agreement is retained so that each patch can pass its quantitative
modulus to the closed-cube representative.

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/Regularity/Freezing/BoundaryClosedCubeRepresentative.lean`
-/

public section

namespace SpontaneousStochasticity.Resolvent

open MeasureTheory Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Topology

variable {d : ℕ}

/-- Glue continuous representatives that vanish on the part of the cube
boundary in their patch. Every compatible patch agrees with the result. -/
theorem killed_cube_representative_of_local (z : Vec d) (L : ℝ) (u : Vec d → ℝ)
    (hlocalAll : ∀ x : Vec d, MemAxisCubeClosure z L x →
      ∃ rho > 0, ∃ V : Vec d → ℝ,
        ContinuousOn V (euclideanBall x rho) ∧
        V =ᵐ[volume.restrict (euclideanBall x rho ∩ axisCube z L)] u ∧
        ∀ y ∈ euclideanBall x rho, MemAxisCubeClosure z L y →
          y ∉ axisCube z L → V y = 0) :
    ∃ Vfull : Vec d → ℝ,
      ContinuousOn Vfull {x | MemAxisCubeClosure z L x} ∧
      Vfull =ᵐ[volume.restrict (axisCube z L)] u ∧
      (∀ x : Vec d, MemAxisCubeClosure z L x → x ∉ axisCube z L → Vfull x = 0) ∧
      ∀ x : Vec d, MemAxisCubeClosure z L x → ∀ r : ℝ, 0 < r →
        ∀ V : Vec d → ℝ, ContinuousOn V (euclideanBall x r) →
        V =ᵐ[volume.restrict (euclideanBall x r ∩ axisCube z L)] u →
        (∀ y ∈ euclideanBall x r, MemAxisCubeClosure z L y → y ∉ axisCube z L → V y = 0) →
        Set.EqOn Vfull V ({y | MemAxisCubeClosure z L y} ∩ euclideanBall x r) := by
  classical
  set K : Set (Vec d) := {x | MemAxisCubeClosure z L x}
  -- glue the interior data
  have hlocalInterior : ∀ x ∈ axisCube z L, ∃ r > 0,
      euclideanBall x r ⊆ axisCube z L ∧
      ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall x r) ∧
        V =ᵐ[volume.restrict (euclideanBall x r)] u := by
    intro x hx
    obtain ⟨rho, hrho, V, hVcont, hVae, -⟩ :=
      hlocalAll x (axisCube_subset_closureSet z L hx)
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp (isOpen_axisCube z L) x hx
    have hmin : 0 < min rho s := lt_min hrho hs
    have hballrho : euclideanBall x (min rho s) ⊆ euclideanBall x rho := by
      intro y hy
      rcases eq_or_lt_of_le (min_le_left rho s) with heq | hlt
      · rw [← heq]
        exact hy
      · exact euclideanBall_subset_euclideanBall hmin.le hlt hy
    have hballQ : euclideanBall x (min rho s) ⊆ axisCube z L := by
      intro y hy
      have hd1 : dist y x < min rho s :=
        Homogenization.euclideanBall_subset_metricBall hmin hy
      exact hsub (show y ∈ Metric.ball x s from
        lt_of_lt_of_le hd1 (min_le_right rho s))
    refine ⟨min rho s, hmin, hballQ, V, hVcont.mono hballrho, ?_⟩
    refine ae_restrict_of_ae_restrict_of_subset ?_ hVae
    intro y hy
    exact ⟨hballrho hy, hballQ hy⟩
  obtain ⟨Vint, hVintCont, hVintAE⟩ :=
    exists_continuousOn_representative_of_local (isOpen_axisCube z L)
      u hlocalInterior
  set Vfull : Vec d → ℝ := fun x => if x ∈ axisCube z L then Vint x else 0 with hVfull
  have hVfullQ : ∀ x ∈ axisCube z L, Vfull x = Vint x := by
    intro x hx
    rw [hVfull]
    simp only [hx, ite_true]
  have hVfullZero : ∀ x : Vec d, x ∉ axisCube z L → Vfull x = 0 := by
    intro x hx
    rw [hVfull]
    simp only [hx, ite_false]
  -- the local representatives compute `Vfull` on the closed cube
  have hEqLocal : ∀ x : Vec d, MemAxisCubeClosure z L x → ∀ rho : ℝ, 0 < rho →
      ∀ V : Vec d → ℝ, ContinuousOn V (euclideanBall x rho) →
      V =ᵐ[volume.restrict (euclideanBall x rho ∩ axisCube z L)]
        u →
      (∀ y ∈ euclideanBall x rho, MemAxisCubeClosure z L y →
        y ∉ axisCube z L → V y = 0) →
      Set.EqOn Vfull V (K ∩ euclideanBall x rho) := by
    intro x _hx rho _hrho V hVcont hVae hVzero y hy
    by_cases hyQ : y ∈ axisCube z L
    · have hOopen : IsOpen (euclideanBall x rho ∩ axisCube z L) :=
        (isOpen_euclideanBall x rho).inter (isOpen_axisCube z L)
      have hae : Vint =ᵐ[volume.restrict (euclideanBall x rho ∩ axisCube z L)] V := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Set.inter_subset_right : euclideanBall x rho ∩ axisCube z L ⊆
              axisCube z L) hVintAE, hVae] with q hq1 hq2
        rw [hq1, hq2]
      have hEq := eqOn_of_continuousOn_of_ae_eq hOopen
        (hVintCont.mono Set.inter_subset_right)
        (hVcont.mono Set.inter_subset_left) hae
      rw [hVfullQ y hyQ]
      exact hEq ⟨hy.2, hyQ⟩
    · rw [hVfullZero y hyQ, hVzero y hy.2 hy.1 hyQ]
  refine ⟨Vfull, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨rho, hrho, V, hVcont, hVae, hVzero⟩ := hlocalAll x hx
    have hEqOn := hEqLocal x hx rho hrho V hVcont hVae hVzero
    have hVat : ContinuousWithinAt V K x :=
      (hVcont.continuousAt ((isOpen_euclideanBall x rho).mem_nhds
        (center_mem_euclideanBall x hrho))).continuousWithinAt
    refine hVat.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_euclideanBall x rho).mem_nhds
        (center_mem_euclideanBall x hrho)), self_mem_nhdsWithin] with y hy hyK
      exact hEqOn ⟨hyK, hy⟩
    · exact hEqOn ⟨hx, center_mem_euclideanBall x hrho⟩
  · filter_upwards [hVintAE, ae_restrict_mem (isOpen_axisCube z L).measurableSet]
      with y hy hyQ
    rw [hVfullQ y hyQ]
    exact hy
  · intro x _hx hxQ
    exact hVfullZero x hxQ

  · intro x hx r hr V hVc hVa hVz
    exact hEqLocal x hx r hr V hVc hVa hVz

end SpontaneousStochasticity.Resolvent
