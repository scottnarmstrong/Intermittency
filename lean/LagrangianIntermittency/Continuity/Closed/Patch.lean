module

public import SpontaneousStochasticity.Resolvent.Killed.CubeHolder
import AnomalousScaling.Exports.LagrangianP2Reg
import SpontaneousStochasticity.Resolvent.Killed.CubeRepresentativeGlue
import SpontaneousStochasticity.Resolvent.Killed.VectorBoundaryEstimate

/-!
# Continuity up to the boundary of the killed cube problem for a continuous skew field

Adapted from the SpontaneousStochasticity library: Resolvent/Killed/CubeHolder.lean (`killed_cube_holder`) and
Resolvent/Killed/CubePatchGeometry.lean (`killed_exists_holder_patch_radius`), with the θ-Hölder bound on the
skew field `k` replaced by continuity on the closed cube. The Hölder bound was used only to choose, at each
point of the closed cube, a radius with face clearance and small contrast `‖k y - k x‖ ≤ m δ`; plain
continuity at the point gives such a radius. The translation cover and the global Hölder seminorm of the
original are dropped (we need continuity only).
-/

public section

namespace LagrangianIntermittency.Continuity

open Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open SpontaneousStochasticity.Resolvent

variable {d : ℕ}

/-- At a point `x` of the closed axis cube, a continuous field `k` has a radius with face clearance
on which its operator distance to `k x` is at most `ε`. -/
theorem licont_patch_radius [NeZero d] (z : Vec d) {L : ℝ} (hL : 0 < L) {k : CoeffField d}
    (hk : ContinuousOn k {y | MemAxisCubeClosure z L y}) {ε : ℝ} (hε : 0 < ε) {x : Vec d}
    (hx : MemAxisCubeClosure z L x) :
    ∃ R > 0, AxisCubeFaceClearance z L R x ∧ ∀ y ∈ euclideanBall x R,
      MemAxisCubeClosure z L y → ‖matrixToHilbertOperator (k y - k x)‖ ≤ ε := by
  have hconst : ContinuousOn (fun _ : Vec d => (1 : Mat d) - (1 : ℝ) • (1 : Mat d))
      {y | MemAxisCubeClosure z L y} := continuousOn_const
  obtain ⟨r, hr, hclear, -⟩ := exists_boundary_freezing_radius z hL (by norm_num : (0 : ℝ) < 1)
    hconst hx hε
  have hdist : ContinuousOn (fun y => ‖matrixToHilbertOperator (k y - k x)‖)
      {y | MemAxisCubeClosure z L y} :=
    (matrixToHilbertOperator.continuous.comp (continuous_id.sub continuous_const)).norm.comp_continuousOn hk
  obtain ⟨s, hs, hsb⟩ := Metric.continuousWithinAt_iff.1 (hdist x hx) ε hε
  refine ⟨min r s, lt_min hr hs, ⟨fun i hi => (min_le_left r s).trans (hclear.1 i hi),
    fun i hi => (min_le_left r s).trans (hclear.2 i hi)⟩, fun y hy hyc => ?_⟩
  have := hsb hyc ((euclideanBall_subset_metricBall (lt_min hr hs) hy).trans_le (min_le_right r s))
  rw [Real.dist_eq, sub_self, map_zero, norm_zero, sub_zero] at this
  exact (le_abs_self _).trans this.le

private theorem licont_measurableSet_closedCube (z : Vec d) (L : ℝ) :
    MeasurableSet {y | MemAxisCubeClosure z L y} := by
  have : {y | MemAxisCubeClosure z L y} = Set.pi Set.univ fun i => Set.Icc (z i) (z i + L) := by
    ext y
    simp only [MemAxisCubeClosure, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const]
  rw [this]
  exact (isClosed_set_pi fun _ _ => isClosed_Icc).measurableSet

/-- **Continuity up to the boundary (as `killed_cube_holder` in SS).** If `k` is skew and continuous on the
closed axis cube, and `u ∈ H¹₀(axisCube z L)` solves `-∇·(ν + k)∇u = g + ∇·G` with bounded loads `g`, `G`,
then `u` has a representative continuous on the closed cube and vanishing on its boundary. -/
theorem licont_killed_cube_continuous [NeZero d] (hd : 2 ≤ d) {L ν : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (z : Vec d) {k : CoeffField d} (hkc : ContinuousOn k {y | MemAxisCubeClosure z L y})
    (hk : ∀ y, MemAxisCubeClosure z L y → matTranspose (k y) = -k y)
    {g : Vec d → ℝ} {G : Vec d → Vec d}
    (hg : MemScalarLInfOn (axisCube z L) g) (hG : MemLp G ⊤ (volume.restrict (axisCube z L)))
    (u : H10Function (axisCube z L))
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => ν • (1 : Mat d) + k y)
      (axisCube z L) u.toH1Function g G) :
    ∃ V : Vec d → ℝ, ContinuousOn V {y | MemAxisCubeClosure z L y} ∧
      V =ᵐ[volume.restrict (axisCube z L)] u.toH1Function.toFun ∧
      ∀ y, MemAxisCubeClosure z L y → y ∉ axisCube z L → V y = 0 := by
  classical
  let Q := axisCube z L
  obtain ⟨b, hbm, hbc, hbs, hbk⟩ :=
    killed_continuous_coeff_extension (licont_measurableSet_closedCube z L) hkc hk
  have hu' : IsMatrixDivFormWeakSolutionZerothOrderOn (fun y => ν • (1 : Mat d) + b y)
      Q u.toH1Function g G := by
    intro φ
    refine (setIntegral_congr_fun (isOpen_axisCube z L).measurableSet fun y hy => ?_).trans (hu φ)
    simp only [hbk (axisCube_subset_closureSet z L hy)]
  have hGh : MemLp (hilbertifyVecField G) ⊤ (volume.restrict Q) := (HilbertVec.ofVecL d).comp_memLp' hG
  have hgM := ae_le_lpNorm_exponent_top (μ := volume.restrict Q) hg
  have hGN : ∀ᵐ y ∂volume.restrict Q,
      euclideanNorm (G y) ≤ lpNorm (hilbertifyVecField G) ⊤ (volume.restrict Q) := by
    simpa only [hilbertifyVecField, euclideanNorm_eq_norm_ofVec] using ae_le_lpNorm_exponent_top hGh
  have hpatchAll (y : Vec d) (hy : MemAxisCubeClosure z L y) :
      ∃ s > 0, ∃ V : Vec d → ℝ, ContinuousOn V (euclideanBall y s) ∧
        V =ᵐ[volume.restrict (euclideanBall y s ∩ Q)] u.toH1Function.toFun ∧
        ∀ w ∈ euclideanBall y s, MemAxisCubeClosure z L w → w ∉ Q → V w = 0 := by
    obtain ⟨R, hR, hclear, hcon⟩ := licont_patch_radius z hL hkc
      (mul_pos hν (by dsimp [smallContrastThreshold]; positivity) :
        0 < ν * smallContrastThreshold d (1 / 2)) hy
    obtain ⟨C, hC, hloc⟩ := killed_boundary_local_vector_estimate hd hν hR
    have hfreeze : ∀ w ∈ euclideanBall y R, MemAxisCubeClosure z L w →
        ‖matrixToHilbertOperator (b w - b y)‖ ≤ ν * smallContrastThreshold d (1 / 2) := by
      intro w hw hwc
      rw [hbk hwc, hbk hy]
      exact hcon w hw hwc
    obtain ⟨V, hVc, hVa, hVz, -⟩ := hloc z hL y hclear le_rfl
      (lpNorm_nonneg (f := g)) (lpNorm_nonneg (f := hilbertifyVecField G)) hbs hbm hbc hfreeze hg hG hgM hGN u hu'
    exact ⟨R / 2, half_pos hR, V, hVc, hVa, hVz⟩
  obtain ⟨V, hVc, hVa, hVz, -⟩ := killed_cube_representative_of_local z L _ hpatchAll
  exact ⟨V, hVc, hVa, hVz⟩

end LagrangianIntermittency.Continuity
