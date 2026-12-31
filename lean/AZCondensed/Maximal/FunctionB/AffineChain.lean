module

public import AZCondensed.Maximal.FunctionB.HarmonicCorrection
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitHarmonic
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section5.Support.ConstantInvariance
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # The chain of harmonic comparisons ending in an affine Dirichlet cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem local_adjacent_cube_margin (x z : Vec d) (i : ℤ)
    (hx : ‖x - z‖ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (i - 2)) :
    cube x (i - 1) ⊆ cube z i ∧
      ∀ a ∈ cube x (i - 1), ∀ b ∈ frontier (cube z i),
        (3 : ℝ) ^ (i - 2) ≤ Book.Ch02.vecNorm (a - b) := by
  have hp : (3 : ℝ) ^ i = 9 * (3 : ℝ) ^ (i - 2) := by
    conv_lhs => rw [show i = 2 + (i - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hp' : (3 : ℝ) ^ (i - 1) = 3 * (3 : ℝ) ^ (i - 2) := by
    conv_lhs => rw [show i - 1 = 1 + (i - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hr : 0 ≤ (3 : ℝ) ^ (i - 2) := by positivity
  constructor
  · apply (Prelim.cube_subset_cube_iff (by omega) x z).2
    rw [hp, hp']
    linarith
  · intro a ha b hb
    change a ∈ cubeSetAt x (i - 1) at ha
    change b ∈ frontier (cubeSetAt z i) at hb
    have h₁ := mem_cubeSetAt_iff_norm_sub_lt.1 ha
    have h₂ := mem_frontier_cubeSetAt_iff.1 hb
    have h₃ : ‖b - z‖ ≤ ‖a - b‖ + (‖a - x‖ + ‖x - z‖) := by
      have hab : ‖b - z‖ ≤ ‖a - b‖ + ‖a - z‖ := by
        simpa only [dist_eq_norm, norm_sub_rev b a] using dist_triangle b a z
      have hax : ‖a - z‖ ≤ ‖a - x‖ + ‖x - z‖ := dist_triangle a x z
      linarith
    rw [hp'] at h₁
    rw [hp] at h₂
    exact (by linarith : (3 : ℝ) ^ (i - 2) ≤ ‖a - b‖).trans
      (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm _)

/-- The interior chain is concentric, and the last step has the same margin
when the interior centre lies in the cube two scales below the outer cube. -/
theorem local_affine_chain_geometry {z x : Vec d} {m i : ℤ}
    (hx : x ∈ cube z (m - 2)) (hi : i ≤ m) :
    let z' := fun k ↦ if k = m then z else x
    cube (z' (i - 1)) (i - 1) ⊆ cube (z' i) i ∧
      ∀ a ∈ cube (z' (i - 1)) (i - 1), ∀ b ∈ frontier (cube (z' i) i),
        (3 : ℝ) ^ (i - 2) ≤ Book.Ch02.vecNorm (a - b) := by
  intro z'
  have hn : i - 1 ≠ m := by omega
  by_cases h : i = m
  · subst i
    change x ∈ cubeSetAt z (m - 2) at hx
    simpa only [z', ite_eq_right hn, ite_eq_left rfl] using
      local_adjacent_cube_margin x z m (mem_cubeSetAt_iff_norm_sub_lt.1 hx).le
  · simpa only [z', ite_eq_right hn, ite_eq_right h] using
      local_adjacent_cube_margin x x i (by rw [sub_self, norm_zero]; positivity)

/-- The harmonic extension minus an affine function is distributionally harmonic. -/
theorem localHarmonicReplacement_sub_affine [NeZero d] (z : Vec d) (i : ℤ)
    (u : H1Function (cube z i)) (ξ : Vec d) :
    MemL2On (cube z i) (fun y ↦ localHarmonicReplacement z i u y - vecDot ξ y) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube z i)
        (fun y ↦ localHarmonicReplacement z i u y - vecDot ξ y) := by
  let Q := cube z i
  have hQ : IsOpenBoundedConvexDomain Q := by
    refine ⟨(Model.cube_isDomain z i).1, (Model.cube_isDomain z i).2.1.isBoundedDomain, ?_⟩
    change Convex ℝ (cube z i)
    rw [Prelim.cube_eq_axisCube]
    exact convex_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨w, hw, _, hrep⟩ := localHarmonicReplacement_spec z i u
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain ξ
  have hℓ : IsWeaklyHarmonicOn Q ℓ := by
    intro φ
    change ∫ y in Q, vecDot (ℓ.grad y) (φ.grad y) = 0
    simpa only [ℓ, H1Function.affineOnIsSobolevRegularDomain_grad] using
      setIntegral_vecDot_const_H10_eq_zero hQ.isBoundedDomain.volume_lt_top.ne φ ξ
  have he : (w - ℓ).toFun =ᵐ[volume.restrict Q]
      fun y ↦ localHarmonicReplacement z i u y - vecDot ξ y := by
    filter_upwards [hrep] with y hy
    simp only [H1Function.sub_toFun]
    change w y - ℓ y = localHarmonicReplacement z i u y - vecDot ξ y
    rw [hy]
    simp only [ℓ, H1Function.affineOnIsSobolevRegularDomain_apply]
    rfl
  refine ⟨(w - ℓ).memL2.ae_eq he, ?_⟩
  have H :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.isWeaklyHarmonicOn_of_forall_h10Function_integral_vecDot_grad_eq_zero
      hQ.1 (w - ℓ) (isWeaklyHarmonicOn_sub hw hℓ)
  intro φ hφ hφc hφQ
  rw [← integral_congr_ae (he.mono fun y hy ↦ congrArg (· *
    Homogenization.euclideanCoordLaplacian φ y) hy)]
  exact H φ hφ hφc hφQ

/-- At the outer cube the harmonic residual is the distance from the prescribed
affine datum, which bounds the oscillation of the defect. -/
theorem affine_cube_oscillation_le_top_residual [NeZero d] (M : ABKModel d)
    (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    oscillationScaled m (cube z m) (fun y ↦ harmonicCubeFun M z m ω ξ y - vecDot ξ y) ≤
      localHarmonicResidual z m (harmonicCubeSobolev M z m ω ξ) := by
  let Q := cube z m
  let u := harmonicCubeSobolev M z m ω ξ
  let f := fun y ↦ u y - vecDot ξ y
  have hQ := Model.cube_isDomain z m
  have hpos : 0 < volume Q := hQ.1.measure_pos volume hQ.2.2
  have hfin : volume Q ≠ ⊤ := hQ.2.1.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hfin
  have hf : MemL2On Q f := u.memL2.sub (vecDot_memLp_cube ξ z m)
  have he := localHarmonicReplacement_affine_cube M z m ω ξ
  have hnorm :
      normalizedL2On Q (fun y ↦ u y - localHarmonicReplacement z m u y) = normalizedL2On Q f := by
    apply Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae
    filter_upwards [he] with y hy
    exact congrArg (u y - ·) hy
  change oscillationScaled m Q f ≤ localHarmonicResidual z m u
  rw [localHarmonicResidual, hnorm]
  unfold oscillationScaled
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sub_zero] using normalizedL2On_sub_average_le_sub_const hpos hfin
    (hf.integrable one_le_two) hf.integrable_sq (0 : ℝ)

end AZCondensed.Maximal
