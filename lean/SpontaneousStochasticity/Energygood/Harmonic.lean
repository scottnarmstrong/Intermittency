module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Fixed.StationaryRealization
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.Gridholder.ABK

/-! # Harmonic realizations of the two omitted-block gradients -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Interfaces
open scoped Matrix.Norms.Elementwise

/-- The comparison orientation preserves the scalar part of a skew
coefficient and changes the sign of its skew part for the adjoint. -/
theorem block_orient_scalar_add {d : ℕ} (a : Bool) (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) :
    Compare.comparisonOrient a (ν • (1 : Mat d) + K) =
      ν • (1 : Mat d) + (if a then -K else K) := by
  cases a
  · rfl
  · change (ν • (1 : Mat d) + K).transpose = ν • (1 : Mat d) + -K
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hK]

/-- Every local representative of the oriented omitted-block gradient
solves the homogeneous weak equation, simultaneously on all origin cubes. -/
theorem ae_block_omitted_harmonic {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h)
    (e : Vec d) (adjoint : Bool) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hF : Grad.IsShellStationaryGradient P
      (fun ω => Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω 0)) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∀ k : ℤ,
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
      ∀ u : H1Function Q, Energy.isBlockPotentialOn e F ω u →
        IsDivFormWeakSolutionOn (fun x => Compare.comparisonOrient adjoint
          ((ν : ℝ) • (1 : Mat d) + Blocks.retainedShellSum
            (m + h) (Finset.Ioc m (m + h0)) ∅ ω x)) Q u 0 := by
  let K := fun (ω : ShellSequence d) x =>
    Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
  let κ := fun ω x => if adjoint then -K ω x else K ω x
  have hK := Composite.composite_band_isStationarySkewField hP m (m + h0) (m + h)
    (by omega) (by omega) false
  have hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    cases adjoint
    · exact hK
    · exact Grad.stationarySkewField_neg (show Blocks.IsStationarySkewField P K _ from hK)
  have he (ω : ShellSequence d) (x : Vec d) :
      Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + K ω x) =
        (ν : ℝ) • (1 : Mat d) + κ ω x :=
    block_orient_scalar_add adjoint ν (K ω x) (Blocks.retainedShellSum_skew _ _ _ ω x)
  change Grad.IsShellStationaryGradient P
    (fun ω => Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + K ω 0)) e F at hF
  simp_rw [he] at hF
  filter_upwards [Fixed.ae_fixed_stationary_harmonic_sublinear hP hκ ν e F hF] with ω hw
  obtain ⟨w, hw, _, _⟩ := hw
  intro k Q u hu
  let a := fun x => (ν : ℝ) • (1 : Mat d) + κ ω x
  have hQ : openCubeSet (originCube d k) = Q :=
    (cubeSetAt_zero_eq_openCubeSet (d := d) k).symm.trans
      (Gridholder.gridholder_cubeSetAt_eq_openCube 0 k)
  have hdom : IsOpenBoundedConvexDomain Q :=
    hQ ▸ isOpenBoundedConvexDomain_openCubeSet (originCube d k)
  have hc : Continuous (κ ω) := hκ.2.1 ω
  obtain ⟨M, hM⟩ := hdom.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  let L : ℝ := ((d : ℝ) * (d : ℝ) * (ν.1 + M) ^ 2 + ν.1 ^ 2) / ν.1
  have hell : IsEllipticFieldOn ν.1 L Q a := by
    classical
    refine ⟨?_, fun x hx => CoarseObservables.cutoff_ellipticMatrix ν.1 ν.2 M
      (κ ω x) (hκ.2.2.1 ω x) (hM x (subset_closure hx))⟩
    have hm : Measurable a := (continuous_const.add hc).measurable
    have heq : (fun x => (fun i j => if x ∈ Q then a x i j else 0 : Mat d)) =
        Q.indicator a := by
      funext x i j
      by_cases hx : x ∈ Q
      · simp only [Set.indicator_of_mem hx, ite_eq_left hx]
      · simp only [Set.indicator_of_notMem hx, ite_eq_right hx]
        rfl
    change Measurable (fun x => (fun i j => if x ∈ Q then a x i j else 0 : Mat d))
    rw [heq]
    exact hm.indicator hdom.isOpen.measurableSet
  obtain ⟨v, _, hgrad, hweak⟩ := hw 0 k hell
  change IsDivFormWeakSolutionOn (fun x =>
    Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + K ω x)) Q u 0
  simp_rw [he]
  intro φ
  rw [← hweak φ]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx, hgrad]

end SpontaneousStochasticity.Energygood
