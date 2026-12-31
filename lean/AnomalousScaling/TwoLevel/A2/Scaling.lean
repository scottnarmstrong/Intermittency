module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.Frozen.Defs.solutionGrad
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Scaling the two-level solutions

The bounds for unit affine data extend simultaneously to every direction
in Theorem 9.2, AZ 09:60. Scaling is an almost-everywhere identity on the
relevant domains of the Dirichlet solutions.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- Every affine datum is its Euclidean length times a unit datum. -/
theorem exists_twoLevel_unit_direction (ξ : Vec d) :
    ∃ e : Vec d, vecNorm e = 1 ∧ ξ = vecNorm ξ • e := by
  by_cases h : ξ = 0
  · subst ξ
    let i : Fin d := ⟨0, Nat.pos_of_neZero d⟩
    refine ⟨basisVec i, ?_, ?_⟩
    · have h : (WithLp.toLp 2 (basisVec i) : EuclideanSpace ℝ (Fin d)) =
          EuclideanSpace.single i 1 := by
        ext j
        simp [basisVec_apply, PiLp.single_apply]
      change ‖(WithLp.toLp 2 (basisVec i) : EuclideanSpace ℝ (Fin d))‖ = 1
      rw [h, PiLp.norm_single, norm_one]
    · have hz : vecNorm (0 : Vec d) = 0 := by
        change ‖(WithLp.toLp 2 (0 : Vec d) : EuclideanSpace ℝ (Fin d))‖ = 0
        simp
      rw [hz, zero_smul]
  · have hpos : 0 < vecNorm ξ := norm_pos_iff.mpr fun hzero ↦
      h (by simpa using congrArg WithLp.ofLp hzero)
    refine ⟨(vecNorm ξ)⁻¹ • ξ, ?_, ?_⟩
    · rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem twoLevel_zeroTrace_smul {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (t : ℝ) (e : Vec d) :
    solutionZeroTrace U hU a ha (t • e) 0 = t • solutionZeroTrace U hU a ha e 0 := by
  have h0 : solutionZeroTrace U hU a ha 0 0 = 0 := by
    symm
    apply (eq_solution_iff U hU a ha 0 0 0).2
    intro v
    simp only [map_zero, zero_add]
    have h := Lp.coeFn_zero (Vec d) 2 (volume.restrict U)
    calc
      _ = ∫ x in U, (0 : ℝ) := integral_congr_ae (h.mono fun x hx ↦ by
        rw [hx, Pi.zero_apply, show matVecMul (a x) 0 = 0 from Matrix.mulVec_zero _]
        exact vecDot_zero_left _)
      _ = _ := by
        rw [integral_zero]
        rw [← neg_zero]
        exact congrArg Neg.neg ((integral_congr_ae
          (h.mono fun x hx ↦ by rw [hx, Pi.zero_apply]; exact vecDot_zero_left _)).trans (integral_zero _ _)).symm
  simpa only [smul_zero, add_zero, h0] using Model.solutionZeroTrace_smul_add hU ha t e 0 0 0

/-- Homogeneity of the affine Dirichlet solution and its gradient for zero forcing. -/
theorem twoLevel_solution_smul {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : CoeffField d)
    (ha : IsUniformlyElliptic U a) (t : ℝ) (e : Vec d) :
    (solutionFun U hU a ha (t • e) 0 =ᵐ[volume.restrict U] fun x ↦ t * solutionFun U hU a ha e 0 x) ∧
    (solutionGrad U hU a ha (t • e) 0 =ᵐ[volume.restrict U] fun x ↦ t • solutionGrad U hU a ha e 0 x) := by
  let w := solutionZeroTrace U hU a ha e 0
  have h := twoLevel_zeroTrace_smul hU a ha t e
  constructor
  · have hs : ZeroTraceSobolev.toL2 (t • w) = t • ZeroTraceSobolev.toL2 w := map_smul _ _ _
    unfold solutionFun
    rw [h]
    change (fun x ↦ vecDot (t • e) x + ZeroTraceSobolev.toL2 (t • w) x) =ᵐ[volume.restrict U] _
    rw [hs]
    filter_upwards [Lp.coeFn_smul t (ZeroTraceSobolev.toL2 w)] with x hx
    rw [hx, vecDot_smul_left, Pi.smul_apply, mul_add]
    rfl
  · have hs : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (t • w)) =
        t • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) := by simp only [map_smul]
    unfold solutionGrad
    rw [h]
    change (fun x ↦ t • e + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (t • w)) x)
      =ᵐ[volume.restrict U] _
    rw [hs]
    filter_upwards [Lp.coeFn_smul t (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))] with x hx
    rw [hx, Pi.smul_apply, smul_add]

/-- The two-level remainder and its drift scale with the affine data. -/
theorem twoLevel_remainder_smul (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (t : ℝ) (e : Vec d) :
    let U := cube (latticePt n (0 : Fin d → ℤ)) m
    let W := cube (latticePt n i.1.1) L
    (twoU M n m ω (t • e) =ᵐ[volume.restrict U] fun x ↦ t * twoU M n m ω e x) ∧
    (twoW M hs i ω (t • e) =ᵐ[volume.restrict W] fun x ↦ t * twoW M hs i ω e x) ∧
    (twoG M n L m i.1.1 ω (t • e) =ᵐ[volume.restrict W] fun x ↦ t • twoG M n L m i.1.1 ω e x) := by
  intro U W
  have hU := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
  have hW := cube_isDomain (latticePt n i.1.1) L
  have hsubset : W ⊆ U :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hu : twoU M n m ω (t • e) =ᵐ[volume.restrict U] fun x ↦ t * twoU M n m ω e x :=
    (twoLevel_solution_smul hU _ (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1) t e).1
  have hv : twoV M hs i ω (t • e) =ᵐ[volume.restrict W] fun x ↦ t * twoV M hs i ω e x := by
    have he : matVecMul (1 + blockFresh M hs i ω) (t • e) =
        t • matVecMul (1 + blockFresh M hs i ω) e := Matrix.mulVec_smul _ _ _
    unfold twoV
    rw [he]
    exact (twoLevel_solution_smul hW _ (coeffField_isUniformlyElliptic M.nu_pos L ω hW.2.1) t _).1
  have huW := ae_restrict_of_ae_restrict_of_subset hsubset hu
  refine ⟨hu, ?_, ?_⟩
  · filter_upwards [huW, hv] with x hx hy
    simp only [twoW, hx, hy, mul_sub]
  · have havg : volumeAverage W (twoU M n m ω (t • e)) =
        t * volumeAverage W (twoU M n m ω e) := by
      rw [volumeAverage, integral_congr_ae huW, integral_const_mul, volumeAverage]
      ring
    filter_upwards [huW] with x hx
    simp only [twoG, ← show W = cube (latticePt n i.1.1) L from rfl, hx, havg, ← mul_sub,
      mul_smul]

end AnomalousScaling.TwoLevel
