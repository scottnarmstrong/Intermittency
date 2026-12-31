module

public import AnomalousScaling.TwoLevel.B12.UpperFit
import AnomalousScaling.TwoLevel.B12.Duality
import AnomalousScaling.TwoLevel.B12.LinearSplit
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section3.Cutoff.Summability

/-!
# Dipole expansion of the linear slope

AZ 09:494–502. In each output direction the upper fit and the two
lower-band responses are expressed by single-shell terms. The parent
and child integrals are kept on their own domains.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- The directional linear slope is the sum of the upper-shell fit terms
and the parent–child difference of lower-shell dipole pairings. -/
theorem vecDot_twoLinearSlope_ae_eq_shell_pairings (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ) (hc : c ≤ L)
    (i : pairIndex d n L' L m) (ξ e : Vec d) :
    letI := neZero_of_model M
    let x := latticePt n (0 : Fin d → ℤ)
    let y := latticePt n i.1.1
    let z := latticePt n i.1.2
    let U := cube x m
    let W := cube y L
    let V := cube z L'
    let I := cube y (L - 2)
    let hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    let hWU : W ⊆ U :=
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    let D (x' : Vec d) := 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot e (x' - z)
    ∀ (φ : H10Function U) (φ₁ : H10Function W),
      (∀ v : H10Function U, ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, D x * v x) →
      (∀ v : H10Function W, ∫ x in W, vecDot (φ₁.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in V, D x * v x) →
      let fit := fun w : ZeroTraceSobolev U ↦ affineSlope V (cube_isDomain z L')
        (((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono (hVW.trans hWU) le_rfl)).toLp w.toL2)
      let avg := fun w : ZeroTraceSobolev U ↦
        volumeAverageVec I (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))
      let a : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
      let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
      let ψ (j : ShellField d) := solutionZeroTrace U (cube_isDomain x m) a ha 0
        ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube x m ξ)).toLp _)
      ∀ᵐ ω ∂M.P.toMeasure,
        vecDot e (matVecMul (twoLinearSlope M hs c i ω) ξ) =
          vecDot e (∑ k ∈ Finset.Ioc L m, (fit (ψ (ω k)) - avg (ψ (ω k)))) -
          (sigmaBar M c)⁻¹ *
            ((∑ k ∈ Finset.Ioc c L, ∫ x' in U, vecDot (φ.toH1Function.grad x')
              (matVecMul (ω k x') (ξ + hilbertVectorL2ToVectorL2
                (ZeroTraceSobolev.gradient (twoPsi M n L m ω ξ)) x'))) -
            (∑ k ∈ Finset.Ioc c L, ∫ x' in W, vecDot (φ₁.toH1Function.grad x')
              (matVecMul (ω k x') (matVecMul (1 + blockFresh M hs i ω) ξ)))) := by
  intro x y z U W V I hVW hWU D φ φ₁ hφ hφ₁ fit avg a ha ψ
  have := neZero_of_model M
  filter_upwards [Cutoff.ae_lowerTailGood M, twoPsi_fit_sub_blockFresh_ae_eq_sum M hs i ξ] with ω hω hfit
  let r (w : ZeroTraceSobolev U) : ScalarL2 V :=
    ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono (hVW.trans hWU) le_rfl)).toLp w.toL2
  let r₁ (w : ZeroTraceSobolev W) : ScalarL2 V :=
    ((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVW le_rfl)).toLp w.toL2
  let ζ := twoZeta M n c L m ω ξ
  let ζ₁ := twoZetaOne M hs c i ω ξ
  let t := matVecMul (blockFresh M hs i ω) ξ
  let u := twoPsi M n L m ω ξ
  let S := affineSlope V (cube_isDomain z L')
  have hid : matVecMul (twoLinearSlope M hs c i ω) ξ =
      (fit u - t) + (S (r ζ) - S (r₁ ζ₁)) :=
    matVecMul_twoLinearSlope_eq_fit_add M hs c i ω ξ
  have hζ := vecDot_affineSlope_bandData_eq_dipole_sum
    (isBox_cube x m).isDomain (hVW.trans hWU) e φ hφ
    (Annealed.sigmaBar M c).2 ω hω hc (memLp_slope_add_grad x m ξ u)
  have hζ₁ := vecDot_affineSlope_bandData_eq_dipole_sum
    (isBox_cube y L).isDomain hVW e φ₁ hφ₁
    (Annealed.sigmaBar M c).2 ω hω hc
      (memLp_two_const_cube y L (matVecMul (1 + blockFresh M hs i ω) ξ))
  change vecDot e (S (r ζ)) = _ at hζ
  change vecDot e (S (r₁ ζ₁)) = _ at hζ₁
  change fit u - t = ∑ k ∈ Finset.Ioc L m, (fit (ψ (ω k)) - avg (ψ (ω k))) at hfit
  have hd (p q : Vec d) : vecDot e (p - q) = vecDot e p - vecDot e q := by
    conv_lhs => rw [sub_eq_add_neg, ← neg_one_smul ℝ q, vecDot_add_right,
      vecDot_smul_right, neg_one_mul]
    exact (sub_eq_add_neg _ _).symm
  rw [hid, vecDot_add_right, hfit, hd, hζ, hζ₁]
  change _ = _ - (↑(Annealed.sigmaBar M c) : ℝ)⁻¹ * _
  ring

end AnomalousScaling.TwoLevel
