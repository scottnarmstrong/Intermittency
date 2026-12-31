module

public import AnomalousScaling.TwoLevel.B12.ShellResponse
import AnomalousScaling.TwoLevel.B12.FreshAverage
import AnomalousScaling.TwoLevel.B12.LinearSplit

/-!
# The upper-shell fit terms

The first summand of `e.two.lin` is the sum of the upper-shell contributions
`∇ℓ(ψ_k,W') - (∇ψ_k)_{I_z}` in AZ 09:500–502.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- The average of the gradient of a zero-trace function over a subset is additive. -/
theorem twoLevel_average_gradient_add {U : Set (Vec d)} {V : Set (Vec d)}
    (hVU : V ⊆ U) (hV : volume V ≠ ⊤) (u v : ZeroTraceSobolev U) :
    let G (w : ZeroTraceSobolev U) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
    volumeAverageVec V (G (u + v)) = volumeAverageVec V (G u) + volumeAverageVec V (G v) := by
  intro G
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  have hG : G (u + v) = G u + G v := by simp only [G, map_add]
  have hi (w : ZeroTraceSobolev U) (i : Fin d) :
      Integrable (fun x ↦ G w x i) (volume.restrict V) :=
    (memLp_pi_iff.1 ((Lp.memLp (G w)).mono_measure (Measure.restrict_mono hVU le_rfl)) i).integrable
      one_le_two
  funext i
  simp only [volumeAverageVec, volumeAverage, Pi.add_apply]
  have heq : ∫ x in V, G (u + v) x i = ∫ x in V, (G u x i + G v x i) := by
    rw [hG]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU (Lp.coeFn_add (G u) (G v))] with x hx
    exact congrFun hx i
  rw [heq, integral_add (hi u i) (hi v i), mul_add]

/-- The upper-band part of the linear slope splits into fits depending on one upper shell each. -/
theorem twoPsi_fit_sub_blockFresh_ae_eq_sum (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (ξ : Vec d) :
    letI := neZero_of_model M
    let z := latticePt n (0 : Fin d → ℤ)
    let U := cube z m
    let W := cube (latticePt n i.1.1) L
    let V := cube (latticePt n i.1.2) L'
    let I := cube (latticePt n i.1.1) (L - 2)
    let hWU : W ⊆ U :=
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    let hVU : V ⊆ U := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1.trans hWU
    let fit := fun w : ZeroTraceSobolev U ↦ affineSlope V (cube_isDomain (latticePt n i.1.2) L')
      (((Lp.memLp w.toL2).mono_measure (Measure.restrict_mono hVU le_rfl)).toLp w.toL2)
    let avg := fun w : ZeroTraceSobolev U ↦
      volumeAverageVec I (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w))
    let a : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
    let ha : IsUniformlyElliptic U a := const_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
    let ψ (j : ShellField d) := solutionZeroTrace U (cube_isDomain z m) a ha 0
      ((memLp_twoLevel_shell_mulVec j (memLp_two_const_cube z m ξ)).toLp _)
    ∀ᵐ ω ∂M.P.toMeasure, fit (twoPsi M n L m ω ξ) - matVecMul (blockFresh M hs i ω) ξ =
      ∑ k ∈ Finset.Ioc L m, (fit (ψ (ω k)) - avg (ψ (ω k))) := by
  intro z U W V I hWU hVU fit avg a ha ψ
  have hIU : I ⊆ U := (subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)).2.1
  let A (w : ZeroTraceSobolev U) : Vec d := fit w - avg w
  have hadd (u v : ZeroTraceSobolev U) : A (u + v) = A u + A v := by
    have hf : fit (u + v) = fit u + fit v := twoLevel_restricted_affineSlope_add hVU u v
    have ha' : avg (u + v) = avg u + avg v :=
      twoLevel_average_gradient_add hIU (cube_isDomain (latticePt n i.1.1) (L - 2)).2.1.measure_lt_top.ne u v
    simp only [A, hf, ha']
    abel
  let T : ZeroTraceSobolev U →+ Vec d := AddMonoidHom.mk' A hadd
  filter_upwards [twoPsi_ae_eq_shell_sum M n L m hs.2.2 ξ] with ω hψ
  rw [matVecMul_blockFresh_eq_twoPsi_average]
  change T (twoPsi M n L m ω ξ) = ∑ k ∈ Finset.Ioc L m, T (ψ (ω k))
  change twoPsi M n L m ω ξ = ∑ k ∈ Finset.Ioc L m, ψ (ω k) at hψ
  rw [hψ, map_sum]

end AnomalousScaling.TwoLevel
