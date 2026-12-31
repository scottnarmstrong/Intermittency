module

public import IntermittentField.Signed.Rep.Linear
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.TestFunction

/-!
# Continuity of the two functionals on matrix test functions

`sections/07-inviscid.tex:170-172`. For every `ω` and `ν > 0` the functionals `Φ ↦ ⟨Φ, 𝟙_D J^ν_0⟩` and
`Φ ↦ ⟨𝟙_D J⁰_0, Φ⟩` are continuous on matrix test functions: the first is a sum of pairings with integrable
functions, the second of a pairing with the compactly supported continuous `w_k` after one derivative `∂_i` of
the test (`TestFunction.lineDerivCLM`). This lets the countable family of `exists_countable_sobolev_tests`
compute the dual norm of their difference.
-/

public section

open MeasureTheory Homogenization Filter Topology TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "TF" d => TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- Pairing a test function with a locally integrable function is continuous. -/
theorem sgconv_continuous_integral {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LocallyIntegrable g) :
    Continuous fun a : TF d ↦ ∫ x, a x * g x := by
  have h := ((Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) g volume ⊤ :
    Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) : (TF d) →L[ℝ] ℝ).continuous
  refine h.congr fun a ↦ ?_
  exact (Distribution.ofFun_apply (hg.locallyIntegrableOn _) (φ := a)).trans (by simp [smul_eq_mul])

/-- `Φ ↦ ⟨Φ, G⟩` is continuous on matrix test functions for a matrix field with integrable entries. -/
theorem sgconv_continuous_funPairing {G : EuclideanSpace ℝ (Fin d) → Mat d}
    (hG : ∀ i k, Integrable (fun x ↦ G x i k)) :
    Continuous fun Φ : Fin d → Fin d → TF d ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) G := by
  have hi : ∀ (Φ : Fin d → Fin d → TF d) i k, Integrable fun x ↦ Φ i k x * G x i k := fun Φ i k ↦
    (Φ i k).integrable_smul ((hG i k).locallyIntegrable.locallyIntegrableOn _)
  have e : ∀ Φ : Fin d → Fin d → TF d, MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) G =
      ∑ i, ∑ k, ∫ x, Φ i k x * G x i k := fun Φ ↦ by
    simp only [MatrixChaos.funPairing, MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix,
      Matrix.of_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hi Φ i k]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦ hi Φ i k
  simp only [e]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    (sgconv_continuous_integral (hG i k).locallyIntegrable).comp ((continuous_apply k).comp (continuous_apply i))

/-- `Φ ↦ ⟨Φ, 𝟙_D J^ν_0⟩` is continuous on matrix test functions, for `ν > 0` and every `ω`. -/
theorem sgconv_continuous_visc [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) :
    Continuous fun Φ : Fin d → Fin d → TF d ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) := by
  choose u w hw using fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  refine sgconv_continuous_funPairing fun i k ↦ ?_
  simpa using sgrep_integrable_gradMatrix hν ω k i (hw k).2.2.1 (hw k).2.2.2.2
    (Ψ := fun _ ↦ 1) continuous_const

/-- `Φ ↦ ⟨𝟙_D J⁰_0, Φ⟩` is continuous on matrix test functions, for every `ω`. -/
theorem sgconv_continuous_limit [NeZero d] (ω : ℤ → ShellField d) :
    Continuous fun Φ : Fin d → Fin d → TF d ↦
      signedGradientPairing ω (MatrixChaos.testMatrix Φ) := by
  have e : ∀ Φ : Fin d → Fin d → TF d, signedGradientPairing ω (MatrixChaos.testMatrix Φ) =
      (∑ i, ∑ k, -∫ x, (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) :
        (TF d) →L[ℝ] (TF d)) (Φ i k) x * (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
          vecDot (Pi.single k 1) (WithLp.ofLp x))) +
      ∑ k, ∫ x, Φ k k x * (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro Φ
    have hd : ∀ (i : Fin d) (a : TF d) x, (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) :
        (TF d) →L[ℝ] (TF d)) a x = fderiv ℝ (fun y ↦ a y) x (EuclideanSpace.single i 1) := fun i a x ↦ by
      rw [TestFunction.lineDerivCLM_eq_fderivCLM]
      have := congrFun (TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) a (by simp)) x
      exact congrArg (· (EuclideanSpace.single i 1)) this
    unfold signedGradientPairing
    simp only [MatrixChaos.testMatrix, Matrix.of_apply, hd]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    · have hS : MeasurableSet (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))) :=
        (cube_isDomain (d := d) 0 0).1.measurableSet.preimage (PiLp.continuous_ofLp 2 _).measurable
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_indicator hS]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))) <;>
        simp [Set.indicator, hx]
  have hS : MeasurableSet (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))) :=
    (cube_isDomain (d := d) 0 0).1.measurableSet.preimage (PiLp.continuous_ofLp 2 _).measurable
  have hfin : volume (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (cube_isDomain (d := d) 0 0).1.measurableSet.nullMeasurableSet]
    exact (cube_isDomain (d := d) 0 0).2.1.measure_lt_top
  have hI : LocallyIntegrable ((WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set (EuclideanSpace ℝ (Fin d))).indicator
      fun _ ↦ (1 : ℝ)) :=
    ((integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)).locallyIntegrable
  rw [continuous_congr e]
  refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_).add
    (continuous_finsetSum _ fun k _ ↦ (sgconv_continuous_integral hI).comp
      ((continuous_apply k).comp (continuous_apply k)))
  exact ((sgconv_continuous_integral (sgrep_hasCompactSupport (d := d) (Pi.single k 1) ω).1.locallyIntegrable).comp
    ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) :
      (TF d) →L[ℝ] (TF d)).continuous.comp ((continuous_apply k).comp (continuous_apply i)))).neg

end IntermittentField
