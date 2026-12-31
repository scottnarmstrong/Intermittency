module

public import IntermittentField.Second.Frac.Restrict
public import IntermittentField.Second.Frac.Field
public import IntermittentField.Inviscid.Negative.Bridge
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Negative.Cells

/-!
# The fractional Nečas replacement: `H¹₀(D)` functions with a dual bound on `∇z`

`sections/10-second.tex:34` (in place of ABK26 (C.7)). For `z ∈ H¹₀(D)`, a bound
`|⨍_D ∇z·ψ| ≤ B ‖ψ‖_{W^{1/4,2}(D)}` for all tests `ψ` gives `‖∇z‖_{H^{-1/4}(ℝ^d)} ≲ B`
(`sofrac_dual_le`), and the lift `ivneg_lift` gives `z̃ ∈ H^{3/4}(ℝ^d)`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity MatrixChaos
open scoped ENNReal Matrix

variable {d : ℕ}

/-- **The fractional Nečas replacement.** There is `K = K(d)` such that for `z ∈ H¹₀(D)` and `B ≥ 0`
with `|⨍_D ∇z·ψ| ≤ B ‖ψ‖_{W^{1/4,2}(D)}` for every `ψ ∈ W^{1/4,2}(D;ℝ^d)`, the zero extension of `z`
satisfies `‖z̃‖_{H^{3/4}(ℝ^d)} ≤ ‖z‖_{L²(D)} + K B` (SS's Bessel carrier). -/
theorem sofrac_lift (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : H10Function (cube (0 : Vec d) 0)) (B : ℝ), 0 ≤ B →
      (∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
        |volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (z.toH1Function.grad x) (ψ x)| ≤
          B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) →
      HasSobolevNormLE (3 / 4) ((cube (0 : Vec d) 0).indicator z.toH1Function.toFun)
        (‖z.toH1Function.toScalarL2‖ + K * B) := by
  obtain ⟨K1, hK1, H⟩ := sofrac_dual_le d
  refine ⟨(Real.sqrt d + 1) * ((2 * Real.pi) ^ (1 / 4 : ℝ) * K1), by positivity,
    fun z B hB hdual => ?_⟩
  have hgrad : MemVectorL2 (cube (0 : Vec d) 0) z.toH1Function.grad :=
    memLp_pi_iff.2 z.toH1Function.gradMemL2
  set c : ℝ := (2 * Real.pi) ^ (1 / 4 : ℝ) * (K1 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcomp : ∀ i, HasSobolevNormLE (-(1 / 4)) ((cube (0 : Vec d) 0).indicator
      fun x ↦ z.toH1Function.grad x i) c := fun i => by
    have h1 := H _ (Pi.single i 1) (by simp [dotProduct, Pi.single_apply]) B hB hdual
    rw [funext (sofrac_pairing_eq z.toH1Function.grad (Pi.single i 1))] at h1
    have h2 := sgdual_hasSobolevNormLE_of_le (by norm_num : (0 : ℝ) < 1 / 4)
      (F := fun x : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec
        ((cube (0 : Vec d) 0).indicator z.toH1Function.grad (WithLp.ofLp x)) (Pi.single i 1))
      (fun a b => sofrac_field_integrable hgrad _ a b) (fun a b => sofrac_field_memLp hgrad _ a b)
      (mul_nonneg hK1.le hB) h1 i i
    convert h2 using 2
    rename_i y
    by_cases hy : y ∈ cube (0 : Vec d) 0 <;> simp [Matrix.vecMulVec_apply, hy]
  have hlift := ivneg_lift ivneg_measurableSet_cube (cube_isDomain 0 0).2.1 (s := 1 / 4)
    (by norm_num) z (fun _ => c) hcomp
  norm_num at hlift
  refine ivreg_hasSobolevNormLE_le hlift ?_
  rw [Real.sqrt_sq hc0, hc]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ (2 * Real.pi) ^ (1 / 4 : ℝ)) hK1.le) hB]


end IntermittentField
