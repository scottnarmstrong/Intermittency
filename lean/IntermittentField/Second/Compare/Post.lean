module

public import IntermittentField.Second.Frac.Lift
public import IntermittentField.Second.Frac.Scalar
public import IntermittentField.Second.Frac.Mono
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# From a dual bound on `∇z` to norms of `z`, `𝟙_D ∇z`

`sections/10-second.tex:30-34`. For `z ∈ H¹₀(D)` with `‖z‖_{L²(D)} ≤ B` and
`|⨍_D ∇z·ψ| ≤ B ‖ψ‖_{W^{1/4,2}(D)}` for all tests `ψ`: `‖z‖_{H^{3/4}(D)} ≤ K B` and hence
`‖z‖_{H^{1/4}(D)} ≤ K B` (through the fractional Nečas replacement `sofrac_lift`, the Bessel `H^{3/4}` bound
of the zero extension, and the Gagliardo comparison) and `‖𝟙_D ∇z‖_{H^{-1/4}} ≤ K B` (`sofrac_dual_le`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity MatrixChaos
open scoped ENNReal Matrix

/-- **The two output norms of Lemma 13.1, with the printed `H^{3/4}(D)`.** `K = K(d)`; the scalar `z`
is measured through `z e` for a
unit vector `e`, and `𝟙_D ∇z` through the dual norm tested with `Φ e`. -/
theorem socomp_post_threeQuarter (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : H10Function (cube (0 : Vec d) 0)) (B : ℝ), 0 ≤ B →
      ‖z.toH1Function.toScalarL2‖ ≤ B →
      (∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
        |volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (z.toH1Function.grad x) (ψ x)| ≤
          B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) →
      (∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (3 / 4) (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≠ ⊤ ∧
        fracFullNorm (3 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≤ K * B) ∧
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (cube (0 : Vec d) 0).indicator z.toH1Function.grad (WithLp.ofLp x) ⬝ᵥ
            (testMatrix Φ x *ᵥ e)) ≤ ENNReal.ofReal (K * B) := by
  obtain ⟨K3, hK3, H3⟩ := sofrac_lift d
  obtain ⟨K2, hK2, H2⟩ := sofrac_dual_le d
  obtain ⟨K4, hK4, H4⟩ := sofrac_scalar_le (d := d) (s := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨K4 * (1 + K3) + K2, by positivity, fun z B hB hL hdual => ⟨fun e he => ?_, fun e he => ?_⟩⟩
  · have hlift := ivreg_hasSobolevNormLE_le (H3 z B hB hdual) (B := (1 + K3) * B) (by nlinarith)
    obtain ⟨h1, h2⟩ := H4 z.toH1Function.toFun _ e he hlift
    refine ⟨h1, h2.trans ?_⟩
    nlinarith [mul_nonneg hK2.le hB]
  · refine (H2 _ e he B hB hdual).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hK4.le hB, mul_nonneg hK4.le (mul_nonneg hK3.le hB)]

/-- **The two output norms of Lemma 13.1.** `K = K(d)`; the scalar `z` is measured through `z e` for a
unit vector `e`, and `𝟙_D ∇z` through the dual norm tested with `Φ e`. -/
theorem socomp_post (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : H10Function (cube (0 : Vec d) 0)) (B : ℝ), 0 ≤ B →
      ‖z.toH1Function.toScalarL2‖ ≤ B →
      (∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
        |volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecDot (z.toH1Function.grad x) (ψ x)| ≤
          B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) →
      (∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≠ ⊤ ∧
        fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≤ K * B) ∧
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (cube (0 : Vec d) 0).indicator z.toH1Function.grad (WithLp.ofLp x) ⬝ᵥ
            (testMatrix Φ x *ᵥ e)) ≤ ENNReal.ofReal (K * B) := by
  obtain ⟨K, hK, H⟩ := socomp_post_threeQuarter d
  obtain ⟨K5, hK5, H5⟩ := sofrac_fullNorm_mono (d := d) (s := 1 / 4) (s' := 3 / 4) (by norm_num)
    (by norm_num)
  refine ⟨K5 * K + K, by positivity, fun z B hB hL hdual => ?_⟩
  obtain ⟨h1, h2⟩ := H z B hB hL hdual
  have hKB : 0 ≤ K * B := by positivity
  have hKKB : 0 ≤ K5 * (K * B) := by positivity
  refine ⟨fun e he => ?_, fun e he => (h2 e he).trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  obtain ⟨h3, h4⟩ := h1 e he
  obtain ⟨h5, h6⟩ := H5 _ h3
  exact ⟨h5, h6.trans (by nlinarith [mul_le_mul_of_nonneg_left h4 hK5.le])⟩

end IntermittentField
