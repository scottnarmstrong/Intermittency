module

public import IntermittentField.Inviscid.Balance.Flux.Norm
public import IntermittentField.Inviscid.Balance.Stream
import SpontaneousStochasticity.Endpoint.FrozenMultiplier
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# `𝐤_0` times a cutoff is a bounded multiplier of `H^{s₀}` (Lemma 7.3)

`sections/07-inviscid.tex:190-194`, with SS (10.35): `ivbal_mult`. For `η ∈ C¹_c(ℝ^d)` and `ω` in the
regularity event, the multiplication by `η 𝐤_0^{ij}` is bounded on `H^{s₀}(ℝ^d)`, `s₀ = 3γ/4`, with a constant
independent of the function (Hölder exponent `7γ/8`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- **Multiplier bound** (SS (10.35), 07:187-190): `‖η 𝐤_0^{ij} f‖_{H^{s₀}} ≤ C ‖f‖_{H^{s₀}}`. -/
theorem ivbal_mult (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin d) (f : Vec d → ℝ) (B : ℝ), HasSobolevNormLE (3 * M.gamma / 4) f B →
      HasSobolevNormLE (3 * M.gamma / 4) (fun x ↦ η x * coeffField 0 0 ω x i j * f x) (C * B) := by
  obtain ⟨L, hL0, hLb, hLh⟩ := ivbal_cutoff_multiplier M hγ hω (β := 7 * M.gamma / 8)
    (by linarith [hγ.1]) (by linarith [hγ.1]) hη hηc
  obtain ⟨C, hC, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := 3 * M.gamma / 4)
    (β := 7 * M.gamma / 8) (by linarith [hγ.1]) (by linarith [hγ.1]) (by linarith [hγ.2])
  refine ⟨C * L, mul_nonneg hC hL0, fun i j f B hf ↦ ?_⟩
  have hk := continuous_coeffField (d := d) 0 0 ω
  have hb : Continuous fun x ↦ η x * coeffField 0 0 ω x i j :=
    hη.continuous.mul (hk.matrix_elem i j)
  have := (hmul (fun x ↦ η x * coeffField 0 0 ω x i j) L hL0 hb (fun x ↦ hLb x i j)
    (fun x y ↦ by simpa [vecNorm] using hLh (WithLp.ofLp x) (WithLp.ofLp y) i j) f B).1 hf
  simpa [mul_assoc] using this

end IntermittentField
