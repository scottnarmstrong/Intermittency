module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.energyTensor
import IntermittentField.Exponents.Second.Pass2.Cell
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Exponents.Second.Step
import IntermittentField.Equipartition.EnergyMean

/-!
# The trace of the energy tensor (08:248–250, `(e.ex.total)`, first assertion)

`exenergy_trace_moment`: `sup_{ν>0} 𝔼 (tr 𝕐^ν_D)^r ≤ C_r` for every finite `r > 0`, from the moments of the
affine energy factor `R` (`extwo_R_moment`) and `tr 𝕐_D ≤ d R²`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The quadratic form of `e_a` is the diagonal entry. -/
private theorem exenergy_quad_single (A : Mat d) (a : Fin d) :
    vecDot (Pi.single a 1) (matVecMul A (Pi.single a 1)) = A a a := by
  simp [vecDot, matVecMul, Pi.single_apply]

/-- The trace is the sum of the quadratic forms of the coordinate vectors. -/
theorem exenergy_trace_eq (A : Mat d) :
    Matrix.trace A = ∑ a, vecDot (Pi.single a 1) (matVecMul A (Pi.single a 1)) := by
  simp only [exenergy_quad_single, Matrix.trace, Matrix.diag]

/-- `tr 𝕐_Q ≤ d |Q|⁻¹ R²` for a cube `Q ⊆ □_0`. -/
private theorem exenergy_trace_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {c : Vec d} {l : ℤ}
    (hQ : cube c l ⊆ cube 0 0) :
    Matrix.trace (energyTensor M 0 (cube c l) ω) ≤
      d * ((((3 : ℝ) ^ l) ^ d)⁻¹ * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2) := by
  rw [exenergy_trace_eq]
  calc _ ≤ ∑ _a : Fin d, ((((3 : ℝ) ^ l) ^ d)⁻¹ * ivpre_R M ⟨M.nu, M.nu_pos⟩ ω ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ extwo_energy_le M ω (extwo_vecNorm_single a) hQ
    _ = _ := by simp

/-- The trace of the energy tensor of a cube is nonnegative. -/
private theorem exenergy_trace_nonneg [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {c : Vec d} {l : ℤ}
    (hQ : cube c l ⊆ cube 0 0) : 0 ≤ Matrix.trace (energyTensor M 0 (cube c l) ω) := by
  rw [exenergy_trace_eq]
  exact Finset.sum_nonneg fun a _ ↦ equi_energy_nonneg M 0 l c _ hQ ω

/-- **(e.ex.total), first bound.** `sup_{ν>0} 𝔼 (tr 𝕐^ν_D)^r ≤ C_r` for every `r > 0`. -/
theorem exenergy_trace_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v},
      ∫⁻ ω, ENNReal.ofReal (Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube 0 0) ω) ^ r)
        ∂M.P.toMeasure ≤ C := by
  obtain ⟨γ₀, h0, H⟩ := extwo_R_moment d cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle r hr ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle r hr.le
  refine ⟨ENNReal.ofReal ((d : ℝ) ^ r) * B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB, fun M hM hrot ν ↦ ?_⟩
  have hQ : cube (0 : Vec d) 0 ⊆ cube 0 0 := subset_rfl
  exact HB { M with nu := ν.1, nu_pos := ν.2 } hM hrot d
    (fun ω ↦ Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube 0 0) ω)) (Nat.cast_nonneg _)
    fun ω ↦ ⟨exenergy_trace_nonneg _ ω hQ, by simpa using exenergy_trace_le { M with nu := ν.1, nu_pos := ν.2 } ω hQ⟩

end IntermittentField
