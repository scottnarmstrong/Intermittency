module

public import IntermittentField.Signed.Lift.MollFourier
public import IntermittentField.Signed.Lift.NormSq
import IntermittentField.Signed.Mollify.Symbol

/-!
# Mollification does not increase the `H^s` test norm

`sglift_mollCol j ε Φ` mollifies the entries `(a, j a)` of a matrix test function and kills the others;
`sobolevNormSq s (sglift_mollCol j ε Φ) ≤ sobolevNormSq s Φ` since `|𝓕ρ_ε| ≤ 1`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos
open scoped ENNReal

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

/-- Mollify the entries `(a, j a)` and set the other entries to zero. -/
@[expose] noncomputable def sglift_mollCol (j : Fin d → Fin d) (ε : ℝ) (hε : 0 < ε)
    (Φ : Fin d → Fin d → TF d) : Fin d → Fin d → TF d :=
  fun a b => if b = j a then sglift_moll ε hε (Φ a b) else 0

/-- Mollifying the columns `(a, j a)` does not increase the `H^s` test norm. -/
theorem sglift_normSq_mollCol_le (s : ℝ) (j : Fin d → Fin d) {ε : ℝ} (hε : 0 < ε)
    (Φ : Fin d → Fin d → TF d) :
    sobolevNormSq s (sglift_mollCol j ε hε Φ) ≤ sobolevNormSq s Φ := by
  rw [sglift_normSq_eq, sglift_normSq_eq]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  unfold sglift_mollCol
  split_ifs
  · refine lintegral_mono fun ξ => mul_le_mul' le_rfl ?_
    have h1 : ‖𝓕 (fun x => (sglift_rho d ε hε x : ℂ)) ξ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sgmol_norm_fourier_le_one
        (sglift_rho_nonneg d ε hε) (sglift_rho_integral d ε hε) ξ)
    rw [sglift_fourier_moll hε, enorm_mul, mul_pow]
    calc _ ≤ 1 ^ 2 * ‖𝓕 (fun x => ((Φ a b x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by gcongr
      _ = _ := by rw [one_pow, one_mul]
  · simp [Real.fourier_eq]

end IntermittentField
