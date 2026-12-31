module

public import IntermittentField.Block.Decoupling.Apply

/-! # Summing the pieces

`03:97–98`: `F` is the sum over `(k,α)` of `E` times AZ's functional of `Φ_{k,α}`, so it is
integrable and bounded by the sum of the bounds.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ} {M : ABKModel d} {m L L' : ℤ} {D : Design d r}
  {hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m} {ha : D.ambient + 2 ≤ L'} {b : ℝ}
  {S : Fin r → Fin d → ℝ} {E : ℝ} {Ω' : Type}
  {Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d}

/-- If AZ's functionals of the pieces are integrable with bounds `c S_{k,α}`, then `F` is integrable
with the sum of the bounds. -/
theorem dc_core [Nonempty (Fin r)] [Nonempty (Fin d)] [MeasurableSpace Ω'] (hS : ∀ k α, 1 / 8 ≤ S k α)
    (hE : 0 < E) (μ : Measure ((ℤ → ShellField d) × Ω')) (F : (ℤ → ShellField d) × Ω' → ℝ)
    (hF : ∀ z, F z = (∑ᶠ i : pairIndex d D.ambient L' L m,
      matInner (dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i.1 (dcG M D hs ha i z.1) b)
        (fun x t p ↦ Θ i.1 x.1 t z.2 p) (dcP M i z.1)) (dcB M i z.1)) /
          Nat.card (pairIndex d D.ambient L' L m)) (c : ℝ)
    (hG : ∀ k α, Integrable (dcGk M D hs ha b S E Θ k α) μ ∧
      |∫ z, dcGk M D hs ha b S E Θ k α z ∂μ| ≤ c * S k α) :
    Integrable F μ ∧ |∫ z, F z ∂μ| ≤ ∑ k, ∑ α, E * (c * S k α) := by
  have hid : F = fun z ↦ ∑ k, ∑ α, E * dcGk M D hs ha b S E Θ k α z := funext fun z ↦ by
    rw [hF z, ← dc_combine hS hE.ne' z (dcP M · z.1) (dcB M · z.1)]
    rfl
  have hint (k : Fin r) : Integrable (fun z ↦ ∑ α, E * dcGk M D hs ha b S E Θ k α z) μ :=
    integrable_finsetSum _ fun α _ ↦ (hG k α).1.const_mul E
  rw [hid]
  refine ⟨integrable_finsetSum _ fun k _ ↦ hint k, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp only [integral_finsetSum _ fun α _ ↦ (hG _ α).1.const_mul E, integral_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [abs_mul, abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left (hG k α).2 hE.le

/-- Passing from the real bound to the structure functions of the statement. -/
theorem dc_final {x E c : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) {S : Fin r → Fin d → ℝ}
    (hx : x ≤ ∑ k, ∑ α, E * (c * S k α)) (SF : Fin r → Fin d → ℝ≥0∞) (T : Fin r → ℝ≥0∞)
    (hSdef : ∀ k α, S k α = (SF k α).toReal) (hfin : ∀ k α, SF k α < ⊤)
    (hle : ∀ k α, SF k α ≤ ENNReal.ofReal d * T k) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (d * (E * c) * d) * ∑ k, T k := by
  have hS0 (k : Fin r) (α : Fin d) : 0 ≤ S k α := by rw [hSdef]; exact ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦
    mul_nonneg hE (mul_nonneg hc (hS0 k α)), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦ mul_nonneg hE (mul_nonneg hc (hS0 k α))]
  have h1 (α : Fin d) : ENNReal.ofReal (E * (c * S k α)) ≤
      ENNReal.ofReal (E * c) * (ENNReal.ofReal d * T k) := by
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hE hc), hSdef,
      ENNReal.ofReal_toReal (hfin k α).ne]
    gcongr
    exact hle k α
  refine (Finset.sum_le_sum fun α _ ↦ h1 α).trans_eq ?_
  have h2 : ENNReal.ofReal (d * (E * c) * d) =
      ENNReal.ofReal d * ENNReal.ofReal (E * c) * ENNReal.ofReal d := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    h2]
  ring

end IntermittentField
