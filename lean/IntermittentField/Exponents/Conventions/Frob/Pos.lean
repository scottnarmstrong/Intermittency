module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
public import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Pull
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# (e.ex.frob) at positive viscosity (08:26-35)

`𝒮_p[e''] ≤ E ⨍_Q |𝔹_Q|_F^p ≤ d^{p/2} 𝒮_p[e']` for unit vectors `e', e''`: the first inequality is
`|Bᵗe''| ≤ |B|_F`, the second is the group Jensen step `exconv_frobNorm_rpow_le` and the invariance
`exconv_structureFn_signedPerm` of the structure function.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- (e.ex.frob) for `ν > 0`: `𝒮_p[e''] ≤ E ⨍_Q |𝔹_Q|_F^p ≤ d^{p/2} 𝒮_p[e']` for unit vectors `e', e''`. -/
theorem exconv_frob (M : ABKModel d) (hrot : IsRotationInvariant M) {e' e'' : Vec d}
    (he' : vecNorm e' = 1) (he'' : vecNorm e'' = 1) {p : ℝ} (hp : 2 ≤ p) {m n : ℤ}
    (hl : n + 2 ≤ m) :
    haveI := neZero_of_model M
    structureFn M e'' p m n hl ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        MatrixChaos.frobNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ p)
        ∂M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        MatrixChaos.frobNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ p)
        ∂M.P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e' p m n hl := by
  have := neZero_of_model M
  have hp0 : 0 < p := by linarith
  set S := cellIndex d n (m - 2) with hS
  have hfin : S.Finite := finite_cellIndex d n (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite S
  let B : S → (ℤ → ShellField d) → Mat d := fun y ω ↦
    cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω
  refine ⟨lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (vecNorm_nonneg _)
      (exconv_vecNorm_transpose_le_frobNorm _ he'') hp0.le) (by positivity)
  obtain ⟨ι, _, _, R, hR, hJ⟩ := exconv_frobNorm_rpow_le (d := d)
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set c : ℝ := (d : ℝ) ^ (p / 2) * N⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  let G : ι → (ℤ → ShellField d) → ℝ := fun i ω ↦ cellAvg S fun y ↦
    vecNorm (matVecMul (matTranspose (B y ω)) (matVecMul (R i) e')) ^ p
  have hGn : ∀ i ω, 0 ≤ G i ω := fun i ω ↦ by
    simp only [G, cellAvg, finsum_eq_sum_of_fintype]
    exact div_nonneg (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
  have hpt : ∀ ω, cellAvg S (fun y ↦ MatrixChaos.frobNorm (B y ω) ^ p) ≤ c * ∑ i, G i ω := fun ω ↦ by
    simp only [G, cellAvg, finsum_eq_sum_of_fintype]
    have e1 : ∑ y : S, (d : ℝ) ^ (p / 2) * (N⁻¹ * ∑ i, vecNorm (matVecMul (matTranspose (B y ω))
        (matVecMul (R i) e')) ^ p) = (d : ℝ) ^ (p / 2) * (N⁻¹ * ∑ i, ∑ y : S, vecNorm
          (matVecMul (matTranspose (B y ω)) (matVecMul (R i) e')) ^ p) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have e2 : ∑ i, (∑ y : S, vecNorm (matVecMul (matTranspose (B y ω)) (matVecMul (R i) e')) ^ p) /
        Nat.card S = (∑ i, ∑ y : S, vecNorm (matVecMul (matTranspose (B y ω))
          (matVecMul (R i) e')) ^ p) / Nat.card S := (Finset.sum_div _ _ _).symm
    rw [e2, hc]
    calc _ ≤ (∑ y : S, (d : ℝ) ^ (p / 2) * (N⁻¹ * ∑ i, vecNorm (matVecMul (matTranspose (B y ω))
          (matVecMul (R i) e')) ^ p)) / Nat.card S :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hJ e' he' _ p hp) (by positivity)
      _ = _ := by rw [e1]; ring
  have hmeasG : ∀ i, Measurable fun ω ↦ ENNReal.ofReal (G i ω) := fun i ↦
    exconv_measurable_cellAvg M hl (f := fun B ↦ vecNorm (matVecMul (matTranspose B)
      (matVecMul (R i) e')) ^ p) ((gndesc_continuous_vecNorm_transpose _).measurable.pow_const p)
  have hG : ∀ i, ∫⁻ ω, ENNReal.ofReal (G i ω) ∂M.P.toMeasure = structureFn M e' p m n hl :=
    fun i ↦ (exconv_structureFn_signedPerm M hrot (hR i) e' p hl).symm ▸ rfl
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal c * ∑ i, ENNReal.ofReal (G i ω) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hGn i ω, ← ENNReal.ofReal_mul hc0]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal c * ∑ i, structureFn M e' p m n hl := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦ hmeasG i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hG i)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hc0, hc, mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one]

end IntermittentField
