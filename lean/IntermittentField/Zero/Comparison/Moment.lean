module

public import IntermittentField.Zero.Comparison.Defs

/-! # `L^q` moments of `δ(ν)` from the moments of the cell errors (09:4)

`δ(ν)` is a maximum over finitely many cells, so `E δ^q ≤ 2^{q-1} ∑_Q (E err_B^q + E err_Y^q)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `E δ(ν)^q ≤ 2^{q-1} ∑_{s ∈ S} (E err_B(s)^q + E err_Y(s)^q)` for `q ≥ 1`, when the errors are a.e.
measurable. -/
theorem zcomp_lintegral_delta_le (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) (ν : {v : ℝ // 0 < v}) {q : ℝ} (hq : 1 ≤ q)
    (hB : ∀ s ∈ S, AEMeasurable (zcomp_errB m s ν) M.P.toMeasure)
    (hY : ∀ s ∈ S, AEMeasurable (zcomp_errY M m μ s ν) M.P.toMeasure) :
    ∫⁻ ω, ENNReal.ofReal (zcomp_delta M m μ S ν ω ^ q) ∂M.P.toMeasure ≤
      ∑ s ∈ S, (2 : ℝ≥0∞) ^ (q - 1) *
        (∫⁻ ω, ENNReal.ofReal (zcomp_errB m s ν ω ^ q) ∂M.P.toMeasure +
          ∫⁻ ω, ENNReal.ofReal (zcomp_errY M m μ s ν ω ^ q) ∂M.P.toMeasure) := by
  have hq0 : 0 < q := by linarith
  have hpt : ∀ ω, ENNReal.ofReal (zcomp_delta M m μ S ν ω ^ q) ≤ ∑ s ∈ S, (2 : ℝ≥0∞) ^ (q - 1) *
      (ENNReal.ofReal (zcomp_errB m s ν ω ^ q) + ENNReal.ofReal (zcomp_errY M m μ s ν ω ^ q)) := by
    intro ω
    refine (ENNReal.ofReal_le_ofReal (zcomp_delta_rpow_le M m μ S ν ω hq0)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ Real.rpow_nonneg
      (add_nonneg (zcomp_errB_nonneg m s ν ω) (zcomp_errY_nonneg M m μ s ν ω)) q]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (add_nonneg (zcomp_errB_nonneg m s ν ω)
      (zcomp_errY_nonneg M m μ s ν ω)) hq0.le,
      ENNReal.ofReal_add (zcomp_errB_nonneg m s ν ω) (zcomp_errY_nonneg M m μ s ν ω),
      ← ENNReal.ofReal_rpow_of_nonneg (zcomp_errB_nonneg m s ν ω) hq0.le,
      ← ENNReal.ofReal_rpow_of_nonneg (zcomp_errY_nonneg M m μ s ν ω) hq0.le]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_finsetSum']
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have h1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (zcomp_errB m s ν ω ^ q)) M.P.toMeasure :=
      ((hB s hs).pow_const q).ennreal_ofReal
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
      lintegral_add_left' h1]
  · exact fun s hs ↦ ((((hB s hs).pow_const q).ennreal_ofReal.add
      ((hY s hs).pow_const q).ennreal_ofReal)).const_mul _

end IntermittentField
