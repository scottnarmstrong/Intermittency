module

public import MatrixChaos.Lengths.GramSde.Stilde.Process
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Riemann sums only see the grid points

`sections/06-pf-brownian.tex:47`. Three elementary facts about the sums `stochSum 0`: they depend on
the weights at the grid points only; the sum with the weights `R Oᵗ` and `O R`, where `O R = w Y`
and `R` is symmetric, is the sum with the weights `w Yᵗ` and `w Y`; a continuous matrix function is
bounded by an integer on `[0, t]`.
-/

public section

open MeasureTheory Matrix Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The Riemann sums `stochSum 0` depend on the weights at the grid points only. -/
theorem gram2_stochSum_congr {B Zl Zr Zl' Zr' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (a b : ℝ≥0)
    (N : ℕ) (ω : Ω) (h : ∀ j < N, Zl (gramUnif a b N j) ω = Zl' (gramUnif a b N j) ω ∧
      Zr (gramUnif a b N j) ω = Zr' (gramUnif a b N j) ω) :
    stochSum 0 B Zl Zr a b N ω = stochSum 0 B Zl' Zr' a b N ω := by
  unfold stochSum
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := h j (Finset.mem_range.1 hj)
  simp only [gramUnif] at h1 h2
  simp only [sub_zero, one_smul, zero_smul, add_zero, h1, h2]

/-- If `O R = w Y` and `R` is symmetric, then `R Oᵗ = w Yᵗ`, and the two-sided sum with weights
`β R Oᵗ`, `O R` is the sum with weights `β w² Yᵗ`, `Y`, as soon as `w² = e`. -/
theorem gram2_stochSum_polar {S O R Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {w e : ℝ≥0 → ℝ}
    (β : ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) (hw : ∀ u, w u * w u = e u)
    (hOR : ∀ u, O u ω * R u ω = w u • Y u ω) (hR : ∀ u, (R u ω)ᵀ = R u ω) :
    stochSum 0 S (fun u ω => β • (R u ω * (O u ω)ᵀ)) (fun u ω => O u ω * R u ω) 0 t N ω =
      stochSum 0 S (fun u ω => (β * e u) • (Y u ω)ᵀ) Y 0 t N ω := by
  unfold stochSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  generalize (0 : ℝ≥0) + j * (t - 0) / N = u
  have h1 : R u ω * (O u ω)ᵀ = w u • (Y u ω)ᵀ := by
    rw [← hR u, ← transpose_mul, hOR u, transpose_smul]
  rw [h1, hOR u, ← hw u]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-- A continuous matrix function is bounded by an integer on `[0, t]`. -/
theorem gram2_exists_bound {f : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∃ K : ℕ, ∀ u ≤ t, frobNorm (f u) ≤ K := by
  have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => frobNorm A := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (hc.comp hf).continuousOn
  refine ⟨⌈C⌉₊, fun u hu => ?_⟩
  have := hC u ⟨zero_le, hu⟩
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _)] at this
  exact this.trans (Nat.le_ceil C)

end MatrixChaos
