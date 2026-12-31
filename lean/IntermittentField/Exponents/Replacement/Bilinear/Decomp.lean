module

public import IntermittentField.Exponents.Replacement.Cover.Split
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Model.Core.Facts

/-!
# Splitting the bilinear integral over the cubes of `𝒯`

With `∇η = ∑_T b_T` (08:112–113), `∫_𝒜 ∇η · a∇f (g - c) = ∑_T ∫_T b_T · a∇f (g - c)`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exrepl_bil_decomp (x₀ : Vec d) (i : ℤ) {a : CoeffField d}
    (ha : IsUniformlyElliptic (exreplAnnulus x₀ i) a) (f g : H1Function (exreplAnnulus x₀ i)) (c : ℝ)
    (b : (Fin d → ℤ) → Vec d → Vec d)
    (hsum : ∀ x, ∑ k ∈ exreplIdxFin d, b k x = exreplGrad (exreplCutoff x₀ i) x)
    (hb : ∀ k ∈ exreplIdxFin d, ContDiff ℝ (⊤ : ℕ∞) (b k) ∧
      tsupport (b k) ⊆ cube (exreplCentre x₀ i k) (i - 2) ∧ ∃ M, ∀ x, ‖b k x‖ ≤ M) :
    ∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p) (matVecMul (a p) (f.grad p)) *
        (g p - c) =
      ∑ k ∈ exreplIdxFin d, ∫ p in cube (exreplCentre x₀ i k) (i - 2),
        vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c) := by
  have hAo := isOpen_exreplAnnulus x₀ i
  have hfin : volume (exreplAnnulus x₀ i) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cube_lt_top x₀ (i + 2)).ne (measure_mono (exreplAnnulus_subset x₀ i))
  have : IsFiniteMeasure (volume.restrict (exreplAnnulus x₀ i)) := isFiniteMeasure_restrict.2 hfin
  have hwL : MemVectorL2 (exreplAnnulus x₀ i) f.grad := MemLp.of_eval fun j ↦ f.gradMemL2 j
  have hF := compare_memVectorL2_flux ha hwL
  have hψ : MemLp (fun p ↦ g p - c) 2 (volume.restrict (exreplAnnulus x₀ i)) :=
    g.memL2.sub (memLp_const c)
  have hint : ∀ k ∈ exreplIdxFin d, IntegrableOn (fun p ↦
      vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c)) (exreplAnnulus x₀ i) := by
    intro k hk
    obtain ⟨hd, -, M, hM⟩ := hb k hk
    simp only [vecDot, Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have h2 := (MemLp.eval hF j).integrable_mul hψ
    refine (h2.bdd_mul (f := fun p ↦ b k p j)
      ((continuous_apply j).comp hd.continuous).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (norm_le_pi_norm (b k p) j).trans (hM p))).congr
      (ae_of_all _ fun p ↦ by simp [mul_assoc])
  have hpt : ∀ p, vecDot (exreplGrad (exreplCutoff x₀ i) p) (matVecMul (a p) (f.grad p)) * (g p - c) =
      ∑ k ∈ exreplIdxFin d, vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c) := by
    intro p
    rw [← hsum p, ← Finset.sum_mul]
    simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hpt]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAo.measurableSet
    (exreplCube_subset_annulus x₀ i (mem_exreplIdxFin.1 hk)) fun p hp ↦ ?_
  have : b k p = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hp.2 ((hb k hk).2.1 h)
  simp [this, vecDot]

end IntermittentField
