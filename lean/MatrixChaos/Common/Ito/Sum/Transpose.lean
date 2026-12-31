module

public import MatrixChaos.Common.Ito.Sum.Convergence
import MatrixChaos.Common.Ito.Sum.Algebra
import MatrixChaos.Noise.Moments2.Products
import MatrixChaos.Process.Exist.Drivers

/-! # Stochastic sums with a left integrand -/

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal Topology

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

private theorem itoSum_measurable_transpose :
    Measurable (transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply i).comp (measurable_pi_apply j)

/-- Transposition preserves independence of increments from the given filtration. -/
theorem itoSum_indep_transpose
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ Λ) :
    Indep (MeasurableSpace.comap (fun ω => (B t ω)ᵀ - (B s ω)ᵀ) inferInstance) (𝓕 s) P := by
  refine indep_of_indep_of_le_left (hind s t hst ht) ?_
  simp_rw [← transpose_sub]
  rw [← Function.comp_def, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono itoSum_measurable_transpose.comap_le

section Driver
variable (hB : IsEulerDriver P Λ C₀ B Sig)
  (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
  (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
  (hZa : ∀ t ≤ Λ, Measurable[𝓕 t] (Z t))
  {t : ℝ≥0} (ht : t ≤ Λ)
  (hZc : ∀ ω, ContinuousOn (fun s => Z s ω) (Set.Iic Λ))
  {K : ℝ} (hK : ∀ s ≤ Λ, ∀ ω, frobNorm (Z s ω) ≤ K)




end Driver
end MatrixChaos
