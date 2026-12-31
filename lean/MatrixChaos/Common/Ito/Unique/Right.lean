module

public import MatrixChaos.Common.Ito.Unique.Linear
import MatrixChaos.Common.Ito.Sum.Algebra
import MatrixChaos.Common.Ito.Sum.Transpose
import MatrixChaos.Process.Exist.Drivers

/-! # Pathwise uniqueness of `D_t = ∫_0^t D dB`: the right-multiplication form

Transposition (`stochSum_transpose`) turns `∑ D(s_j) ΔB_j` into `∑ ΔBᵀ_j D(s_j)ᵀ`, the left form for the
driver `Bᵀ` and the process `Dᵀ`.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- **Pathwise uniqueness, right form.**  A continuous adapted `D` whose Itô sums `∑ D(s_j) ΔB_j` over
the dyadic grids converge in probability to `D_t` for every `t ≤ Λ` vanishes identically, almost
surely. -/
theorem itoUnique_ae_eq_zero_right (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (hDa : ∀ t ≤ Λ, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Set.Iic Λ))
    (hD : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B D (fun _ _ => 1) 0 t (2 ^ m) ω i j) atTop (fun ω => D t ω i j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ Λ, D t ω = 0 := by
  have hT : Measurable (transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  filter_upwards [itoUnique_ae_eq_zero (D := fun t ω => (D t ω)ᵀ) hB.transpose
    (fun t ht => hT.comp (hBa t ht)) (itoSum_indep_transpose hind)
    (fun t ht => hT.comp (hDa t ht))
    (fun ω => continuous_id.matrix_transpose.comp_continuousOn (hDc ω))
    (fun t ht i j => by
      have he (m : ℕ) (ω : Ω) := stochSum_transpose 0 B D (fun _ _ => 1) 0 t (2 ^ m) ω
      simp only [transpose_one] at he
      simpa only [← he, transpose_apply] using hD t ht j i)] with ω hω t ht
  exact transpose_eq_zero.1 (hω t ht)

end MatrixChaos
