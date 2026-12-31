module

public import MatrixChaos.Common.Ito.Unique.Right
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MatrixChaos.Common.Ito.Sum.Algebra

/-! # Uniqueness of solutions of `Y_t = a + ∫_0^t dB Y` and `Y_t = a + ∫_0^t Y dB`

Two continuous adapted solutions with the same initial value have convergent Itô sums, hence so does
their difference (the sums are linear and convergence in probability is stable under differences);
`itoUnique_ae_eq_zero` and `itoUnique_ae_eq_zero_right` then apply to the difference.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal Topology

namespace MatrixChaos

/-- Convergence in probability is stable under differences. -/
theorem tendstoInMeasure_sub {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    [SeminormedAddCommGroup E] {f g : ι → Ω → E} {a b : Ω → E}
    (hf : TendstoInMeasure P f l a) (hg : TendstoInMeasure P g l b) :
    TendstoInMeasure P (fun n ω => f n ω - g n ω) l (fun ω => a ω - b ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h2 : 0 < ε / 2 := half_pos hε
  have := (hf _ h2).add (hg _ h2)
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω hcon
  have := norm_sub_le (f n ω - a ω) (g n ω - b ω)
  have e : f n ω - g n ω - (a ω - b ω) = (f n ω - a ω) - (g n ω - b ω) := by abel
  rw [e] at hω
  linarith [hcon.1, hcon.2, norm_sub_le (f n ω - a ω) (g n ω - b ω)]

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B Y Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

private theorem itoUnique_diff_measurable (hY : ∀ t ≤ Λ, Measurable[𝓕 t] (Y t))
    (hZ : ∀ t ≤ Λ, Measurable[𝓕 t] (Z t)) : ∀ t ≤ Λ, Measurable[𝓕 t] (fun ω => Z t ω - Y t ω) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  exact fun t ht => (hZ t ht).sub (hY t ht)

private theorem itoUnique_diff_continuous (hY : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic Λ))
    (hZ : ∀ ω, ContinuousOn (fun s => Z s ω) (Set.Iic Λ)) :
    ∀ ω, ContinuousOn (fun s => Z s ω - Y s ω) (Set.Iic Λ) := fun ω => (hZ ω).sub (hY ω)

/-- **Uniqueness, left form.**  Two continuous adapted processes with
`Y_t = a + ∫_0^t dB Y` and `Z_t = a + ∫_0^t dB Z` (as limits in probability of the dyadic Itô sums)
agree almost surely for all `t ≤ Λ`. -/
theorem itoUnique_ae_eq (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (a : Matrix (Fin d) (Fin d) ℝ)
    (hYa : ∀ t ≤ Λ, Measurable[𝓕 t] (Y t)) (hZa : ∀ t ≤ Λ, Measurable[𝓕 t] (Z t))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic Λ))
    (hZc : ∀ ω, ContinuousOn (fun s => Z s ω) (Set.Iic Λ))
    (hY : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ m) ω i j) atTop
      (fun ω => (Y t ω - a) i j))
    (hZ : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B (fun _ _ => 1) Z 0 t (2 ^ m) ω i j) atTop
      (fun ω => (Z t ω - a) i j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ Λ, Z t ω = Y t ω := by
  filter_upwards [itoUnique_ae_eq_zero (D := fun t ω => Z t ω - Y t ω) hB hBa hind
    (itoUnique_diff_measurable hYa hZa) (itoUnique_diff_continuous hYc hZc)
    (fun t ht i j => by
      have e : (fun t ω => Z t ω - Y t ω) + Y = Z := by funext s w; simp
      have hlin (m : ℕ) (ω : Ω) :
          stochSum 0 B (fun _ _ => 1) (fun t ω => Z t ω - Y t ω) 0 t (2 ^ m) ω =
            stochSum 0 B (fun _ _ => 1) Z 0 t (2 ^ m) ω -
              stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ m) ω := by
        refine eq_sub_of_add_eq ?_
        rw [← stochSum_add_right, e]
      simpa only [hlin, Matrix.sub_apply, sub_sub_sub_cancel_right] using
        tendstoInMeasure_sub (hZ t ht i j) (hY t ht i j))] with ω hω t ht
  exact sub_eq_zero.1 (hω t ht)

/-- **Uniqueness, right form.**  The same for `Y_t = a + ∫_0^t Y dB`. -/
theorem itoUnique_ae_eq_right (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (a : Matrix (Fin d) (Fin d) ℝ)
    (hYa : ∀ t ≤ Λ, Measurable[𝓕 t] (Y t)) (hZa : ∀ t ≤ Λ, Measurable[𝓕 t] (Z t))
    (hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic Λ))
    (hZc : ∀ ω, ContinuousOn (fun s => Z s ω) (Set.Iic Λ))
    (hY : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B Y (fun _ _ => 1) 0 t (2 ^ m) ω i j) atTop
      (fun ω => (Y t ω - a) i j))
    (hZ : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B Z (fun _ _ => 1) 0 t (2 ^ m) ω i j) atTop
      (fun ω => (Z t ω - a) i j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ Λ, Z t ω = Y t ω := by
  filter_upwards [itoUnique_ae_eq_zero_right (D := fun t ω => Z t ω - Y t ω) hB hBa hind
    (itoUnique_diff_measurable hYa hZa) (itoUnique_diff_continuous hYc hZc)
    (fun t ht i j => by
      have e : (fun t ω => Z t ω - Y t ω) + Y = Z := by funext s w; simp
      have hlin (m : ℕ) (ω : Ω) :
          stochSum 0 B (fun t ω => Z t ω - Y t ω) (fun _ _ => 1) 0 t (2 ^ m) ω =
            stochSum 0 B Z (fun _ _ => 1) 0 t (2 ^ m) ω -
              stochSum 0 B Y (fun _ _ => 1) 0 t (2 ^ m) ω := by
        refine eq_sub_of_add_eq ?_
        rw [← stochSum_add_left, e]
      simpa only [hlin, Matrix.sub_apply, sub_sub_sub_cancel_right] using
        tendstoInMeasure_sub (hZ t ht i j) (hY t ht i j))] with ω hω t ht
  exact sub_eq_zero.1 (hω t ht)

end MatrixChaos
