module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Lengths.GramSde.Stilde.Clamp
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.StildeLaw.Freeze
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The law of the partition sums

For `S` a Brownian driver on `𝔭` with increments independent of the past, `O` orthogonal and adapted, and
a partition `τ_0 ≤ ⋯ ≤ τ_k`, the sum `A_k = ∑_{j<k} O_{τ_j}ᵗ (S_{τ_{j+1}} - S_{τ_j}) O_{τ_j}` satisfies
`E[H f(A_k)] = E[H] E[f(S_{τ_k} - S_{τ_0})]` for every bounded continuous `f` and every bounded weight `H`
measurable for the past `𝓕_{τ_0}` (`sections/06-pf-brownian.tex:47`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 : ℝ}

/-- The partition sums are measurable for the past of their last time. -/
theorem gram_measurable_gramSum (hSa : ∀ t, Measurable[𝓕 t] (S t)) (hOa : ∀ t, Measurable[𝓕 t] (O t))
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (k : ℕ) : Measurable[𝓕 (τ k)] (gramSum S O τ k) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  induction k with
  | zero =>
    rw [show gramSum S O τ 0 = fun _ => 0 from funext fun ω => by simp [gramSum]]
    exact measurable_const
  | succ k ih =>
    have e : gramSum S O τ (k + 1) = fun ω => gramSum S O τ k ω + (O (τ k) ω)ᵀ *
        (S (τ (k + 1)) ω - S (τ k) ω) * O (τ k) ω := funext fun ω => by
      simp only [gramSum, sum_range_succ]
    rw [e]
    have h1 : Measurable[𝓕 (τ (k + 1))] (O (τ k)) := (hOa _).mono (𝓕.mono (hτ k.le_succ)) le_rfl
    refine (ih.mono (𝓕.mono (hτ k.le_succ)) le_rfl).add (gram_measurable_mul (gram_measurable_mul
      (gram_measurable_transpose h1) (((hSa _).sub ((hSa _).mono (𝓕.mono (hτ k.le_succ)) le_rfl)))) h1)

omit [IsProbabilityMeasure P] in
/-- The average of a bounded continuous function over a random shift is bounded and continuous. -/
theorem gram_exists_bcf_avg {D : Ω → Matrix (Fin d) (Fin d) ℝ} (hD : Measurable D)
    (f : Matrix (Fin d) (Fin d) ℝ →ᵇ ℝ) [IsProbabilityMeasure P] :
    ∃ g : Matrix (Fin d) (Fin d) ℝ →ᵇ ℝ, ∀ u, g u = ∫ ω, f (u + D ω) ∂P := by
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  have hc : Continuous fun u : Matrix (Fin d) (Fin d) ℝ => ∫ ω, f (u + D ω) ∂P :=
    continuous_of_dominated (bound := fun _ => ‖f‖)
      (fun u => (f.continuous.measurable.comp (measurable_const.add hD)).aestronglyMeasurable)
      (fun u => .of_forall fun ω => f.norm_coe_le_norm _) (integrable_const _)
      (.of_forall fun ω => f.continuous.comp (continuous_id.add continuous_const))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc ‖f‖ fun u => ?_, fun u => rfl⟩
  refine (norm_integral_le_of_norm_le_const (.of_forall fun ω => f.norm_coe_le_norm _)).trans ?_
  simp

section
variable (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))

include hd hS hSa hind hOrth hOa in
/-- **The law of the partition sums.** -/
theorem gram_sum_integral {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {H : Ω → ℝ} (hH : Measurable[𝓕 (τ 0)] H)
    {C : ℝ} (hC : ∀ ω, |H ω| ≤ C) (k : ℕ) (f : Matrix (Fin d) (Fin d) ℝ →ᵇ ℝ) :
    ∫ ω, H ω * f (gramSum S O τ k ω) ∂P =
      (∫ ω, H ω ∂P) * ∫ ω, f (S (τ k) ω - S (τ 0) ω) ∂P := by
  induction k generalizing f with
  | zero =>
    simp only [gramSum, range_zero, sum_empty, sub_self, integral_const, probReal_univ, one_smul,
      integral_mul_const]
  | succ k ih =>
    have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
    have hDm : Measurable fun ω => S (τ (k + 1)) ω - S (τ k) ω := ((hSa _).mono (𝓕.le _) le_rfl).sub ((hSa _).mono (𝓕.le _) le_rfl)
    obtain ⟨g, hg⟩ := gram_exists_bcf_avg (P := P) hDm f
    have hk := hτ k.le_succ
    have e (ω : Ω) : gramSum S O τ (k + 1) ω = gramSum S O τ k ω + (O (τ k) ω)ᵀ *
        (S (τ (k + 1)) ω - S (τ k) ω) * O (τ k) ω := by simp only [gramSum, sum_range_succ]
    simp_rw [e]
    rw [gram_integral_freeze hd hS hk 𝓕 (hind _ _ hk) (hOrth _) (hOa _)
      (gram_measurable_gramSum hSa hOa hτ k) (hH.mono (𝓕.mono (hτ (Nat.zero_le k))) le_rfl) hC f]
    simp_rw [← hg]
    rw [ih g]
    congr 1
    have h2 := gram_integral_freeze hd hS hk 𝓕 (hind _ _ hk) (Y := fun _ => 1) (U := fun ω => S (τ k) ω - S (τ 0) ω)
      (by simp) measurable_const ((hSa _).sub ((hSa _).mono (𝓕.mono (hτ (Nat.zero_le k))) le_rfl))
      (H := fun _ => 1) measurable_const (C := 1) (fun _ => by simp) f
    simp only [transpose_one, one_mul, mul_one] at h2
    simp_rw [hg]
    rw [← h2]
    exact integral_congr_ae (.of_forall fun ω => by dsimp only; congr 1; abel)

end

end MatrixChaos
