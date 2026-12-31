module

public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Lengths.GramSde.Eq.Orth

/-! # Bounded two-sided multipliers and finite sums in `L²`

`sections/06-pf-brownian.tex:47`: the associativity of the Riemann sums
`∑ A_j (∑ B ΔS) ≈ ∑ A_j B_j ΔS_j` multiplies `L²` random matrices by bounded measurable ones and
adds `N` of them.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Bounded measurable two-sided multipliers act on square-integrable random matrices. -/
theorem gram2_energy_mul_le {A B M : Ω → Matrix (Fin d) (Fin d) ℝ} {KA KB : ℝ} (hKA : 0 ≤ KA)
    (hA : Measurable A) (hB : Measurable B) (hMm : Measurable M)
    (hAb : ∀ ω, frobNorm (A ω) ≤ KA) (hBb : ∀ ω, frobNorm (B ω) ≤ KB)
    (hM : ∀ i j, MemLp (fun ω => M ω i j) 2 P) :
    (∀ i j, MemLp (fun ω => (A ω * M ω * B ω) i j) 2 P) ∧
      energy P (fun ω => A ω * M ω * B ω) ≤ KA ^ 2 * KB ^ 2 * energy P M := by
  have hpt (ω : Ω) : frobNorm (A ω * M ω * B ω) ≤ KA * KB * frobNorm (M ω) :=
    calc _ ≤ frobNorm (A ω * M ω) * frobNorm (B ω) := frobNorm_mul_le _ _
      _ ≤ (frobNorm (A ω) * frobNorm (M ω)) * frobNorm (B ω) :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ ≤ (KA * frobNorm (M ω)) * KB :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hAb ω) (frobNorm_nonneg _)) (hBb ω)
          (frobNorm_nonneg _) (mul_nonneg hKA (frobNorm_nonneg _))
      _ = KA * KB * frobNorm (M ω) := by ring
  have hg : MemLp (fun ω => frobNorm (M ω)) 2 P :=
    (memLp_two_iff_integrable_sq (gram_measurable_frobNorm.comp hMm).aestronglyMeasurable).2
      (integrable_sq_frobNorm hM)
  have hmeas := gram_measurable_mul (gram_measurable_mul hA hMm) hB
  have hent (i j : Fin d) : MemLp (fun ω => (A ω * M ω * B ω) i j) 2 P :=
    hg.of_le_mul (c := KA * KB) ((hmeas.eval_matrix (i := i) (j := j)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (frobNorm_nonneg _)]
        exact (abs_apply_le_frobNorm _ i j).trans (hpt ω))
  refine ⟨hent, ?_⟩
  calc energy P (fun ω => A ω * M ω * B ω)
      ≤ ∫ ω, (KA * KB) ^ 2 * frobNorm (M ω) ^ 2 ∂P :=
        integral_mono (integrable_sq_frobNorm hent) ((integrable_sq_frobNorm hM).const_mul _)
          fun ω => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (frobNorm_nonneg _) (hpt ω) 2
    _ = KA ^ 2 * KB ^ 2 * energy P M := by rw [integral_const_mul, mul_pow]; rfl

/-- A finite sum of `N` square-integrable random matrices has energy at most `2^N` times the sum. -/
theorem gram2_energy_sum_le {f : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (N : ℕ)
    (hf : ∀ j < N, ∀ i k, MemLp (fun ω => f j ω i k) 2 P) :
    (∀ i k, MemLp (fun ω => (∑ j ∈ range N, f j ω) i k) 2 P) ∧
      energy P (fun ω => ∑ j ∈ range N, f j ω) ≤ 2 ^ N * ∑ j ∈ range N, energy P (f j) := by
  induction N with
  | zero => exact ⟨fun i k => by simp, by
      simp [energy, frobNorm, frob]⟩
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have hN := hf N (Nat.lt_succ_self N)
    simp only [sum_range_succ]
    refine ⟨fun i k => ?_, ?_⟩
    · show MemLp (fun ω => (∑ j ∈ range N, f j ω) i k + f N ω i k) 2 P
      exact (h1 i k).add (hN i k)
    have h3 := energy_add_le h1 hN
    have h4 : 0 ≤ energy P (f N) := energy_nonneg _
    have h5 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have h6 : 0 ≤ ∑ j ∈ range N, energy P (f j) := sum_nonneg fun j _ => energy_nonneg _
    rw [pow_succ]
    nlinarith

end MatrixChaos
