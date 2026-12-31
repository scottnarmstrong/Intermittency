module

public import MatrixChaos.Common.Euler.L2.Limit
public import MatrixChaos.Frozen.Defs.frobNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Uniform approximation of a dyadic Euler limit -/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.IsEulerDriver

open EulerL2

/-- The uniform refinement estimate passes to the limit along partitions with vanishing mesh. -/
theorem exists_integral_frobNorm_sq_eulerProd_sub_limit_le (d : ℕ) (C₀ : ℝ) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}, IsEulerDriver P Λ C₀ B Sig →
      ∀ {L : Ω → Matrix (Fin d) (Fin d) ℝ} {πs : ℕ → List ℝ≥0},
        (∀ n, IsPartition Λ (πs n)) →
        Tendsto (fun n => (mesh (πs n) : ℝ)) atTop (𝓝 0) →
        TendstoInL2 P (fun n => eulerProd B (πs n)) atTop L →
        ∀ π : List ℝ≥0, IsPartition Λ π →
          Integrable (fun ω => frobNorm (eulerProd B π ω - L ω) ^ 2) P ∧
          (∫ ω, frobNorm (eulerProd B π ω - L ω) ^ 2 ∂P) ≤ C * mesh π := by
  obtain ⟨C, hC, hbound⟩ := exists_sq_sub_le d C₀ Λ
  refine ⟨(d : ℝ) ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro Ω _ P _ B Sig h L πs hπs hm hL π hπ
  have hentry (i j : Fin d) : (∫ ω, (eulerProd B π ω - L ω) i j ^ 2 ∂P) ≤ C * mesh π := by
    let f (ρ : List ℝ≥0) (ω : Ω) := eulerProd B ρ ω i j
    let g (ω : Ω) := L ω i j
    have hf (ρ : List ℝ≥0) (hρ : IsPartition Λ ρ) : MemLp (f ρ) 2 P := by
      simpa only [f, zero_add] using (block_estimates h (a := 0) (by simp) hρ).1 i j
    have rate (ρ σ : List ℝ≥0) (hρ : IsPartition Λ ρ) (hσ : IsPartition Λ σ)
        (href : ∀ t ∈ ρ, t ∈ σ) :
        lpNorm (f ρ - f σ) 2 P ≤ Real.sqrt (C * mesh ρ) := by
      rw [lpNorm_two_eq_sqrt_integral_sq ((hf ρ hρ).sub (hf σ hσ))]
      exact Real.sqrt_le_sqrt (hbound h ρ σ hρ hσ href i j)
    have he : Tendsto (fun n => lpNorm (f (πs n) - g) 2 P) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hL.2 i j)
      simp only [← toReal_eLpNorm]
      exact hc
    have hu : Tendsto (fun n => Real.sqrt (C * mesh (πs n))) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using (hm.const_mul C).sqrt
    have hnorm : lpNorm (f π - g) 2 P ≤ Real.sqrt (C * mesh π) := by
      have hb := (hu.const_add (Real.sqrt (C * mesh π))).add he
      simp only [add_zero] at hb
      refine ge_of_tendsto' hb fun n => ?_
      obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := hπ.exists_common_refinement (hπs n)
      have h₁ := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := g) (hf π hπ) (hf (πs n) (hπs n))
        (by norm_num)
      have h₂ := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := f (πs n)) (hf π hπ) (hf ρ hρ)
        (by norm_num)
      rw [lpNorm_sub_comm (f ρ) (f (πs n))] at h₂
      exact h₁.trans (add_le_add_left
        (h₂.trans (add_le_add (rate π ρ hπ hρ hρ₁) (rate (πs n) ρ (hπs n) hρ hρ₂))) _)
    rw [lpNorm_two_eq_sqrt_integral_sq ((hf π hπ).sub (hL.1 i j))] at hnorm
    exact (Real.sqrt_le_sqrt_iff (by positivity)).1 hnorm
  have hmem (i j : Fin d) : MemLp (fun ω => (eulerProd B π ω - L ω) i j) 2 P := by
    have hh := (block_estimates h (a := 0) (by simp) hπ).1 i j
    change MemLp ((fun ω => eulerProd B π ω i j) - fun ω => L ω i j) 2 P
    simpa only [zero_add] using hh.sub (hL.1 i j)
  refine ⟨integrable_sq_frobNorm hmem, ?_⟩
  change energy P (fun ω => eulerProd B π ω - L ω) ≤ _
  rw [energy_eq_sum hmem]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C * (mesh π : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end MatrixChaos.IsEulerDriver
