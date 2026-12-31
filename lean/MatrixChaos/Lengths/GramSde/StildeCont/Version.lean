module

public import MatrixChaos.Lengths.GramSde.StildeCont.Increment
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # A continuous version of a process with the increments of a Brownian motion

A process `M` whose increments `M_{s+u} - M_s` have the law of `G_{s+u} - G_s` for a Brownian motion
`G` on `sl(d)` has a version with continuous paths (Kolmogorov, from the fourth moment bound
`gram_integral_increment_le`); `sections/06-pf-brownian.tex:47`.
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem gram_measurable_frobNorm_rpow :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => ENNReal.ofReal (frobNorm A ^ (4 : ℝ)) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  exact ENNReal.measurable_ofReal.comp (continuous_frobNorm_rpow (by norm_num)).measurable

/-- **Kolmogorov for the integral process.** -/
theorem gram_exists_continuous_version (hG : IsSlBrownian P G σS2 σΩ2)
    (hM : ∀ t, Measurable (M t))
    (hid : ∀ s u : ℝ≥0, IdentDistrib (fun ω => M (s + u) ω - M s ω)
      (fun ω => G (s + u) ω - G s ω) P P) :
    ∃ Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] M t := by
  obtain ⟨K, hK, hmom⟩ := gram_integral_increment_le hG
  let X (t : ℝ≥0) (ω : Ω) : Fin d → Fin d → ℝ := Matrix.of.symm (M t ω)
  have key (s u : ℝ≥0) : ∫⁻ ω, ‖X (s + u) ω - X s ω‖ₑ ^ (4 : ℝ) ∂P ≤
      K.toNNReal * edist (s + u) s ^ (2 : ℝ) := by
    have hd : edist (s + u) s = ENNReal.ofReal u := by
      rw [edist_dist, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left,
        abs_of_nonneg u.coe_nonneg]
    obtain ⟨hi, hI⟩ := hmom s u
    rw [hd, ENNReal.rpow_two, ← ENNReal.ofReal_pow u.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Real.coe_toNNReal _ hK]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (frobNorm (M (s + u) ω - M s ω) ^ (4 : ℝ)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
          refine (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun i =>
            (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun j => ?_
          exact abs_apply_le_frobNorm (M (s + u) ω - M s ω) i j
      _ = ∫⁻ ω, ENNReal.ofReal (frobNorm (G (s + u) ω - G s ω) ^ (4 : ℝ)) ∂P :=
          ((hid s u).comp gram_measurable_frobNorm_rpow).lintegral_eq
      _ = ENNReal.ofReal (∫ ω, frobNorm (G (s + u) ω - G s ω) ^ (4 : ℝ) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hi
            (.of_forall fun ω => Real.rpow_nonneg (frobNorm_nonneg _) _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hI.trans_eq (by ring))
  have hinc (T : ℝ≥0) : ∃ M' : ℝ≥0, ∀ s ≤ T, ∀ t ≤ T,
      ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (4 : ℝ) ∂P ≤ M' * edist s t ^ (2 : ℝ) := by
    refine ⟨K.toNNReal, fun s _ t _ => ?_⟩
    rcases le_total s t with h | h
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      rw [edist_comm]
      simp only [← ofReal_norm, norm_sub_rev (X s _)]
      simpa only [ofReal_norm] using key s u
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      exact key t u
  exact Kolmogorov.exists_continuous_modification_nnreal (P := P) (X := X) (fun t => hM t)
    (p := 4) (q := 2) (by norm_num) (by norm_num) hinc

end MatrixChaos
