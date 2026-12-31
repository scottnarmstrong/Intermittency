module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.QR.Algebra

/-! A lower bound for the tilt by a negative power of the norm of the flow (`12-spectra.tex:90`),
uniform over a compact set of tilts. -/

public section

open Matrix

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- For determinant one the tilt is at least `e^{-Bt} |Γ|^{-B}`, with one `B` for all frames and
all tilts of a compact set with rate below `d`. -/
theorem exists_tilt_exponential_lower_bound (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      qrRate d hd v hv (tiltPoint d hd v θ hθ) < d →
      ∀ (Γ O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ hG : (Γ * O).det ≠ 0, Γ.det = 1 → ∀ t : ℝ, 0 ≤ t →
        1 ≤ matrixOpNorm Γ ∧ Real.exp (-(B * t)) * matrixOpNorm Γ ^ (-B) ≤
          Real.exp (θ ⬝ᵥ (qrLog (Γ * O) hG - t • qrDrift d hd v) -
            qrRate d hd v hv (tiltPoint d hd v θ hθ) * t) := by
  obtain ⟨T, hT⟩ := hΘ.exists_bound_of_continuousOn
    (f := fun θ : Fin d → ℝ => ∑ i, |θ i|) (by fun_prop)
  let T₁ := max T 0
  have hT₁ : 0 ≤ T₁ := le_max_right _ _
  let D := ∑ i, |qrDrift d hd v i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let B := T₁ * (d - 1) + T₁ * D + d
  have hB₁ : 0 ≤ T₁ * (d - 1) := mul_nonneg hT₁ (by linarith)
  have hB₂ : 0 ≤ T₁ * D := mul_nonneg hT₁ hD
  refine ⟨B, by dsimp only [B]; linarith, fun θ hθΘ hθ hI Γ O hO hG hΓ t ht => ?_⟩
  let ℓ := Real.log (matrixOpNorm Γ)
  have hL (i : Fin d) : |qrLog (Γ * O) hG i| ≤ (d - 1) * ℓ :=
    abs_qrLog_le Γ O hO hG (by rw [hΓ, abs_one]) i
  have hℓ : 0 ≤ ℓ := by
    have h := (abs_nonneg _).trans (hL ⟨0, by omega⟩)
    exact nonneg_of_mul_nonneg_right h (by linarith)
  have hpos : 0 < matrixOpNorm Γ :=
    (Real.exp_pos _).trans_le (qrLog_exp_bounds Γ O hO hG ⟨0, by omega⟩).2
  have hθT : ∑ i, |θ i| ≤ T₁ :=
    ((le_abs_self _).trans (hT θ hθΘ)).trans (le_max_left _ _)
  have hdot (u : Fin d → ℝ) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i, |u i| ≤ b) :
      |θ ⬝ᵥ u| ≤ T₁ * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i, |θ i * u i| ≤ ∑ i, |θ i| * b := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
      _ ≤ T₁ * b := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hθT hb
  have h₁ := (abs_le.1 (hdot _ (mul_nonneg (by linarith) hℓ) hL)).1
  have h₂ := (abs_le.1 (hdot (qrDrift d hd v) hD fun i =>
    Finset.single_le_sum (f := fun i => |qrDrift d hd v i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))).2
  refine ⟨(Real.log_nonneg_iff hpos).1 hℓ, ?_⟩
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  refine Real.exp_le_exp.2 ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht
  have h₄ := mul_le_mul_of_nonneg_right hI.le ht
  have h₅ : 0 ≤ (T₁ * D + d) * ℓ := mul_nonneg (by linarith) hℓ
  have h₆ : 0 ≤ T₁ * (d - 1) * t := mul_nonneg hB₁ ht
  change -(B * t) + ℓ * -B ≤ _
  dsimp only [B]
  nlinarith

end MatrixChaos.Spectra
