module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Model.Core.Facts

/-! # The mean of the one-shell matrix under the tilted law

Section 11, Step 1(ii). The orthogonal maps which fix the first axis leave the law of the shell and
the truncated strain unchanged. Hence the mean of the one-shell matrix of the ball under the tilted
law commutes with them, so it is diagonal with equal entries off the first axis.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh
open scoped Matrix

namespace QuenchedIntermittency.OrderTilt

variable {d : ℕ} [NeZero d]

private theorem oneShellBallSeq_conjShell {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (j : ShellField d) (r : ℕ) :
    oneShellBallSeq 0 (conjShell R j) r = matTranspose R * oneShellBallSeq 0 j r * R := by
  have hr : (0 : ℝ) < 3 ^ r := by positivity
  have hB := isDomain_oneShellBall (0 : Vec d) hr
  have hc : IsOpenBoundedConvexDomain (euclideanBall (0 : Vec d) (3 ^ r)) := by
    obtain ⟨D, hD⟩ := hB.2.1.exists_norm_le
    exact ⟨hB.1, ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy i ↦
      (norm_le_pi_norm y i).trans ((hD y hy).trans (le_max_left _ _))⟩, convex_euclideanBall _ _⟩
  have hR0 : matVecMul R (0 : Vec d) = 0 := Matrix.mulVec_zero R
  have hV : euclideanBall (0 : Vec d) (3 ^ r) =
      (fun x ↦ matVecMul R (x + 0)) ⁻¹' euclideanBall 0 (3 ^ r) := by
    ext z
    have h : vecNormSq (matVecMul R z) = vecNormSq z := by
      change R *ᵥ z ⬝ᵥ R *ᵥ z = z ⬝ᵥ z
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR, Matrix.vecMul_one]
    change vecNormSq (z - 0) < _ ↔ vecNormSq (matVecMul R (z + 0) - 0) < _
    rw [add_zero, sub_zero, sub_zero, h]
  have h := oneShellMatrix_shellPull hR 0 hc hc hV hB hB j (center_mem_euclideanBall 0 hr)
  rw [add_zero, hR0] at h
  have he : shellPull R 0 j = conjShell R j := ShellField.ext fun x ↦ by
    rw [shellPull, ShellField.translate_apply, add_zero]
  rw [he] at h
  exact h

/-- Under the exponential tilt by `K 𝖷^{(r)}`, the mean of the one-shell matrix of the ball is
diagonal, with equal diagonal entries off the first axis. -/
theorem integral_tilted_ballMatrix_eq (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) (r : ℕ) (K : ℝ) :
    let ν := ρ.toMeasure.tilted fun j ↦ K * truncatedStrain cstar r j
    (∀ a b : Fin d, a ≠ b → ∫ j, oneShellBallSeq 0 j r a b ∂ν = 0) ∧
    ∀ a b : Fin d, a ≠ 0 → b ≠ 0 →
      ∫ j, oneShellBallSeq 0 j r a a ∂ν = ∫ j, oneShellBallSeq 0 j r b b ∂ν := by
  intro ν
  obtain ⟨-, M, -, hRot, hMρ⟩ := hρ
  have hΨ (a b : Fin d) : Measurable fun j : ShellField d ↦ oneShellBallSeq 0 j r a b :=
    measurable_oneShellMatrix _ (center_mem_euclideanBall 0 (by positivity)) a b
  have hX := measurable_truncatedStrain (d := d) cstar r
  have key {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      (h00 : ∀ A : Mat d, (matTranspose R * A * R) 0 0 = A 0 0) (a b : Fin d) :
      ∫ j, oneShellBallSeq 0 j r a b ∂ν =
        ∫ j, (matTranspose R * oneShellBallSeq 0 j r * R) a b ∂ν := by
    have hinv : ρ.toMeasure.map (conjShell R) = ρ.toMeasure := by
      have h := hRot (matTranspose R) ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 (by
        simpa [matTranspose, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR))
      rwa [hMρ, show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R] at h
    have hXR (j : ShellField d) : truncatedStrain cstar r (conjShell R j) =
        truncatedStrain cstar r j := by
      simp only [truncatedStrain, oneShellBallSeq_conjShell hR, h00]
    set Z := ∫ j, Real.exp (K * truncatedStrain cstar r j) ∂ρ.toMeasure
    let F (j : ShellField d) := Real.exp (K * truncatedStrain cstar r j) / Z *
      oneShellBallSeq 0 j r a b
    have hF : Measurable F := ((hX.const_mul K).exp.div_const _).mul (hΨ a b)
    rw [integral_tilted, integral_tilted]
    change ∫ j, F j ∂ρ.toMeasure = _
    rw [← hinv, integral_map (measurable_conjShell R).aemeasurable (by
      rw [hinv]; exact hF.aestronglyMeasurable), hinv]
    simp only [F, hXR, oneShellBallSeq_conjShell hR, smul_eq_mul]
    rfl
  refine ⟨fun a b hab ↦ ?_, fun a b ha hb ↦ ?_⟩
  · obtain ⟨c, hc0, hc⟩ : ∃ c : Fin d, c ≠ 0 ∧ (c = a ∧ c ≠ b ∨ c ≠ a ∧ c = b) := by
      by_cases ha : a = 0
      · exact ⟨b, fun h ↦ hab (ha.trans h.symm), .inr ⟨hab.symm, rfl⟩⟩
      · exact ⟨a, ha, .inl ⟨rfl, hab⟩⟩
    let s : Fin d → ℝ := fun i ↦ if i = c then -1 else 1
    have hs (i : Fin d) : s i * s i = 1 := by
      by_cases h : i = c <;> simp [s, h]
    have hconj (A : Mat d) (i k : Fin d) :
        (matTranspose (Matrix.diagonal s) * A * Matrix.diagonal s) i k = s i * A i k * s k := by
      rw [Matrix.mul_diagonal, matTranspose, Matrix.diagonal_transpose, Matrix.diagonal_mul]
    have h := key (R := Matrix.diagonal s) ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 (by
      simp [hs])) (fun A ↦ by
        rw [hconj]
        simp [s, hc0.symm]) a b
    have hsab : s a * s b = -1 := by
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp only [s, ite_eq_left h₁.symm, ite_eq_right h₂.symm, mul_one]
      · simp only [s, ite_eq_left h₂.symm, ite_eq_right h₁.symm, one_mul]
    have h' : ∫ j, (matTranspose (Matrix.diagonal s) * oneShellBallSeq 0 j r *
        Matrix.diagonal s) a b ∂ν = -∫ j, oneShellBallSeq 0 j r a b ∂ν := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun j ↦ (hconj _ a b).trans ?_)
      linear_combination oneShellBallSeq 0 j r a b * hsab
    linarith only [h, h']
  · let σ := Equiv.swap a b
    let R : Mat d := (1 : Mat d).submatrix id σ
    have hconj (A : Mat d) (i k : Fin d) :
        (matTranspose R * A * R) i k = A (σ i) (σ k) := by
      simp [R, matTranspose, Matrix.mul_apply, Matrix.one_apply]
    have h := key (R := R) ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2 (by
      ext i k
      have := hconj 1 i k
      rw [Matrix.mul_one] at this
      refine Eq.trans ?_ (this.trans ?_)
      · simp [matTranspose]
      · simp [Matrix.one_apply])) (fun A ↦ by
        rw [hconj, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]) a a
    simpa only [hconj, σ, Equiv.swap_apply_left] using h

end QuenchedIntermittency.OrderTilt
