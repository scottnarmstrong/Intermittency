module

public import IntermittentField.Inviscid.Selection.Phi

/-!
# The cells `χ_{j,z}` of the partition of unity (07:96, Step 3)

At level `j` (cells of side `3^{-(j+1)}`; the paper's level is `j + 1`) the centres are `z = 3^{-(j+2)}(k - N)`,
`N = 3^{j+2}`, `k ∈ {0, …, 2N}^d`, and
`χ_{j,k}(x) = (φ_{j+1}(x) - φ_j(x)) ∏_i ψ(3^{j+1}(x_i - z_i))`.
-/

public section

open Homogenization Filter Topology

namespace IntermittentField

variable {d : ℕ}

/-- The centre of the `k`th cell of level `j` (cells of side `3^{-(j+1)}`). -/
@[expose] noncomputable def ivselA_center (j : ℕ) (k : Fin d → ℕ) : Vec d :=
  fun i ↦ ((k i : ℝ) - 3 ^ (j + 2)) / 3 ^ (j + 2)

/-- The cell function `χ_{j,k}`. -/
@[expose] noncomputable def ivselA_chi (j : ℕ) (k : Fin d → ℕ) (x : Vec d) : ℝ :=
  (ivselA_phi (j + 1) x - ivselA_phi j x) *
    ∏ i, ivselA_psi ((3 : ℝ) ^ (j + 1) * (x i - ivselA_center j k i))

private theorem ivselA_isBump_congr {L : ℝ} {F G : Vec d → ℝ} (h : ∀ x, F x = G x)
    (hF : ivselA_IsBump L F) : ivselA_IsBump L G := by
  have : F = G := funext h
  exact this ▸ hF

/-- `φ_j` has partial derivatives at most `C 3^j`. -/
private theorem ivselA_phi_bump {M : ℝ} (hM : ∀ s, |deriv Real.smoothTransition s| ≤ M) (j : ℕ) :
    ivselA_IsBump (d * (2 * (3 ^ j / 4 * M))) (ivselA_phi (d := d) j) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hst1 : ∀ s, |Real.smoothTransition s| ≤ 1 := fun s ↦
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg s], Real.smoothTransition.le_one s⟩
  have h3 : (0 : ℝ) < 3 ^ j := by positivity
  have hf : ∀ i : Fin d, ivselA_IsBump (3 ^ j / 4 * M)
      (fun x : Vec d ↦ Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 - x i) - 6) / 4)) := fun i ↦ by
    have := ivselA_isBump_comp hst hst1 hM i (-(3 ^ j / 4)) (((3 : ℝ) ^ j * (1 / 2) - 6) / 4)
    rw [abs_neg, abs_of_pos (by positivity)] at this
    exact ivselA_isBump_congr (fun x ↦ by congr 1; ring) this
  have hg : ∀ i : Fin d, ivselA_IsBump (3 ^ j / 4 * M)
      (fun x : Vec d ↦ Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 + x i) - 6) / 4)) := fun i ↦ by
    have := ivselA_isBump_comp hst hst1 hM i (3 ^ j / 4) (((3 : ℝ) ^ j * (1 / 2) - 6) / 4)
    rw [abs_of_pos (by positivity)] at this
    exact ivselA_isBump_congr (fun x ↦ by congr 1; ring) this
  have := ivselA_isBump_prod (s := Finset.univ) (F := fun (i : Fin d) (x : Vec d) ↦
      Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 - x i) - 6) / 4) *
        Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 + x i) - 6) / 4)) (L := 2 * (3 ^ j / 4 * M))
      fun i _ ↦ by
        have := ivselA_isBump_mul (hf i) (hg i)
        rwa [two_mul]
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- `χ_{j,k}` has partial derivatives at most `20 d M 3^j`. -/
theorem ivselA_chi_bump {M : ℝ} (hM : ∀ s, |deriv Real.smoothTransition s| ≤ M) (j : ℕ)
    (k : Fin d → ℕ) : ivselA_IsBump (20 * d * M * 3 ^ j) (ivselA_chi j k) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hst1 : ∀ s, |Real.smoothTransition s| ≤ 1 := fun s ↦
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg s], Real.smoothTransition.le_one s⟩
  have hψ : ∀ i : Fin d, ivselA_IsBump (2 * (3 ^ (j + 2) * M))
      (fun x : Vec d ↦ ivselA_psi ((3 : ℝ) ^ (j + 1) * (x i - ivselA_center j k i))) := fun i ↦ by
    have h1 := ivselA_isBump_comp hst hst1 hM i (3 ^ (j + 2)) (1 - 3 ^ (j + 2) * ivselA_center j k i)
    have h2 := ivselA_isBump_comp hst hst1 hM i (3 ^ (j + 2)) (-(3 ^ (j + 2) * ivselA_center j k i))
    rw [abs_of_pos (by positivity)] at h1 h2
    have := ivselA_isBump_sub h1 h2 (fun x ↦ Real.smoothTransition.nonneg _) (fun x ↦ Real.smoothTransition.nonneg _)
      (fun x ↦ Real.smoothTransition.le_one _) (fun x ↦ Real.smoothTransition.le_one _)
    rw [← two_mul] at this
    refine ivselA_isBump_congr (fun x ↦ ?_) this
    unfold ivselA_psi
    congr 2 <;> ring
  have hP := ivselA_isBump_prod (s := Finset.univ) (F := fun (i : Fin d) (x : Vec d) ↦
    ivselA_psi ((3 : ℝ) ^ (j + 1) * (x i - ivselA_center j k i))) (L := 2 * (3 ^ (j + 2) * M)) fun i _ ↦ hψ i
  have hΦ := ivselA_isBump_sub (ivselA_phi_bump (d := d) hM (j + 1)) (ivselA_phi_bump (d := d) hM j)
    (ivselA_phi_nonneg _) (ivselA_phi_nonneg _) (ivselA_phi_le_one _) (ivselA_phi_le_one _)
  have key := ivselA_isBump_mul hΦ hP
  simp only [Finset.card_univ, Fintype.card_fin] at key
  have := ivselA_isBump_congr (G := ivselA_chi j k) (fun x ↦ rfl) key
  convert this using 2
  ring

end IntermittentField
