module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.euclidNorm

/-! # Prefix sums and coordinates of vectors of lengths -/

public section

namespace MatrixChaos

variable {d : ℕ}

/-- A prefix sum as a sum over `Fin n`. -/
theorem sum_castLE_eq_prefixSum {n : ℕ} (hn : n ≤ d) (z : Fin d → ℝ) :
    ∑ a : Fin n, z (Fin.castLE hn a) = prefixSum n hn z :=
  Finset.sum_nbij (Fin.castLE hn) (fun a _ => by simp) (Fin.castLE_injective hn).injOn
    (fun i hi => ⟨⟨i, by simpa using hi⟩, by simp, rfl⟩) fun _ _ => rfl

theorem Spectra.prefixSum_one [NeZero d] (h : 1 ≤ d) (z : Fin d → ℝ) : prefixSum 1 h z = z 0 := by
  rw [← sum_castLE_eq_prefixSum, Fin.sum_univ_one]
  rfl

/-- A coordinate is at most the Euclidean norm. -/
theorem abs_apply_le_euclidNorm (v : Fin d → ℝ) (k : Fin d) : |v k| ≤ euclidNorm v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ k)

end MatrixChaos
