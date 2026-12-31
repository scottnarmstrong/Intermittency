module

public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Orthogonal symmetries of a second-moment tensor

Coordinate reflections and permutations reduce the entries to four patterns.
A rotation in a coordinate plane gives the relation between their values.
-/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem permute_covTensor
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    (σ : Equiv.Perm (Fin d)) (i j k l : Fin d) :
    covTensor P G (σ i) (σ j) (σ k) (σ l) = covTensor P G i j k l := by
  let R := σ.permMatrix ℝ
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    change σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hentry (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (R * M * Rᵀ) i j = M (σ i) (σ j) := by
    change (σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ) i j = _
    rw [Matrix.transpose_permMatrix]
    simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
      PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def, Equiv.symm_symm, Matrix.submatrix_apply, id_eq]
  have h := congrFun (congrFun (congrFun (congrFun (hinv R hR) i) j) k) l
  simpa only [covTensor, hentry] using h

private theorem exists_perm_apply_pair {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin d), σ a = i ∧ σ b = j := by
  let τ := Equiv.swap a i
  have ha : τ a = i := Equiv.swap_apply_left a i
  have hb : τ b ≠ i := fun h => hab (τ.injective (ha.trans h.symm))
  refine ⟨τ.trans (Equiv.swap (τ b) j), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (τ b) j (τ a) = i
  rw [ha, Equiv.swap_apply_of_ne_of_ne hb.symm hij]

private theorem covTensor_zero_of_reflection
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    (n i j k l : Fin d)
    (hodd : (if i = n then (-1 : ℝ) else 1) * (if j = n then -1 else 1) *
      (if k = n then -1 else 1) * (if l = n then -1 else 1) = -1) :
    covTensor P G i j k l = 0 := by
  let s : Fin d → ℝ := fun m => if m = n then -1 else 1
  let R := Matrix.diagonal s
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    change Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin d) ℝ
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal',
      ← Matrix.diagonal_one]
    congr 1
    funext m
    by_cases hm : m = n <;> simp [s, hm]
  have hentry (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d) :
      (R * M * Rᵀ) u v = s u * s v * M u v := by
    change (Matrix.diagonal s * M * (Matrix.diagonal s)ᵀ) u v = _
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have h := congrFun (congrFun (congrFun (congrFun (hinv R hR) i) j) k) l
  have hprod (ω : Ω) : (R * G ω * Rᵀ) i j * (R * G ω * Rᵀ) k l =
      (-1) * (G ω i j * G ω k l) := by
    rw [hentry, hentry]
    calc
      _ = (s i * s j * s k * s l) * (G ω i j * G ω k l) := by ring
      _ = _ := by rw [show s i * s j * s k * s l = -1 from hodd]
  simp only [covTensor, hprod, neg_one_mul, integral_neg] at h
  change (∫ ω, G ω i j * G ω k l ∂P) = 0
  linarith only [h]

private theorem exists_planeRotation {a b : Fin d} (hab : a ≠ b) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ M : Matrix (Fin d) (Fin d) ℝ,
        (R * M * Rᵀ) a a = (M a a + M a b + M b a + M b b) / 2 := by
  let c := Real.sqrt (1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i =>
    if i = a then Pi.single a c + Pi.single b c
    else if i = b then Pi.single a (-c) + Pi.single b c
    else Pi.single i 1
  have hrow (i : Fin d) : R i =
      if i = a then Pi.single a c + Pi.single b c
      else if i = b then Pi.single a (-c) + Pi.single b c
      else Pi.single i 1 := rfl
  refine ⟨R, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    change R i ⬝ᵥ R j = (1 : Matrix (Fin d) (Fin d) ℝ) i j
    rw [hrow i, hrow j, Matrix.one_apply]
    split_ifs with hia hib hja hjb hij <;>
      simp_all [Pi.single_apply, eq_comm] <;> nlinarith only [hc]
  · intro M
    have ha : R a = Pi.single a c + Pi.single b c := by simp [hrow]
    have hmul (j : Fin d) : (R * M) a j = c * M a j + c * M b j := by
      change R a ⬝ᵥ (fun i => M i j) = _
      rw [ha, add_dotProduct, single_dotProduct, single_dotProduct]
    change (R * M) a ⬝ᵥ R a = _
    rw [ha, dotProduct_add, dotProduct_single, dotProduct_single, hmul, hmul]
    calc
      _ = c ^ 2 * (M a a + M a b + M b a + M b b) := by ring
      _ = _ := by rw [hc]; ring

private theorem covTensor_pair_comm (i j k l : Fin d) :
    covTensor P G i j k l = covTensor P G k l i j := by
  simp only [covTensor, mul_comm (G _ i j)]

private theorem integral_tensor_sum_mul_sum {ι : Type*} [Fintype ι]
    (hG : IsCentredL2 P G) (r s : ι → Fin d) :
    (∫ ω, (∑ i, G ω (r i) (s i)) * (∑ j, G ω (r j) (s j)) ∂P) =
      ∑ i, ∑ j, covTensor P G (r i) (s i) (r j) (s j) := by
  have hint (i j : ι) : Integrable (fun ω => G ω (r i) (s i) * G ω (r j) (s j)) P :=
    (hG (r i) (s i)).1.integrable_mul (hG (r j) (s j)).1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint i j)

private theorem covTensor_plane_relation (hG : IsCentredL2 P G)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    {a b : Fin d} (hab : a ≠ b) :
    covTensor P G a a a a =
      covTensor P G a b a b + covTensor P G a b b a + covTensor P G a a b b := by
  let T := covTensor P G
  have hswap (i j k l : Fin d) :
      T (Equiv.swap a b i) (Equiv.swap a b j) (Equiv.swap a b k) (Equiv.swap a b l) =
        T i j k l := permute_covTensor hinv _ i j k l
  have hdiag : T b b b b = T a a a a := by
    simpa only [Equiv.swap_apply_left] using hswap a a a a
  have hoff : T b a b a = T a b a b := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using hswap a b a b
  have h₁ : T a a a b = 0 := covTensor_zero_of_reflection hinv b a a a b (by simp [hab])
  have h₂ : T a a b a = 0 := covTensor_zero_of_reflection hinv b a a b a (by simp [hab])
  have h₃ : T a b b b = 0 := covTensor_zero_of_reflection hinv a a b b b (by simp [hab.symm])
  have h₄ : T b a b b = 0 := covTensor_zero_of_reflection hinv a b a b b (by simp [hab.symm])
  obtain ⟨R, hR, hentry⟩ := exists_planeRotation hab
  have h := congrFun (congrFun (congrFun (congrFun (hinv R hR) a) a) a) a
  let r : Fin 4 → Fin d := ![a, a, b, b]
  let s : Fin 4 → Fin d := ![a, b, a, b]
  have hsum (ω : Ω) : (R * G ω * Rᵀ) a a * (R * G ω * Rᵀ) a a =
      (1 / 4) * ((∑ i, G ω (r i) (s i)) * (∑ j, G ω (r j) (s j))) := by
    rw [hentry]
    simp [r, s, Fin.sum_univ_four]
    ring
  change (∫ ω, (R * G ω * Rᵀ) a a * (R * G ω * Rᵀ) a a ∂P) = T a a a a at h
  simp only [hsum, integral_const_mul, integral_tensor_sum_mul_sum hG] at h
  change (1 / 4) * (∑ i, ∑ j, T (r i) (s i) (r j) (s j)) = T a a a a at h
  have hcomm (i j k l : Fin d) : T i j k l = T k l i j := covTensor_pair_comm i j k l
  simp [r, s, Fin.sum_univ_four, hdiag, hoff, h₁, h₂, h₃, h₄,
    hcomm a b a a, hcomm b a a a, hcomm b b a a, hcomm b a a b,
    hcomm b b a b, hcomm b b b a] at h
  change T a a a a = _
  linarith only [h]

private theorem index_has_singleton_of_no_pairing {ι : Type*} {i j k l : ι}
    (h₁ : ¬ (i = k ∧ j = l)) (h₂ : ¬ (i = l ∧ j = k))
    (h₃ : ¬ (i = j ∧ k = l)) :
    (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨ (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨
      (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨ (l ≠ i ∧ l ≠ j ∧ l ≠ k) := by
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    simp_all [ne_comm]

/-- An orthogonally invariant second-moment tensor has three Kronecker-delta coefficients,
read from any pair of distinct coordinates. -/
theorem covTensor_three_coefficients (hG : IsCentredL2 P G)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    {a b : Fin d} (hab : a ≠ b) (i j k l : Fin d) :
    covTensor P G i j k l =
      covTensor P G a b a b * (if i = k ∧ j = l then 1 else 0) +
      covTensor P G a b b a * (if i = l ∧ j = k then 1 else 0) +
      covTensor P G a a b b * (if i = j ∧ k = l then 1 else 0) := by
  by_cases h₁ : i = k ∧ j = l
  · rcases h₁ with ⟨rfl, rfl⟩
    by_cases hij : i = j
    · subst j
      have h := permute_covTensor hinv (Equiv.swap a i) a a a a
      simp only [Equiv.swap_apply_left] at h
      simpa only [true_and, ite_true, mul_one] using h.trans (covTensor_plane_relation hG hinv hab)
    · obtain ⟨σ, ha, hb⟩ := exists_perm_apply_pair hab hij
      simpa [ha, hb, hij, Ne.symm hij] using permute_covTensor hinv σ a b a b
  · by_cases h₂ : i = l ∧ j = k
    · rcases h₂ with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h => h₁ ⟨h, h.symm⟩
      obtain ⟨σ, ha, hb⟩ := exists_perm_apply_pair hab hij
      simpa [ha, hb, hij, Ne.symm hij] using permute_covTensor hinv σ a b b a
    · by_cases h₃ : i = j ∧ k = l
      · rcases h₃ with ⟨rfl, rfl⟩
        have hik : i ≠ k := fun h => h₁ ⟨h, h⟩
        obtain ⟨σ, ha, hb⟩ := exists_perm_apply_pair hab hik
        simpa [ha, hb, hik] using permute_covTensor hinv σ a a b b
      · simp only [h₁, h₂, h₃, ite_false, mul_zero, add_zero]
        rcases index_has_singleton_of_no_pairing h₁ h₂ h₃ with
          ⟨hij, hik, hil⟩ | ⟨hji, hjk, hjl⟩ | ⟨hki, hkj, hkl⟩ | ⟨hli, hlj, hlk⟩
        · exact covTensor_zero_of_reflection hinv i i j k l (by simp [hij.symm, hik.symm, hil.symm])
        · exact covTensor_zero_of_reflection hinv j i j k l (by simp [hji.symm, hjk.symm, hjl.symm])
        · exact covTensor_zero_of_reflection hinv k i j k l (by simp [hki.symm, hkj.symm, hkl.symm])
        · exact covTensor_zero_of_reflection hinv l i j k l (by simp [hli.symm, hlj.symm, hlk.symm])

end MatrixChaos.Tensor
