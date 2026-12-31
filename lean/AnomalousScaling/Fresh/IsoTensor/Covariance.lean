module

public import Homogenization.Ambient.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Isotropic fourth-order tensors with trace-free entries and gradient columns

The linear algebra in the proof of AZ, Lemma 6.2 (`l.fr.cov`), including (`e.fr.iso`): a tensor
`M` on `ℝ^{d×d}` which is invariant under `O(d)`, has `∑_i M_{iikl} = 0` and satisfies
`M_{i₁i₂i₃i₄} = M_{i₃i₂i₁i₄}` is a multiple of the tensor `C` of AZ, Definition 3.5(c). The factor
is read off with `sum_freshC_contract`.
-/

public section

namespace AnomalousScaling.Fresh

open Homogenization Matrix

variable {d : ℕ}

/-- The invariance of a tensor under `O(d)`, applied to a signed permutation. -/
theorem isoTensor_signedPerm {M : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ a b c e,
      ∑ a', ∑ b', ∑ c', ∑ e', R a a' * R b b' * R c c' * R e e' * M a' b' c' e' = M a b c e)
    (σ : Equiv.Perm (Fin d)) {s : Fin d → ℝ} (hs : ∀ i, s i * s i = 1) (a b c e : Fin d) :
    s a * s b * s c * s e * M (σ a) (σ b) (σ c) (σ e) = M a b c e := by
  set R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => if σ i = j then s i else 0 with hR
  have hmem : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    rw [mul_apply, one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [hR, hs]
    · simp [hR, hij]
  rw [← hinv R hmem a b c e]
  simp [hR, ite_mul, mul_ite, Finset.sum_ite_eq]

/-- **Isotropy.** An `O(d)`-invariant tensor with trace-free entries and the gradient-column
symmetry is a multiple of `C`. -/
theorem isoTensor_eq_mul_freshC (hd : 2 ≤ d) {C M : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hC : ∀ i₁ i₂ i₃ i₄, C i₁ i₂ i₃ i₄ =
      (((d : ℝ) + 1) * (1 : Mat d) i₁ i₃ * (1 : Mat d) i₂ i₄
          - (1 : Mat d) i₁ i₂ * (1 : Mat d) i₃ i₄ - (1 : Mat d) i₁ i₄ * (1 : Mat d) i₂ i₃) /
        (((d : ℝ) - 1) * ((d : ℝ) + 2)))
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ a b c e,
      ∑ a', ∑ b', ∑ c', ∑ e', R a a' * R b b' * R c c' * R e e' * M a' b' c' e' = M a b c e)
    (htr : ∀ c e, ∑ i, M i i c e = 0)
    (hgrad : ∀ a b c e, M a b c e = M c b a e) :
    ∃ lam : ℝ, ∀ a b c e, M a b c e = lam * C a b c e := by
  set p : Fin d := ⟨0, by omega⟩ with hp
  set q : Fin d := ⟨1, by omega⟩ with hq
  have hpq : p ≠ q := by simp [hp, hq, Fin.ext_iff]
  -- an index which occurs an odd number of times: reflect it
  have hodd : ∀ x a b c e : Fin d,
      (if a = x then (-1 : ℝ) else 1) * (if b = x then -1 else 1) * (if c = x then -1 else 1) *
        (if e = x then -1 else 1) = -1 → M a b c e = 0 := by
    intro x a b c e h
    have := isoTensor_signedPerm hinv (Equiv.refl _) (s := fun i => if i = x then -1 else 1)
      (fun i => by split_ifs <;> norm_num) a b c e
    simp only [Equiv.refl_apply, h] at this
    linarith
  have hperm : ∀ (σ : Equiv.Perm (Fin d)) a b c e,
      M (σ a) (σ b) (σ c) (σ e) = M a b c e := by
    intro σ a b c e
    simpa using isoTensor_signedPerm hinv σ (s := fun _ => 1) (by simp) a b c e
  -- the permutations carry the entries at `p`, `q` to those at any two distinct indices
  have htwo : ∀ a b : Fin d, a ≠ b → ∃ σ : Equiv.Perm (Fin d), σ p = a ∧ σ q = b := by
    intro a b hab
    have h1 : Equiv.swap p a q ≠ a := fun h =>
      hpq ((Equiv.swap p a).injective ((Equiv.swap_apply_left p a).trans h.symm))
    refine ⟨(Equiv.swap p a).trans (Equiv.swap (Equiv.swap p a q) b), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm hab]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hdiag : ∀ a : Fin d, M a a a a = M p p p p := fun a => by
    simpa using hperm (Equiv.swap p a) p p p p
  set α₁ := M p p q q with hα₁
  set α₂ := M p q p q with hα₂
  set α₃ := M p q q p with hα₃
  -- the rotation by `π/4` in the plane of `p` and `q`
  have h45 : M p p p p = α₁ + α₂ + α₃ := by
    set r : ℝ := (Real.sqrt 2)⁻¹ with hr
    have hr2 : r * r = 1 / 2 := by
      rw [hr, ← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
    set u : Fin d → ℝ := Pi.single p r + Pi.single q r with hu
    have hsum : ∀ f : Fin d → ℝ, ∑ i, u i * f i = r * (f p + f q) := by
      intro f
      simp [hu, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul, mul_add]
    have hunit : (Pi.single p 1 : Fin d → ℝ) ⬝ᵥ Pi.single p 1 = u ⬝ᵥ u := by
      have : u ⬝ᵥ u = r * (u p + u q) := hsum u
      rw [this]
      simp [hu, hpq, hpq.symm, ← two_mul, mul_left_comm r, hr2]
    obtain ⟨R, hR⟩ := exists_orthogonalGroup_mulVec_eq _ _ hunit
    have hrow : ∀ i, R.1ᵀ p i = u i := fun i => by
      simpa [mulVec_single_one] using congrFun hR i
    have hRt : R.1ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2
    have h := hinv _ hRt p p p p
    simp only [hrow, mul_assoc, ← Finset.mul_sum, hsum] at h
    have z1 : M p p p q = 0 := hodd q _ _ _ _ (by simp [hpq])
    have z2 : M p p q p = 0 := hodd q _ _ _ _ (by simp [hpq])
    have z3 : M p q p p = 0 := hodd q _ _ _ _ (by simp [hpq])
    have z4 : M q p p p = 0 := hodd q _ _ _ _ (by simp [hpq])
    have z5 : M q q q p = 0 := hodd p _ _ _ _ (by simp [hpq.symm])
    have z6 : M q q p q = 0 := hodd p _ _ _ _ (by simp [hpq.symm])
    have z7 : M q p q q = 0 := hodd p _ _ _ _ (by simp [hpq.symm])
    have z8 : M p q q q = 0 := hodd p _ _ _ _ (by simp [hpq.symm])
    have hs : ∀ a b c e, M (Equiv.swap p q a) (Equiv.swap p q b) (Equiv.swap p q c)
        (Equiv.swap p q e) = M a b c e := hperm _
    have s0 : M q q q q = M p p p p := hdiag q
    have s1 : M q q p p = α₁ := by simpa using hs p p q q
    have s2 : M q p q p = α₂ := by simpa using hs p q p q
    have s3 : M q p p q = α₃ := by simpa using hs p q q p
    simp only [z1, z2, z3, z4, z5, z6, z7, z8, s0, s1, s2, s3, ← hα₁, ← hα₂, ← hα₃] at h
    have hr4 : r * (r * (r * r)) = 1 / 4 := by
      rw [hr2, ← mul_assoc, hr2]
      norm_num
    have h' : r * (r * (r * r)) * (2 * (M p p p p + α₁ + α₂ + α₃)) = M p p p p := by
      linear_combination h
    rw [hr4] at h'
    linarith
  -- (`e.fr.iso`)
  have hiso : ∀ a b c e, M a b c e = α₁ * ((1 : Mat d) a b * (1 : Mat d) c e)
      + α₂ * ((1 : Mat d) a c * (1 : Mat d) b e)
      + α₃ * ((1 : Mat d) a e * (1 : Mat d) b c) := by
    have h12 : ∀ a b : Fin d, a ≠ b → M a a b b = α₁ ∧ M a b a b = α₂ ∧ M a b b a = α₃ := by
      intro a b hab
      obtain ⟨σ, rfl, rfl⟩ := htwo a b hab
      exact ⟨hperm σ _ _ _ _, hperm σ _ _ _ _, hperm σ _ _ _ _⟩
    intro a b c e
    simp only [one_apply]
    by_cases hab : a = b
    · subst b
      by_cases hce : c = e
      · subst e
        by_cases hac : a = c
        · subst c
          simp [hdiag a, h45]
        · simp [hac, (h12 a c hac).1]
      · by_cases hac : a = c
        · subst c
          rw [hodd e _ _ _ _ (by simp [hce])]
          simp [hce]
        · rw [hodd c _ _ _ _ (by simp [hac, Ne.symm hce])]
          simp [hac, hce]
    · by_cases h2 : a = c ∧ b = e
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hab, (h12 a b hab).2.1]
      by_cases h3 : a = e ∧ b = c
      · obtain ⟨rfl, rfl⟩ := h3
        simp [hab, (h12 a b hab).2.2]
      have hzero : M a b c e = 0 := by
        by_cases ha : a = c ∨ a = e
        · refine hodd b _ _ _ _ ?_
          have hbc : b ≠ c := by
            rintro rfl
            exact h3 ⟨ha.resolve_left hab, rfl⟩
          have hbe : b ≠ e := by
            rintro rfl
            exact h2 ⟨ha.resolve_right hab, rfl⟩
          simp [hab, hbc.symm, hbe.symm]
        · rw [not_or] at ha
          exact hodd a _ _ _ _ (by simp [Ne.symm hab, Ne.symm ha.1, Ne.symm ha.2])
      rw [hzero]
      rcases not_and_or.1 h2 with h2 | h2 <;> rcases not_and_or.1 h3 with h3 | h3 <;>
        simp [hab, h2, h3]
  -- the trace and the gradient columns
  have htrace : (d : ℝ) * α₁ + α₂ + α₃ = 0 := by
    have h := htr p p
    simp [hiso, one_apply, Finset.sum_add_distrib] at h
    linear_combination h
  have h13 : α₁ = α₃ := by
    have h := hgrad p p q q
    rw [hiso p p q q, hiso q p p q] at h
    simpa [one_apply, hpq, hpq.symm] using h
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hα2 : α₂ = -(((d : ℝ) + 1) * α₁) := by linear_combination htrace + h13
  refine ⟨-α₁ * (((d : ℝ) - 1) * ((d : ℝ) + 2)), fun a b c e => ?_⟩
  rw [hiso, hC, ← h13, hα2]
  field_simp
  ring

end AnomalousScaling.Fresh
