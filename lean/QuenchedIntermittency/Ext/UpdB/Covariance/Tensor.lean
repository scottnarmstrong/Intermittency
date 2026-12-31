module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Fresh.IsoTensor.Covariance
import Mathlib.Tactic.Linarith

/-!
# Isotropic fourth-order tensors, antisymmetric in each pair of indices

The linear algebra of Step D1 (`sections/13-bshells.tex:173`): an `O(d)`-invariant tensor which is
antisymmetric in its first and in its last two indices is a multiple of
`δ_{ac}δ_{be} - δ_{ae}δ_{bc}`.
-/

public section

open Homogenization

namespace QuenchedIntermittency.Covariance

variable {d : ℕ}

/-- An `O(d)`-invariant tensor `T`, antisymmetric in each pair of indices, is
`T_{pqpq} (δ_{ac}δ_{be} - δ_{ae}δ_{bc})` for any `p ≠ q`. -/
theorem skewIsoTensor_eq {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ a b c e,
      ∑ a', ∑ b', ∑ c', ∑ e', R a a' * R b b' * R c c' * R e e' * T a' b' c' e' = T a b c e)
    (hl : ∀ a b c e, T b a c e = -T a b c e) (hr : ∀ a b c e, T a b e c = -T a b c e)
    {p q : Fin d} (hpq : p ≠ q) (a b c e : Fin d) :
    T a b c e = T p q p q *
      ((if a = c then 1 else 0) * (if b = e then 1 else 0) -
        (if a = e then 1 else 0) * (if b = c then 1 else 0)) := by
  have hflip (x a b c e : Fin d)
      (h : (if a = x then (-1 : ℝ) else 1) * (if b = x then -1 else 1) *
        (if c = x then -1 else 1) * (if e = x then -1 else 1) = -1) : T a b c e = 0 := by
    have := AnomalousScaling.Fresh.isoTensor_signedPerm hinv 1
      (s := fun i ↦ if i = x then -1 else 1) (fun i ↦ by split_ifs <;> norm_num) a b c e
    simp only [Equiv.Perm.one_apply, h] at this
    linarith
  have hswap (x y a b c e : Fin d) :
      T (Equiv.swap x y a) (Equiv.swap x y b) (Equiv.swap x y c) (Equiv.swap x y e) =
        T a b c e := by
    simpa using AnomalousScaling.Fresh.isoTensor_signedPerm hinv (Equiv.swap x y)
      (s := fun _ ↦ 1) (by simp) a b c e
  have hp (b : Fin d) (hb : b ≠ p) : T p b p b = T p q p q := by
    have := hswap q b p q p q
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq hb.symm] at this
  have hdiag (a b : Fin d) (hab : a ≠ b) : T a b a b = T p q p q := by
    have := hswap p a a b a b
    rw [Equiv.swap_apply_right] at this
    rw [← this]
    refine hp _ fun h ↦ hab ?_
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h.symm
  by_cases hab : a = b
  · subst b
    have := hl a a c e
    rw [show T a a c e = 0 by linarith]
    ring
  by_cases hce : c = e
  · subst e
    have := hr a b c c
    rw [show T a b c c = 0 by linarith]
    ring
  by_cases h1 : a = c
  · subst c
    by_cases h2 : b = e
    · subst e
      simp [hdiag a b hab, hab]
    · rw [hflip b a b a e (by simp [hab, Ne.symm h2])]
      simp [h2, hce]
  by_cases h3 : a = e
  · subst e
    by_cases h4 : b = c
    · subst c
      rw [hr a b a b, hdiag a b hab]
      simp [hab]
    · rw [hflip b a b c a (by simp [hab, Ne.symm h4])]
      simp [h1, h4]
  · rw [hflip a a b c e (by simp [Ne.symm hab, Ne.symm h1, Ne.symm h3])]
    simp [h1, h3]

end QuenchedIntermittency.Covariance
