module

public import AZCondensed.Prelim.AffineFit.Formula
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Mathlib.Data.Int.Interval

/-! # Telescoping approximations on nested cubes -/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped BigOperators

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem scaled_norm_le_next_cube (z y : Vec d) (j : ℤ)
    (hsub : cube z j ⊆ cube y (j + 1)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume.restrict (cube y (j + 1)))) :
    (3 : ℝ) ^ (-j) * normalizedL2On (cube z j) f ≤
      (3 : ℝ) ^ (1 + (d : ℝ) / 2) *
        ((3 : ℝ) ^ (-(j + 1)) * normalizedL2On (cube y (j + 1)) f) := by
  have hU : 0 < (volume (cube y (j + 1))).toReal := by rw [volume_cube_toReal]; positivity
  have hV : 0 < (volume (cube z j)).toReal := by rw [volume_cube_toReal]; positivity
  have hratio : (volume (cube y (j + 1))).toReal / (volume (cube z j)).toReal =
      (3 : ℝ) ^ d := by
    rw [volume_cube_toReal, volume_cube_toReal, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_one, mul_pow]
    field_simp
  have hsqrt : Real.sqrt ((3 : ℝ) ^ d) = (3 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hscale : (3 : ℝ) ^ (-j) = 3 * (3 : ℝ) ^ (-(j + 1)) := by
    calc
      (3 : ℝ) ^ (-j) = (3 : ℝ) ^ (1 + -(j + 1)) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have h := mul_le_mul_of_nonneg_left
    (normalizedL2On_le_of_subset hsub hU hV hf.integrable_sq)
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-j))
  rw [hratio, hsqrt] at h
  refine h.trans_eq ?_
  rw [hscale, Real.rpow_add three_pos, Real.rpow_one]
  ring

private theorem normalizedL2On_sub_le_insert {U : Set (Vec d)} (u f g : Vec d → ℝ)
    (hf : MemLp (fun x ↦ u x - f x) 2 (volume.restrict U))
    (hg : MemLp (fun x ↦ u x - g x) 2 (volume.restrict U)) :
    normalizedL2On U (fun x ↦ f x - g x) ≤
      normalizedL2On U (fun x ↦ u x - f x) + normalizedL2On U (fun x ↦ u x - g x) := by
  have hneg : MemLp (fun x ↦ f x - u x) 2 (volume.restrict U) := by
    have heq : (fun x ↦ f x - u x) = fun x ↦ -(u x - f x) := by funext x; ring
    rw [heq]
    exact hf.neg
  have heq : (fun x ↦ f x - g x) = fun x ↦ (f x - u x) + (u x - g x) := by
    funext x
    ring
  rw [heq]
  refine (normalizedL2On_add_le hneg hg).trans_eq ?_
  rw [normalizedL2On_sub_comm U f u]

/-- Equation (3.51) (telescoping). The harmonic approximants telescope against the top affine fit,
with the one-scale normalized L² bounds on the initial residual and all differences. -/
theorem nestedCube_approximants_telescoping (a b : ℤ) (hab : a < b)
    (z : ℤ → Vec d)
    (hsub : ∀ j k : ℤ, a ≤ j → j ≤ k → k ≤ b → cube (z j) j ⊆ cube (z k) k)
    (_hsep : ∀ j : ℤ, a < j → j ≤ b → ∀ x ∈ cube (z (j - 1)) (j - 1),
      Metric.ball x ((3 : ℝ) ^ (j - 2)) ⊆ cube (z j) j)
    (u : Vec d → ℝ) (hu : MemLp u 2 (volume.restrict (cube (z b) b)))
    (v : ℤ → Vec d → ℝ)
    (hv : ∀ j : ℤ, a < j → j ≤ b →
      MemLp (v j) 2 (volume.restrict (cube (z j) j)) ∧
        HarmonicOnNhd (v j ∘ toEuc.symm) (toEuc '' cube (z j) j))
    (hterminal : let p := affineMinimizerPair (cube (z b) b) u
      Set.EqOn (v (b + 1)) (affineEval p.1 p.2) (cube (z b) b)) :
    let D := fun j : ℤ ↦ cube (z j) j
    let p := affineMinimizerPair (D b) u
    let ell := affineEval p.1 p.2
    let r := fun j : ℤ ↦ (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ u x - v j x)
    (∀ x ∈ D a, u x = ell x + (u x - v (a + 1) x) +
      ∑ j ∈ Finset.Ioc a b, (v j x - v (j + 1) x)) ∧
    (3 : ℝ) ^ (-a) * normalizedL2On (D a) (fun x ↦ u x - v (a + 1) x) ≤
      (3 : ℝ) ^ (1 + (d : ℝ) / 2) * r (a + 1) ∧
    (∀ j : ℤ, a < j → j < b →
      (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ v j x - v (j + 1) x) ≤
        r j + (3 : ℝ) ^ (1 + (d : ℝ) / 2) * r (j + 1)) ∧
    (3 : ℝ) ^ (-b) * normalizedL2On (D b) (fun x ↦ v b x - v (b + 1) x) ≤
      r b + affineExcessScaled b (D b) u := by
  intro D p ell r
  have hres (j : ℤ) (hj : a < j) (hjb : j ≤ b) :
      MemLp (fun x ↦ u x - v j x) 2 (volume.restrict (D j)) :=
    (hu.mono_measure (Measure.restrict_mono (hsub j b hj.le hjb le_rfl) le_rfl)).sub
      (hv j hj hjb).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have ht : ∑ j ∈ Finset.Ioc a b, (v j x - v (j + 1) x) =
        v (a + 1) x - v (b + 1) x := by
      rw [Int.Ioc_eq_finset_map, Finset.sum_map]
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
      have h := Finset.sum_range_sub' (fun n : ℕ ↦ v (a + 1 + (n : ℤ)) x) (b - a).toNat
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at h
      rw [h, show a + 1 + ((b - a).toNat : ℤ) = b + 1 by omega]
    rw [ht, hterminal (hsub a b le_rfl hab.le le_rfl hx)]
    ring
  · exact scaled_norm_le_next_cube (z a) (z (a + 1)) a
      (hsub a (a + 1) le_rfl (by omega) (by omega)) _ (hres (a + 1) (by omega) (by omega))
  · intro j hj hjb
    have hnext : D j ⊆ D (j + 1) := hsub j (j + 1) hj.le (by omega) (by omega)
    have hres' := hres (j + 1) (by omega) (by omega)
    have htri := normalizedL2On_sub_le_insert u (v j) (v (j + 1)) (hres j hj hjb.le)
      (hres'.mono_measure (Measure.restrict_mono hnext le_rfl))
    have hscaled := mul_le_mul_of_nonneg_left htri (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-j))
    rw [mul_add] at hscaled
    exact hscaled.trans (add_le_add_right (scaled_norm_le_next_cube _ _ _ hnext _ hres') _)
  · have hD : D b = axisCube (fun k ↦ z b k - (3 : ℝ) ^ b / 2) ((3 : ℝ) ^ b) :=
      cube_eq_axisCube (z b) b
    have hm : MeasurableSet (D b) := hD ▸ measurableSet_axisCube _ _
    have hell : MemLp ell 2 (volume.restrict (D b)) :=
      memLp_affineEval_of_sandwich (by positivity) hm hD.le p.1 p.2
    obtain ⟨_, _, hunique, _⟩ := affineMinimizerPair_cube_formula (z b) b u hu
    have hmin : IsAffineMinimizer (D b) u p.1 p.2 :=
      isAffineMinimizer_affineMinimizerPair hunique.exists
    have hnorm : normalizedL2On (D b) (fun x ↦ v b x - v (b + 1) x) =
        normalizedL2On (D b) (fun x ↦ v b x - ell x) := by
      unfold normalizedL2On volumeAverage
      have heq : ∀ x ∈ D b, (v b x - v (b + 1) x) ^ 2 = (v b x - ell x) ^ 2 := by
        intro x hx
        rw [hterminal hx]
      rw [setIntegral_congr_fun hm heq]
    rw [hnorm]
    have htri := normalizedL2On_sub_le_insert u (v b) ell (hres b hab le_rfl) (hu.sub hell)
    have hscaled := mul_le_mul_of_nonneg_left htri (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-b))
    rw [mul_add] at hscaled
    change _ ≤ r b + (3 : ℝ) ^ (-b) * normalizedL2On (D b) (fun x ↦ u x - ell x) at hscaled
    rw [← show affineExcessRaw (D b) u = normalizedL2On (D b) (fun x ↦ u x - ell x) from hmin.symm] at hscaled
    exact hscaled

end AZCondensed.Prelim
