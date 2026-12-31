module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Ambient.Euclidean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring

/-! A finite unit net inside the axis cube for the supremum in Lemma 5.9(a). -/

public section

open Homogenization

namespace AnomalousScaling.Prelim.Shell

/-- An axis cube admits an interior unit net with at most
`(d+2)^d(1+S)^d` points. -/
theorem exists_shellUnitNet (d : ℕ) [NeZero d] (b : Vec d) {S : ℝ} (hS : 0 < S) :
    ∃ N : Finset (axisCube b S), N.Nonempty ∧
      (N.card : ℝ) ≤ ((d : ℝ) + 2) ^ d * (1 + S) ^ d ∧
      ∀ x : axisCube b S, ∃ y ∈ N, euclideanDist x.val y.val ≤ 1 := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let n : ℕ := ⌈S * d⌉₊ + 1
  let t : ℝ := S / n
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have ht : 0 < t := div_pos hS hn
  have htn : (n : ℝ) * t = S := by dsimp [t]; field_simp
  have hnt : S ≤ (n : ℝ) / d := by
    refine (le_div_iff₀ hd).2 ((Nat.le_ceil _).trans ?_)
    dsimp only [n]
    push_cast
    linarith
  let e (j : Fin d → Fin n) : axisCube b S :=
    ⟨fun i ↦ b i + ((j i).val + (1 / 2 : ℝ)) * t, fun i _ ↦ by
      have h := (j i).isLt
      have hlt : ((j i).val : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
      have h0 : (0 : ℝ) < (j i).val + (1 / 2 : ℝ) := by positivity
      have hupper : ((j i).val + (1 / 2 : ℝ)) * t < (n : ℝ) * t :=
        mul_lt_mul_of_pos_right (by linarith only [hlt]) ht
      refine ⟨lt_add_of_pos_right _ (mul_pos h0 ht), ?_⟩
      change b i + ((j i).val + (1 / 2 : ℝ)) * t < b i + S
      linarith only [hupper, htn]⟩
  let N := Finset.univ.image e
  have hN : N.Nonempty := by
    have j : Fin n := ⟨0, by dsimp [n]; omega⟩
    exact ⟨e (fun _ ↦ j), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨N, hN, ?_, ?_⟩
  · have hc : N.card ≤ n ^ d := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    refine (show (N.card : ℝ) ≤ (n : ℝ) ^ d by exact_mod_cast hc).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ hn.le ?_ _
    have hceil := Nat.ceil_lt_add_one ((mul_pos hS hd).le)
    dsimp only [n]
    push_cast
    nlinarith only [hceil, hS.le, hd.le]
  · intro x
    have hcoord (i : Fin d) : 0 < x.val i - b i ∧ x.val i - b i < S := by
      have hi := x.property i (Set.mem_univ i)
      exact ⟨sub_pos.2 hi.1, sub_lt_iff_lt_add'.2 hi.2⟩
    let j (i : Fin d) : Fin n :=
      ⟨⌊(x.val i - b i) / t⌋₊,
        Nat.floor_lt (div_nonneg (hcoord i).1.le ht.le) |>.2
          ((div_lt_iff₀ ht).2 ((hcoord i).2.trans_eq htn.symm))⟩
    refine ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hpt (i : Fin d) : ‖(x.val - (e j).val) i‖ ≤ t := by
      have h₀ := Nat.floor_le (div_nonneg (hcoord i).1.le ht.le)
      have h₁ := Nat.lt_floor_add_one ((x.val i - b i) / t)
      change ((j i).val : ℝ) ≤ (x.val i - b i) / t at h₀
      change (x.val i - b i) / t < ((j i).val : ℝ) + 1 at h₁
      have hr := (le_div_iff₀ ht).1 h₀
      have hl := (div_lt_iff₀ ht).1 h₁
      rw [Real.norm_eq_abs]
      change |x.val i - (b i + ((j i).val + (1 / 2 : ℝ)) * t)| ≤ t
      exact abs_le.2 ⟨by linarith only [hr, ht], by linarith only [hl, ht]⟩
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
    have h := (pi_norm_le_iff_of_nonneg ht.le).2 hpt
    refine (mul_le_mul_of_nonneg_left h hd.le).trans ?_
    dsimp only [t]
    rw [← mul_div_assoc, div_le_one₀ hn]
    exact (mul_comm (d : ℝ) S).le.trans ((le_div_iff₀ hd).1 hnt)

end AnomalousScaling.Prelim.Shell
