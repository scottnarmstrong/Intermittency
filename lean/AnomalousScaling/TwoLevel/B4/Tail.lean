module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Sum of the error profiles along a remainder chain

The weighted geometric term in `Π_s` is summable. The constant
`√γ` term is summed over the finite chain, whose scales span at most
`N_* h`. This yields the tail used at AZ 09:570.
-/

public section

namespace AnomalousScaling.TwoLevel

/-- The sum of the above-cutoff error profiles at scales in `(L-5,m]` and
strictly above `c`. For chains (1) and (2) the decay exponent is `c_H`.
Taking `L = c` also bounds the full profile sum for chain (3). -/
theorem exists_twoRem_profile_sum_le {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c L m : ℤ) (h Nstar : ℕ) (γ : ℝ),
      c ≤ L → m - c ≤ (Nstar : ℤ) * h →
      let J := Finset.Ioc (max c (L - 5)) m
      ∑ j ∈ J, ((1 + ((j - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((j - c : ℤ) : ℝ)) +
        Real.sqrt γ) ≤
          C * ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((L - c : ℤ) : ℝ))) +
            (Nstar : ℝ) * h * Real.sqrt γ := by
  let r : ℝ := (3 : ℝ) ^ (-a)
  have hr0 : 0 < r := Real.rpow_pos_of_pos three_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  let f (n : ℕ) : ℝ := (1 + n) * r ^ n
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hf : Summable f := by
    have H := (summable_geometric_of_lt_one hr0.le hr1).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0.le]))
    simpa only [f, pow_one, add_mul, one_mul] using H
  let S := ∑' n, f n
  have hS : 1 ≤ S := by simpa [f] using (hf.sum_le_tsum {0} fun n _ ↦ hf0 n)
  let A : ℝ := (3 : ℝ) ^ (5 * a)
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨A * S, hA.trans (le_mul_of_one_le_right (zero_le_one.trans hA) hS), ?_⟩
  intro c L m h Nstar γ hc hm J
  let u := max c (L - 5)
  let t (j : ℤ) := (j - u).toNat
  let b := ((L - c : ℤ) : ℝ)
  let b₀ := ((u - c : ℤ) : ℝ)
  have hb₀ : b₀ ≤ b := by
    dsimp [b₀, b, u]
    exact_mod_cast (show max c (L - 5) - c ≤ L - c by omega)
  have hb₀' : b ≤ b₀ + 5 := by
    dsimp [b₀, b, u]
    exact_mod_cast (show L - c ≤ max c (L - 5) - c + 5 by omega)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact_mod_cast sub_nonneg.2 hc
  have hterm (j : ℤ) (hj : j ∈ J) :
      (1 + ((j - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((j - c : ℤ) : ℝ)) ≤
        (A * ((1 + b) * (3 : ℝ) ^ (-a * b))) * f (t j) := by
    have huj : u ≤ j := (Finset.mem_Ioc.1 hj).1.le
    have hjc : ((j - c : ℤ) : ℝ) = b₀ + (t j : ℝ) := by
      dsimp only [b₀]
      exact_mod_cast (show j - c = u - c + (t j : ℤ) by
        dsimp only [t]
        rw [Int.toNat_of_nonneg (sub_nonneg.2 huj)]
        omega)
    rw [hjc, show f (t j) = (1 + (t j : ℝ)) * r ^ t j from rfl, show r ^ t j = (3 : ℝ) ^ (-a * (t j : ℝ)) from
      (Real.rpow_mul_natCast three_pos.le _ _).symm]
    have hlin : 1 + (b₀ + (t j : ℝ)) ≤ (1 + b) * (1 + (t j : ℝ)) := by
      nlinarith only [hb₀, mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (t j))]
    have hpow : (3 : ℝ) ^ (-a * b₀) ≤ A * (3 : ℝ) ^ (-a * b) := by
      rw [← Real.rpow_add three_pos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hb₀' ha.le]
    rw [mul_add, Real.rpow_add three_pos]
    calc
      _ ≤ ((1 + b) * (1 + (t j : ℝ))) *
          ((A * (3 : ℝ) ^ (-a * b)) * (3 : ℝ) ^ (-a * (t j : ℝ))) :=
        mul_le_mul hlin (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hinj : Set.InjOn t (↑J : Set ℤ) := by
    intro i hi j hj hij
    have hi' := (Finset.mem_Ioc.1 (show i ∈ J from hi)).1
    have hj' := (Finset.mem_Ioc.1 (show j ∈ J from hj)).1
    change u < i at hi'
    change u < j at hj'
    dsimp [t] at hij
    omega
  have hsum : ∑ j ∈ J, f (t j) ≤ S := by
    classical
    rw [← Finset.sum_image hinj]
    exact hf.sum_le_tsum _ (fun n _ ↦ hf0 n)
  have hcard : (J.card : ℝ) ≤ (Nstar : ℝ) * h := by
    dsimp [J]
    rw [Int.card_Ioc]
    exact_mod_cast (show (m - max c (L - 5)).toNat ≤ Nstar * h by
      rw [← Int.ofNat_le]
      push_cast
      have hn : (0 : ℤ) ≤ (Nstar : ℤ) * h := by positivity
      omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ j ∈ J, (A * ((1 + b) * (3 : ℝ) ^ (-a * b))) * f (t j) := Finset.sum_le_sum hterm
    _ ≤ (A * ((1 + b) * (3 : ℝ) ^ (-a * b))) * S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The parameter set of shell factors, counting each chain with its own cubes,
has the cardinality bound in 09:566. -/
theorem twoRem_shellPair_card_le (c L' L m : ℤ)
    (hc : c ≤ L') (hL : L' + 6 ≤ L) (hm : L ≤ m) :
    (((Finset.Ioc (L - 5) m).card + (Finset.Ioc (L - 5) L).card +
      (Finset.Ioc L' (L - 5)).card) * (Finset.Ioc c m).card : ℕ) ≤
        3 * (1 + (m - c).toNat) ^ 2 := by
  simp only [Int.card_Ioc]
  have h₁ : (m - (L - 5)).toNat ≤ (m - c).toNat := by omega
  have h₂ : (L - (L - 5)).toNat ≤ (m - c).toNat := by omega
  have h₃ : (L - 5 - L').toNat ≤ (m - c).toNat := by omega
  calc
    _ ≤ (3 * (m - c).toNat) * (m - c).toNat := Nat.mul_le_mul_right _ (by omega)
    _ = 3 * (m - c).toNat ^ 2 := by ring
    _ ≤ _ := by gcongr; exact Nat.le_add_left _ _


end AnomalousScaling.TwoLevel
