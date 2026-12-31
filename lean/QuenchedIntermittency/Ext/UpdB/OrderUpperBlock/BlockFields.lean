module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterColumn
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ShellDrift
import AnomalousScaling.Prelim.CountGeo.ShellBounds

/-! # The fields of one block

The paragraph "Fields" of Step 5d of Section 11 (`sections/12-order.tex:201–204`): on
`x + □_l`, `l = r + K`, the drift of the shells above `r` is bounded by `C(K) Π_l^{1/2}`, and the
drift of the shells above `l` by the column `b`. The shells are not centred, since only
their drift is used.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The shells on `x + □_l` against their normalized sizes. -/
theorem shells_deriv_le {γ : ℝ} {ω : ℤ → ShellField d} {x : Vec d} {l : ℤ}
    (hfin : ∀ k, countZeta γ ∅ ω x l k ≠ ∞) (I : Finset ℤ) {y : Vec d} (hy : y ∈ cube x l) :
    ∑ k ∈ I, matrixOperatorNorm (ω k y) ≤
        ∑ k ∈ I, (3 : ℝ) ^ (γ * k) * (countZeta γ ∅ ω x l k).toReal ∧
      ∑ k ∈ I, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤
        ∑ k ∈ I, (3 : ℝ) ^ (γ * k - k) * (countZeta γ ∅ ω x l k).toReal ∧
      ∑ k ∈ I, ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤
        ∑ k ∈ I, (3 : ℝ) ^ (γ * k - 2 * k) * (countZeta γ ∅ ω x l k).toReal := by
  have h (k : ℤ) := countShellSup_bounds (γ := γ) (k := k) (V := cube x l) (j := ω k)
    (ζ := (countZeta γ ∅ ω x l k).toReal) ENNReal.toReal_nonneg
    (by rw [ENNReal.ofReal_toReal (hfin k), countZeta, pathCentre_empty]) hy
  exact ⟨Finset.sum_le_sum fun k _ ↦ (h k).1, Finset.sum_le_sum fun k _ ↦ (h k).2.1,
    Finset.sum_le_sum fun k _ ↦ (h k).2.2⟩

private theorem sqrt_nine_mul (P : ℝ) : Real.sqrt (9 * P) = 3 * Real.sqrt P := by
  rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]

/-- The derivative sums of all shells above `r`, on the scale `l = r + K`. -/
private theorem upper_sums_le {s γ σ c : ℝ} (hγ : 0 < γ) (hs : s ≤ 1 / 4) (hγs : γ ≤ s)
    (hσ : 0 < σ) (hc : 0 ≤ c) {r : ℤ} (hrσ : σ⁻¹ * (3 : ℝ) ^ (γ * r) ≤ c * Real.sqrt γ)
    (ω : ℤ → ShellField d) (x : Vec d) (K : ℕ) (hK : 2 ≤ K) (m : ℤ)
    (htop : countPsiS s γ ∅ ω x (r + K) ≠ ∞) :
    let ζ : ℤ → ℝ := fun k ↦ (countZeta γ ∅ ω x (r + K) k).toReal
    let B := σ * (378 * 27 ^ K * c * Real.sqrt (countPsiS s γ ∅ ω x (r + K)).toReal)
    ∑ k ∈ Finset.Ioc r m, (3 : ℝ) ^ (γ * k - k) * ζ k ≤ B * (3 : ℝ) ^ (-(r + K : ℤ)) ∧
      ∑ k ∈ Finset.Ioc r m, (3 : ℝ) ^ (γ * k - 2 * k) * ζ k ≤
        B * (3 : ℝ) ^ (-(2 * (r + K : ℤ))) := by
  intro ζ B
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have hζ (k : ℤ) : 0 ≤ ζ k := ENNReal.toReal_nonneg
  have hs₀ : 0 < s := hγ.trans_le hγs
  let S₁ := ∑ k ∈ Finset.Ioc r m, (3 : ℝ) ^ (γ * k - k) * ζ k
  let S₂ := ∑ k ∈ Finset.Ioc r m, (3 : ℝ) ^ (γ * k - 2 * k) * ζ k
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (hζ k)
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (hζ k)
  let R := Real.sqrt (countPsiS s γ ∅ ω x (r + (n + 2 : ℕ))).toReal
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h := countK_sum_le_s s hγ hs hγs (l := r + (n + 2 : ℕ)) (l' := r + 2) (by omega) m hζ
    (countZeta_cauchySchwarz s hγ ω x _ htop).2
  rw [add_sub_cancel_right, sqrt_nine_mul] at h
  change Real.sqrt γ * ((3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ))) *
    ((3 : ℝ) ^ (r + 2) * S₁ + (3 : ℝ) ^ (2 * (r + 2)) * S₂)) ≤ _ * (3 * R) at h
  -- the ratio of the diffusivity
  have hσ' : σ⁻¹ ≤ 3 * c * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ)))) := by
    have e : (1 : ℝ) = (3 : ℝ) ^ (γ * r) * (3 : ℝ) ^ (2 * γ) *
        (3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ))) := by
      rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_zero 3]
      congr 1
      push_cast
      ring
    have h2 : (3 : ℝ) ^ (2 * γ) ≤ 3 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show 2 * γ ≤ 1 by linarith only [hs, hγs])).trans_eq (Real.rpow_one 3)
    have hq : 0 ≤ (3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ))) := Real.rpow_nonneg zero_le_three _
    calc σ⁻¹ = (σ⁻¹ * (3 : ℝ) ^ (γ * r)) * (3 : ℝ) ^ (2 * γ) *
          (3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ))) := by
          rw [mul_assoc, mul_assoc, ← mul_assoc ((3 : ℝ) ^ (γ * r)), ← e, mul_one]
      _ ≤ (c * Real.sqrt γ) * 3 * (3 : ℝ) ^ (-(γ * ((r + 2 : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hrσ h2 (Real.rpow_nonneg zero_le_three _)
            (mul_nonneg hc (Real.sqrt_nonneg _))) hq
      _ = _ := by ring
  have hw : (3 : ℝ) ^ (s * (((r + (n + 2 : ℕ) : ℤ) : ℝ) - ((r + 2 : ℤ) : ℝ))) ≤ 3 ^ n := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have h' : σ⁻¹ * ((3 : ℝ) ^ (r + 2) * S₁ + (3 : ℝ) ^ (2 * (r + 2)) * S₂) ≤
      378 * c * 3 ^ n * R := by
    have hT : 0 ≤ (3 : ℝ) ^ (r + 2) * S₁ + (3 : ℝ) ^ (2 * (r + 2)) * S₂ := by positivity
    refine (mul_le_mul_of_nonneg_right hσ' hT).trans ?_
    have t₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * c by positivity)
    have t₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 378 * c * R by positivity)
    linarith only [t₁, t₂]
  have hz (e : ℤ) : (0 : ℝ) < 3 ^ e := zpow_pos three_pos e
  have hsplit := inv_mul_le_iff₀ hσ |>.1 h'
  have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hBn : 0 ≤ σ * (378 * c * 3 ^ n * R) := by positivity
  have p27 : (27 : ℝ) ^ (n + 2) = 729 * (3 ^ n * (3 ^ n * 3 ^ n)) := by
    rw [← mul_pow, ← mul_pow, pow_add]
    norm_num
    ring
  have hn₀ : (0 : ℝ) < 3 ^ n := by positivity
  constructor
  · rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (hz _)]
    have e : (3 : ℝ) ^ (r + ((n + 2 : ℕ) : ℤ)) = 3 ^ (r + 2) * 3 ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]
      congr 1
      push_cast
      ring
    rw [e]
    have t₁ : (3 : ℝ) ^ (r + 2) * S₁ ≤ σ * (378 * c * 3 ^ n * R) :=
      (le_add_of_nonneg_right (by positivity)).trans hsplit
    calc S₁ * (3 ^ (r + 2) * 3 ^ n) = (3 ^ (r + 2) * S₁) * 3 ^ n := by ring
      _ ≤ (σ * (378 * c * 3 ^ n * R)) * 3 ^ n := mul_le_mul_of_nonneg_right t₁ hn₀.le
      _ ≤ (σ * (378 * c * 3 ^ n * R)) * (729 * (3 ^ n * 3 ^ n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hBn
          have := mul_le_mul_of_nonneg_left hn hn₀.le
          linarith only [this, hn₀]
      _ = B := by dsimp only [B]; rw [p27]; ring
  · rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (hz _)]
    have e : (3 : ℝ) ^ (2 * (r + ((n + 2 : ℕ) : ℤ))) = 3 ^ (2 * (r + 2)) * (3 ^ n * 3 ^ n) := by
      rw [← pow_add, ← zpow_natCast, ← zpow_add₀ three_ne_zero]
      congr 1
      push_cast
      ring
    rw [e]
    have t₁ : (3 : ℝ) ^ (2 * (r + 2)) * S₂ ≤ σ * (378 * c * 3 ^ n * R) :=
      (le_add_of_nonneg_left (by positivity)).trans hsplit
    calc S₂ * (3 ^ (2 * (r + 2)) * (3 ^ n * 3 ^ n))
        = (3 ^ (2 * (r + 2)) * S₂) * (3 ^ n * 3 ^ n) := by ring
      _ ≤ (σ * (378 * c * 3 ^ n * R)) * (3 ^ n * 3 ^ n) :=
          mul_le_mul_of_nonneg_right t₁ (by positivity)
      _ ≤ (σ * (378 * c * 3 ^ n * R)) * (729 * (3 ^ n * 3 ^ n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hBn
          have : (0 : ℝ) ≤ 3 ^ n * 3 ^ n := by positivity
          linarith only [this]
      _ = B := by dsimp only [B]; rw [p27]; ring

/-- The derivative sum of the shells above `l = r + K` against the column `b`. -/
theorem outerShells_sum_le {γ σ c : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hc : 0 ≤ c) {r : ℤ}
    (hrσ : σ⁻¹ * (3 : ℝ) ^ (γ * r) ≤ c * Real.sqrt γ) (ω : ℤ → ShellField d) (x : Vec d)
    (K : ℕ) (hγK : γ * K ≤ 1) (m : ℤ) {l : ℤ} (hl : l = r + K)
    (hfin : ∀ k, countZeta γ ∅ ω x l k ≠ ∞) (htop : outerColumn γ ω x l ≠ ∞) :
    ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (γ * k - k) * (countZeta γ ∅ ω x l k).toReal ≤
      σ * (3 * c * (outerColumn γ ω x l).toReal) * (3 : ℝ) ^ (-l) := by
  subst hl
  have h := sum_le_outerColumn ω x (r + K) m hfin htop
  let S := ∑ k ∈ Finset.Ioc (r + K) m, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - ((r + K : ℤ) : ℝ)))) *
    (countZeta γ ∅ ω x (r + K) k).toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have e : ∑ k ∈ Finset.Ioc (r + K) m, (3 : ℝ) ^ (γ * k - k) *
      (countZeta γ ∅ ω x (r + K) k).toReal =
      (3 : ℝ) ^ (γ * r) * (3 : ℝ) ^ (γ * K) * (3 : ℝ) ^ (-(r + K : ℤ)) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    congr 2
    push_cast
    ring
  rw [e]
  have h₁ : (3 : ℝ) ^ (γ * r) ≤ σ * (c * Real.sqrt γ) := (inv_mul_le_iff₀ hσ).1 hrσ
  have h₂ : (3 : ℝ) ^ (γ * K) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγK).trans_eq (Real.rpow_one 3)
  have hz : (0 : ℝ) < 3 ^ (-(r + K : ℤ)) := zpow_pos three_pos _
  calc (3 : ℝ) ^ (γ * r) * (3 : ℝ) ^ (γ * K) * (3 : ℝ) ^ (-(r + K : ℤ)) * S
      ≤ σ * (c * Real.sqrt γ) * 3 * (3 : ℝ) ^ (-(r + K : ℤ)) * S := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂
          (Real.rpow_nonneg zero_le_three _) (by positivity)) hz.le) hS
    _ = σ * (3 * c * (Real.sqrt γ * S)) * (3 : ℝ) ^ (-(r + K : ℤ)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h (by positivity)) hσ.le) hz.le

/-- The size of the shells inside the block. -/
private theorem inner_sum_le {s γ σ c : ℝ} (hγ : 0 < γ) (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 4)
    (hσ : 0 < σ) (hc : 0 ≤ c) {r : ℤ} (hrσ : σ⁻¹ * (3 : ℝ) ^ (γ * r) ≤ c * Real.sqrt γ)
    (ω : ℤ → ShellField d) (x : Vec d) (K : ℕ) (hγK : γ * K ≤ 1)
    (htop : countPsiS s γ ∅ ω x (r + K) ≠ ∞) :
    ∑ k ∈ Finset.Ioc r (r + K), (3 : ℝ) ^ (γ * k) * (countZeta γ ∅ ω x (r + K) k).toReal ≤
      σ * (378 * 27 ^ K * c * Real.sqrt (countPsiS s γ ∅ ω x (r + K)).toReal) := by
  have hCS := (countZeta_cauchySchwarz s hγ ω x _ htop).2 (Finset.Ioc r (r + K))
    (fun k ↦ (3 : ℝ) ^ (γ * ((k : ℝ) - r))) (3 * 9 ^ K) (by positivity) (by
      have hterm (k : ℤ) (hk : k ∈ Finset.Ioc r (r + K)) :
          ((3 : ℝ) ^ (γ * ((k : ℝ) - r))) ^ 2 *
            (3 : ℝ) ^ (2 * s * |((r + K : ℤ) : ℝ) - k|) ≤ 9 * 9 ^ K := by
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.1 hk
        have h₁' : (r : ℝ) ≤ k := by exact_mod_cast h₁.le
        have h₂' : (k : ℝ) ≤ r + K := by exact_mod_cast h₂
        have e9 : (9 : ℝ) * 9 ^ K = (3 : ℝ) ^ (2 + 2 * (K : ℝ)) := by
          rw [Real.rpow_add three_pos, Real.rpow_mul zero_le_three, Real.rpow_natCast]
          norm_num
        rw [sq_three_rpow, ← Real.rpow_add three_pos, e9]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        rw [abs_of_nonneg (by linarith only [h₂'])]
        have t₁ := mul_le_mul_of_nonneg_left (show (k : ℝ) - r ≤ K by linarith only [h₂']) hγ.le
        have t₂ := mul_le_mul_of_nonneg_left (show (r : ℝ) + K - k ≤ K by linarith only [h₁']) hs₀
        have t₃ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) K)
        linarith only [t₁, t₂, t₃, hγK, Nat.cast_nonneg (α := ℝ) K]
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      have hcard : (Finset.Ioc r (r + K)).card = K := by rw [Int.card_Ioc]; omega
      have hK : (K : ℝ) ≤ 9 ^ K := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 9)).le
      rw [hcard, nsmul_eq_mul, mul_pow, ← pow_mul, mul_comm K, pow_mul]
      have := mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ 9 * 9 ^ K by positivity)
      refine this.trans_eq ?_
      rw [← pow_mul]
      ring)
  rw [sqrt_nine_mul] at hCS
  have h₁ : (3 : ℝ) ^ (γ * r) ≤ σ * (c * Real.sqrt γ) := (inv_mul_le_iff₀ hσ).1 hrσ
  let S := ∑ k ∈ Finset.Ioc r (r + K), (3 : ℝ) ^ (γ * ((k : ℝ) - r)) *
    (countZeta γ ∅ ω x (r + K) k).toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have e : ∑ k ∈ Finset.Ioc r (r + K), (3 : ℝ) ^ (γ * k) * (countZeta γ ∅ ω x (r + K) k).toReal =
      (3 : ℝ) ^ (γ * r) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add three_pos]
    congr 2
    ring
  rw [e]
  have h9 : (9 : ℝ) ^ K ≤ 27 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
  let R := Real.sqrt (countPsiS s γ ∅ ω x (r + K)).toReal
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  calc (3 : ℝ) ^ (γ * r) * S ≤ σ * (c * Real.sqrt γ) * S := mul_le_mul_of_nonneg_right h₁ hS
    _ = σ * c * (Real.sqrt γ * S) := by ring
    _ ≤ σ * c * (3 * 9 ^ K * (3 * R)) := mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ σ * c * (378 * 27 ^ K * R) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have t₁ := mul_le_mul_of_nonneg_right h9 hR
        have t₂ : 0 ≤ (27 : ℝ) ^ K * R := by positivity
        linarith only [t₁, t₂]
    _ = _ := by ring

/-- **The fields of a block** (`12-order.tex:201–204`). With `β = C(d) 378·27^K c √Π_l` and
`βo = 3 C(d) c b`, on `x + □_l`, `l = r + K`: the drift of the shells in `(r, m]` has size
`σ β 3^{-l}` and Lipschitz constant `σ β 3^{-2l}`, the drift of the shells in `(l, m]` has size
`σ βo 3^{-l}`, and the shells in `(r, l]` have total size `σ β`. -/
theorem blockFields_le {s γ σ c : ℝ} (hγ : 0 < γ) (hs : s ≤ 1 / 4) (hγs : γ ≤ s) (hσ : 0 < σ)
    (hc : 0 ≤ c) {r : ℤ} (hrσ : σ⁻¹ * (3 : ℝ) ^ (γ * r) ≤ c * Real.sqrt γ)
    (ω : ℤ → ShellField d) (x : Vec d) (K : ℕ) (hK : 2 ≤ K) (hγK : γ * K ≤ 1) (m : ℤ) {l : ℤ}
    (hl : l = r + K) (htop : countPsiS s γ ∅ ω x l ≠ ∞) :
    let β := driftFactor d * (378 * 27 ^ K * c * Real.sqrt (countPsiS s γ ∅ ω x l).toReal)
    let βo := driftFactor d * (3 * c * (outerColumn γ ω x l).toReal)
    (∀ y ∈ cube x l, vecNorm (skewFieldDiv (fun p ↦ ∑ k ∈ Finset.Ioc r m, ω k p) y) ≤
        σ * β * (3 : ℝ) ^ (-l)) ∧
      (∀ y ∈ cube x l, ∀ z ∈ cube x l,
        vecNorm (skewFieldDiv (fun p ↦ ∑ k ∈ Finset.Ioc r m, ω k p) y -
          skewFieldDiv (fun p ↦ ∑ k ∈ Finset.Ioc r m, ω k p) z) ≤
            σ * β * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) ∧
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv (fun p ↦ ∑ k ∈ Finset.Ioc l m, ω k p) y) ≤
        σ * βo * (3 : ℝ) ^ (-l)) ∧
      ∀ y ∈ cube x l, ∑ k ∈ Finset.Ioc r l, matrixOperatorNorm (ω k y) ≤ σ * β := by
  subst hl
  intro β βo
  let l : ℤ := r + K
  have hs₀ : 0 < s := hγ.trans_le hγs
  have hD := one_le_driftFactor d
  have hD₀ := zero_le_one.trans hD
  have hfin := (countZeta_cauchySchwarz s hγ ω x l htop).1
  have hout : outerColumn γ ω x l ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (outerColumn_le hγ hs (hγs.trans hs) ω x l htop)
  obtain ⟨h₁, h₂⟩ := upper_sums_le hγ hs hγs hσ hc hrσ ω x K hK m htop
  have h₃ := outerShells_sum_le hγ hσ hc hrσ ω x K hγK m (l := l) rfl hfin hout
  have h₄ := inner_sum_le hγ hs₀.le hs hσ hc hrσ ω x K hγK htop
  let β' := 378 * 27 ^ K * c * Real.sqrt (countPsiS s γ ∅ ω x l).toReal
  let βo' := 3 * c * (outerColumn γ ω x l).toReal
  have hβ' : 0 ≤ β' := by positivity
  have hβo' : 0 ≤ βo' := by positivity
  have hz (e : ℤ) : (0 : ℝ) < 3 ^ e := zpow_pos three_pos e
  have hd₁ := shellSum_drift_le ω (Finset.Ioc r m) x l
    (b := σ * β' * (3 : ℝ) ^ (-l)) (c := σ * β' * (3 : ℝ) ^ (-(2 * l))) (by positivity)
    (by positivity) (fun y hy ↦ (shells_deriv_le hfin _ hy).2.1.trans h₁)
    fun y hy ↦ (shells_deriv_le hfin _ hy).2.2.trans h₂
  let c₂ := ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (γ * k - 2 * k) * (countZeta γ ∅ ω x l k).toReal
  have hd₂ := shellSum_drift_le ω (Finset.Ioc l m) x l
    (b := σ * βo' * (3 : ℝ) ^ (-l)) (c := c₂) (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _)
      ENNReal.toReal_nonneg) (fun y hy ↦ (shells_deriv_le hfin _ hy).2.1.trans h₃)
    fun y hy ↦ (shells_deriv_le hfin _ hy).2.2
  refine ⟨fun y hy ↦ (hd₁.1 y hy).trans_eq (by dsimp only [β, β']; ring),
    fun y hy z hz ↦ (hd₁.2 y hy z hz).trans_eq (by dsimp only [β, β']; ring),
    fun y hy ↦ (hd₂.1 y hy).trans_eq (by dsimp only [βo, βo']; ring), fun y hy ↦ ?_⟩
  refine ((shells_deriv_le hfin _ hy).1.trans h₄).trans (mul_le_mul_of_nonneg_left ?_ hσ.le)
  exact le_mul_of_one_le_left hβ' hD

end QuenchedIntermittency.OrderBlock
