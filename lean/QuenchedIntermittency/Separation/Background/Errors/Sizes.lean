module

import AnomalousScaling.Frozen.Defs.zeroShell
public import AnomalousScaling.Exports.ABKCellP3
public import AnomalousScaling.Prelim.CountGeo.ShellBounds
public import AnomalousScaling.Prelim.CountGeo.ShellSize
import AnomalousScaling.Prelim.CountGeo.SkewSize

/-!
# The size of `K` and of `H_Q` from a uniform bound on the shells (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:18` ("the `g + 2` shells `k ≤ r` contribute at most
`C √γ (g+2) 3^{(γ+s/2)g}` ... and the shells `k > r` a geometric sum"): if every shell `k ≥ l' - 1` is
bounded on `□_r` by `3^{γk} ζ` (and its derivatives by `3^{γk-k} ζ`, `3^{γk-2k} ζ`), then for a cube
`Q = y + □_{l'} ⊆ □_r` and `σ^{-1} ≤ C_σ √γ 3^{-γ l'}`, `‖K‖_{(l')} ≤ 36 C_σ √γ ζ` and
`σ^{-1}|H_Q| ≤ C_σ √γ ζ 3^{γ(r-l')}(r - l' + 2 + 3√d)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixNorm matrixOperatorNorm)
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- `∑_{k=k₀}^{m} 3^{-(1-γ)(k-k₀)} ≤ 3` for `γ ≤ 1/2`: the geometric series behind the sizes below. -/
theorem qibackA_geom_sum {γ : ℝ} (hγ : γ ≤ 1 / 2) (k₀ m : ℤ) :
    ∑ k ∈ Finset.Ioc (k₀ - 1) m, (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - k₀)) ≤ 3 := by
  refine (sum_le_of_geometric (F := Finset.Ioc (k₀ - 1) m) (k₀ := k₀)
    (f := fun k : ℤ ↦ (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - k₀))) (A := 1)
    (ρ := (3 : ℝ) ^ (-(1 / 2) : ℝ)) (fun k hk ↦ by have := (Finset.mem_Ioc.1 hk).1; lia)
    zero_le_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) (fun k hk ↦ ?_)).trans
    (by rw [one_mul]; exact inv_one_sub_three_rpow_le)
  have hk : k₀ ≤ k := by have := (Finset.mem_Ioc.1 hk).1; lia
  have hcast : (((k - k₀).toNat : ℕ) : ℝ) = (k : ℝ) - k₀ := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hk)]
    push_cast
    ring
  rw [one_mul, ← Real.rpow_mul_natCast (by norm_num), hcast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h0 : (0 : ℝ) ≤ (k : ℝ) - k₀ := hcast ▸ Nat.cast_nonneg _
  nlinarith only [h0, hγ]

/-- `‖K‖_{(l')} ≤ 36 C_σ √γ ζ` for `Q = y + □_{l'} ⊆ □_r`. -/
theorem qibackA_K_size {γ ζs σ Cσ : ℝ} {ζ : ℤ → ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hCσ : 0 ≤ Cσ)
    (ω : ℤ → ShellField d) {y : Vec d} {l' r m : ℤ} (hζ : 0 ≤ ζs) (hζ0 : ∀ k, 0 ≤ ζ k)
    (hζs : ∀ k, l' - 1 ≤ k → ζ k ≤ ζs) (hQU : cube y l' ⊆ cube 0 r)
    (hshell : ∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (ζ k))
    (hσ : 0 < σ) (hσγ : σ⁻¹ ≤ Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l'))) :
    skewSize σ l' (cube y l') (countK ω l' m) ≤ ENNReal.ofReal (36 * (Cσ * Real.sqrt γ * ζs)) := by
  have hk1 : ∀ k ∈ Finset.Ioc (l' - 2) m, l' - 1 ≤ k := fun k hk ↦ by
    have := (Finset.mem_Ioc.1 hk).1; lia
  refine (skewSize_countK_le hσ ω (b₁ := fun k ↦ (3 : ℝ) ^ (γ * k - k) * ζs)
    (b₂ := fun k ↦ (3 : ℝ) ^ (γ * k - 2 * k) * ζs)
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) hζ)
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) hζ)
    (fun k hk z hz ↦ (countShellSup_bounds (hζ0 k) (hshell k (Finset.mem_Ioc.1 hk).2) (hQU hz)).2.1.trans (mul_le_mul_of_nonneg_left (hζs k (hk1 k hk)) (Real.rpow_nonneg (by norm_num) _)))
    (fun k hk z hz ↦ (countShellSup_bounds (hζ0 k) (hshell k (Finset.mem_Ioc.1 hk).2) (hQU hz)).2.2.trans (mul_le_mul_of_nonneg_left (hζs k (hk1 k hk)) (Real.rpow_nonneg (by norm_num) _)))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hgeom : ∑ k ∈ Finset.Ioc (l' - 2) m,
      (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((l' - 1 : ℤ) : ℝ))) ≤ 3 := by
    have h := qibackA_geom_sum hγ (l' - 1) m
    rwa [show l' - 1 - 1 = l' - 2 by ring] at h
  have hpt : ∀ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (-(γ * l')) *
      ((3 : ℝ) ^ l' * ((3 : ℝ) ^ (γ * k - k) * ζs) +
        (3 : ℝ) ^ (2 * l') * ((3 : ℝ) ^ (γ * k - 2 * k) * ζs)) ≤
      12 * ζs * (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((l' - 1 : ℤ) : ℝ))) := by
    intro k hk
    have hu : (-1 : ℝ) ≤ (k : ℝ) - l' := by
      have := hk1 k hk
      have h2 : ((l' - 1 : ℤ) : ℝ) ≤ k := Int.cast_le.2 this
      push_cast at h2
      linarith only [h2]
    have e1 : (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ l' * (3 : ℝ) ^ (γ * k - k) =
        (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - l')) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      ring
    have e2 : (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (2 * l') * (3 : ℝ) ^ (γ * k - 2 * k) =
        (3 : ℝ) ^ ((γ - 2) * ((k : ℝ) - l')) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    set g := (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((l' - 1 : ℤ) : ℝ))) with hg
    have hg0 : 0 ≤ g := Real.rpow_nonneg (by norm_num) _
    have e3 : (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - l')) ≤ 3 * g := by
      have : (γ - 1) * ((k : ℝ) - l') = (1 - γ) + (γ - 1) * ((k : ℝ) - ((l' - 1 : ℤ) : ℝ)) := by
        push_cast; ring
      have h1 : (3 : ℝ) ^ (1 - γ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 - γ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ0])
          _ = 3 := Real.rpow_one 3
      rw [this, Real.rpow_add three_pos]
      exact mul_le_mul_of_nonneg_right h1 hg0
    have e4 : (3 : ℝ) ^ ((γ - 2) * ((k : ℝ) - l')) ≤ 3 * (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - l')) := by
      have : (γ - 2) * ((k : ℝ) - l') = (γ - 1) * ((k : ℝ) - l') + (-((k : ℝ) - l')) := by ring
      have h1 : (3 : ℝ) ^ (-((k : ℝ) - l')) ≤ 3 := by
        calc (3 : ℝ) ^ (-((k : ℝ) - l')) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu])
          _ = 3 := Real.rpow_one 3
      rw [this, Real.rpow_add three_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)
    calc _ = ζs * ((3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ l' * (3 : ℝ) ^ (γ * k - k) +
          (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (2 * l') * (3 : ℝ) ^ (γ * k - 2 * k)) := by ring
      _ = ζs * ((3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - l')) + (3 : ℝ) ^ ((γ - 2) * ((k : ℝ) - l'))) := by
          rw [e1, e2]
      _ ≤ ζs * (3 * g + 3 * (3 * g)) := by
          gcongr
          exact e4.trans (by gcongr)
      _ = _ := by ring
  have hS0 : 0 ≤ (3 : ℝ) ^ l' * ∑ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (γ * k - k) * ζs +
      (3 : ℝ) ^ (2 * l') * ∑ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (γ * k - 2 * k) * ζs := by
    positivity
  calc σ⁻¹ * _ ≤ (Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l'))) * _ :=
        mul_le_mul_of_nonneg_right hσγ hS0
    _ = Cσ * Real.sqrt γ * ∑ k ∈ Finset.Ioc (l' - 2) m, (3 : ℝ) ^ (-(γ * l')) *
        ((3 : ℝ) ^ l' * ((3 : ℝ) ^ (γ * k - k) * ζs) +
          (3 : ℝ) ^ (2 * l') * ((3 : ℝ) ^ (γ * k - 2 * k) * ζs)) := by
        rw [← Finset.mul_sum, mul_assoc]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    _ ≤ Cσ * Real.sqrt γ * ∑ k ∈ Finset.Ioc (l' - 2) m,
        12 * ζs * (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((l' - 1 : ℤ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (mul_nonneg hCσ (Real.sqrt_nonneg _))
    _ ≤ 36 * (Cσ * Real.sqrt γ * ζs) := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg hCσ (Real.sqrt_nonneg γ)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hζ))
        nlinarith only [this]

/-- `σ^{-1}|H_Q| ≤ C_σ √γ ζ 3^{γ(r-l')}(r - l' + 2 + 3√d)` for `Q = y + □_{l'} ⊆ □_r`. -/
theorem qibackA_H_size {γ ζs σ Cσ : ℝ} {ζ : ℤ → ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hCσ : 0 ≤ Cσ)
    (ω : ℤ → ShellField d) {y : Vec d} {l' r m : ℤ} (hζ : 0 ≤ ζs)
    (hζ0 : ∀ k, 0 ≤ ζ k) (hζs : ∀ k, l' - 1 ≤ k → ζ k ≤ ζs) (hl : l' ≤ r) (hrm : r ≤ m) (hQU : cube y l' ⊆ cube 0 r)
    (hshell : ∀ k ≤ m, countShellSup γ k (cube 0 r) (ω k) ≤ ENNReal.ofReal (ζ k))
    (hσγ : σ⁻¹ ≤ Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l'))) :
    σ⁻¹ * matrixNorm (countH ω (cube y l') (cube 0 r) l' r m) ≤
      Cσ * Real.sqrt γ * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) *
        (((r : ℝ) - l') + 2 + 3 * Real.sqrt d) := by
  -- only the shells `k ≤ m` enter `H`; the others are replaced by the zero shell
  set ω' : ℤ → ShellField d := fun k ↦ if k ≤ m then ω k else zeroShell with hω'
  have hHeq : countH ω' (cube y l') (cube 0 r) l' r m = countH ω (cube y l') (cube 0 r) l' r m := by
    unfold countH
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have : k ≤ m := (Finset.mem_Ioc.1 hk).2.trans hrm
      simp only [hω', this, ite_true]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have : k ≤ m := (Finset.mem_Ioc.1 hk).2
      simp only [hω', this, ite_true]
  have hA : ∀ k, ∀ z ∈ cube (0 : Vec d) r,
      matrixOperatorNorm (ω' k z) ≤ (3 : ℝ) ^ (γ * k) * ζ k := fun k z hz ↦ by
    by_cases hk : k ≤ m
    · simp only [hω', hk, ite_true]
      exact (countShellSup_bounds (hζ0 k) (hshell k hk) hz).1
    · simp only [hω', hk, ite_false]
      have h0 : (zeroShell : ShellField d).1.1 z = 0 := rfl
      rw [h0, matrixOperatorNorm_eq_norm_countOpCLM, map_zero, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k)
  have hB : ∀ k, ∀ z ∈ cube (0 : Vec d) r,
      ShellField.matrixDerivativeNorm (ShellField.deriv (ω' k) z) ≤
        (3 : ℝ) ^ (γ * k - k) * ζ k := fun k z hz ↦ by
    by_cases hk : k ≤ m
    · simp only [hω', hk, ite_true]
      exact (countShellSup_bounds (hζ0 k) (hshell k hk) hz).2.1
    · simp only [hω', hk, ite_false]
      have h0 : (zeroShell : ShellField d).deriv z = 0 := rfl
      rw [h0]
      refine Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le.trans ?_
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hζ0 k)
  have hnorm := matrixNorm_countH_le ω' (l' := l') (m := m) hQU
    (A := fun k ↦ (3 : ℝ) ^ (γ * k) * ζ k) (B := fun k ↦ (3 : ℝ) ^ (γ * k - k) * ζ k) hA hB
  rw [hHeq] at hnorm
  have hg : (0 : ℝ) ≤ (r : ℝ) - l' := sub_nonneg.2 (Int.cast_le.2 hl)
  have hd := Real.sqrt_nonneg (d : ℝ)
  have hpos : 0 ≤ (3 : ℝ) ^ (γ * ((r : ℝ) - l')) := Real.rpow_nonneg (by norm_num) _
  -- the shells `k ∈ [l'-1, r]`
  have h1 : (3 : ℝ) ^ (-(γ * l')) * ∑ k ∈ Finset.Ioc (l' - 2) r, (3 : ℝ) ^ (γ * k) * ζ k ≤
      ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) * ((r : ℝ) - l' + 2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l'))) (fun k hk ↦ ?_)).trans ?_
    · have hk' := Finset.mem_Ioc.1 hk
      have hkr : (k : ℝ) ≤ r := Int.cast_le.2 hk'.2
      have hk1 : ζ k ≤ ζs := hζs k (by lia)
      calc (3 : ℝ) ^ (-(γ * l')) * ((3 : ℝ) ^ (γ * k) * ζ k)
          = (3 : ℝ) ^ (γ * ((k : ℝ) - l')) * ζ k := by
            rw [← mul_assoc, ← Real.rpow_add three_pos]
            congr 2
            ring
        _ ≤ (3 : ℝ) ^ (γ * ((r : ℝ) - l')) * ζs := by
            refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left (by linarith only [hkr]) hγ0)) hk1 ?_ hpos
            exact hζ0 k
        _ = _ := mul_comm _ _
    · rw [nsmul_eq_mul, Int.card_Ioc]
      have : (((r - (l' - 2)).toNat : ℕ) : ℝ) = (r : ℝ) - l' + 2 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by lia)]
        push_cast
        ring
      rw [this]
      exact le_of_eq (by ring)
  -- the shells `k > r`
  have h2 : (3 : ℝ) ^ (-(γ * l')) * ∑ k ∈ Finset.Ioc r m,
      (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ r) ≤
      3 * Real.sqrt d * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) := by
    have hpt : ∀ k ∈ Finset.Ioc r m, (3 : ℝ) ^ (-(γ * l')) *
        ((3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ r)) ≤
        Real.sqrt d * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) *
          (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((r : ℤ) : ℝ))) := by
      intro k hk
      have hk1 : ζ k ≤ ζs := hζs k (by have := (Finset.mem_Ioc.1 hk).1; lia)
      have e : (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (γ * k - k) * (3 : ℝ) ^ r =
          (3 : ℝ) ^ (γ * ((r : ℝ) - l')) * (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((r : ℤ) : ℝ))) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
          ← Real.rpow_add three_pos]
        congr 1
        ring
      calc _ = (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (γ * k - k) * (3 : ℝ) ^ r *
            (Real.sqrt d * ζ k) := by ring
        _ ≤ (3 : ℝ) ^ (-(γ * l')) * (3 : ℝ) ^ (γ * k - k) * (3 : ℝ) ^ r *
            (Real.sqrt d * ζs) := by
          gcongr
        _ = _ := by rw [e]; ring
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ k ∈ Finset.Ioc r m, (3 : ℝ) ^ ((γ - 1) * ((k : ℝ) - ((r : ℤ) : ℝ))) ≤ 3 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ioc (r - 1) m)
        (fun k hk ↦ by simp only [Finset.mem_Ioc] at hk ⊢; lia)
        (fun _ _ _ ↦ Real.rpow_nonneg (by norm_num) _)).trans (qibackA_geom_sum hγ r m)
    have hc : 0 ≤ Real.sqrt d * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hgeom hc]
  calc σ⁻¹ * matrixNorm (countH ω (cube y l') (cube 0 r) l' r m)
      ≤ (Cσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * l'))) * (∑ k ∈ Finset.Ioc (l' - 2) r,
          (3 : ℝ) ^ (γ * k) * ζ k + ∑ k ∈ Finset.Ioc r m,
          (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ r)) :=
        mul_le_mul hσγ hnorm (norm_nonneg _) (by positivity)
    _ = Cσ * Real.sqrt γ * ((3 : ℝ) ^ (-(γ * l')) * ∑ k ∈ Finset.Ioc (l' - 2) r,
          (3 : ℝ) ^ (γ * k) * ζ k + (3 : ℝ) ^ (-(γ * l')) * ∑ k ∈ Finset.Ioc r m,
          (3 : ℝ) ^ (γ * k - k) * ζ k * (Real.sqrt d * (3 : ℝ) ^ r)) := by ring
    _ ≤ Cσ * Real.sqrt γ * (ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l')) * ((r : ℝ) - l' + 2) +
          3 * Real.sqrt d * ζs * (3 : ℝ) ^ (γ * ((r : ℝ) - l'))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring
