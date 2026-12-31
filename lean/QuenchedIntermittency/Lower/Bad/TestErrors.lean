module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Exponents.Joining.Chain.Event

/-! # The three error bounds in the resampled test

One budget `C₃` controls the errors on all far windows, the annular
cubes with their common shift, and the full window (`05-lower.tex:32`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- The probability of failing each of the three error bounds in (c) and
(d) is at most `1/1000`. The annular input is its deterministic geometry:
cubes of one scale in an open convex set of diameter at most `81√d` times
their side length. The far windows have scale five below the cutoff. -/
theorem qilowB_test_errors (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (N : ℕ) :
    ∃ C₃ γ₀ : ℝ, 1 ≤ C₃ ∧ 0 < γ₀ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (k : ℤ) (x : Vec d) (K : ℕ), K ≤ 243 ^ d → ∀ y : Fin K → Vec d,
      ∀ (i : ℤ), i ≤ k → ∀ (U : Set (Vec d)), IsOpen U → Convex ℝ U →
      (∀ a ∈ U, ∀ b ∈ U, vecNorm (a - b) ≤ 81 * Real.sqrt d * (3 : ℝ) ^ i) →
      ∀ z : Fin (N + 1) → Vec d, (∀ j, cube (z j) i ⊆ U) →
      let Z := Moments.qiresampleZ
      M.P.toMeasure {ω | ∃ j, C₃ < Z M (k - 5) k (N := 0) (fun _ ↦ y j) ω} ≤ 1 / 1000 ∧
      M.P.toMeasure {ω | C₃ < Z M i k z ω} ≤ 1 / 1000 ∧
      M.P.toMeasure {ω | C₃ < Z M k k (N := 0) (fun _ ↦ x) ω} ≤ 1 / 1000 := by
  have hd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨γa, hγa, HA⟩ := exproj_tail_unif d hd hcstar hd1 0
  obtain ⟨γb, hγb, HB⟩ := exproj_tail_unif d hd hcstar (C₀ := 81 * Real.sqrt d) (by linarith) N
  obtain ⟨A, hA, HA⟩ := HA 1 le_rfl
  obtain ⟨B, hB, HB⟩ := HB 1 le_rfl
  let R : ℝ := 1000 * (243 : ℝ) ^ d
  let t : ℝ := R * (A + B) + 1
  have hR : 0 < R := by positivity
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have he (C : ℝ) (hC' : C ≤ A + B) : C * Real.exp (-t) ≤ 1 / R := by
    have H := Real.add_one_le_exp t
    have h : C * R ≤ Real.exp t := by
      dsimp only [t] at H
      nlinarith only [H, mul_le_mul_of_nonneg_left hC' hR.le]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hR, one_mul]
    exact h
  let C₃ := max 1 (max (A * (1 + t) ^ 6) (B * (1 + t) ^ 6))
  refine ⟨C₃, min γa γb, le_max_left .., lt_min hγa hγb, ?_⟩
  intro γ M hM hrot hγ k x K hK y i hik U hU hconv hdiam z hz Z
  have ha (s : ℤ) (hs : s ≤ k) (v : Vec d) :
      M.P.toMeasure {ω | C₃ < Z M s k (N := 0) (fun _ ↦ v) ω} ≤ ENNReal.ofReal (1 / R) := by
    have hcube := isOpenBoundedConvexDomain_rotCube
      (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) v s
    rw [compare_rotCube_one] at hcube
    have H := HA γ M hM hrot (hγ.trans (min_le_left ..)) hs hcube.1 hcube.2.2
      (fun a ha b hb ↦ vecNorm_sub_le_of_mem_cube _ _ ha hb) (fun _ ↦ v)
      (fun _ ↦ by rw [compare_rotCube_one]) t ht
    refine (measure_mono fun ω hω ↦ ?_).trans (H.trans ?_)
    · change C₃ < Z M s k (N := 0) (fun _ ↦ v) ω at hω
      exact lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) hω
    · simpa only [one_mul] using ENNReal.ofReal_le_ofReal (he A (by linarith))
  have hRsmall : (1 / R : ℝ) ≤ 1 / 1000 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 243) (n := d)
    dsimp [R]
    linarith
  refine ⟨?_, ?_, (ha k le_rfl x).trans ?_⟩
  · have hcover : {ω | ∃ j, C₃ < Z M (k - 5) k (N := 0) (fun _ ↦ y j) ω} =
        ⋃ j : Fin K, {ω | C₃ < Z M (k - 5) k (N := 0) (fun _ ↦ y j) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [hcover]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      ha (k - 5) (by omega) (y j)).trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (show (K : ℝ) * (1 / R) ≤ 1 / 1000 from ?_)).trans_eq ?_
    · have h : (K : ℝ) ≤ (243 : ℝ) ^ d := by exact_mod_cast hK
      rw [mul_one_div, div_le_div_iff₀ hR (by norm_num)]
      dsimp [R]
      linarith
    · norm_num [ENNReal.ofReal_div_of_pos]
  · have H := HB γ M hM hrot (hγ.trans (min_le_right ..)) hik hU hconv hdiam z
      (fun j ↦ by rw [compare_rotCube_one]; exact hz j) t ht
    refine (measure_mono fun ω hω ↦ ?_).trans (H.trans ?_)
    · change C₃ < Z M i k z ω at hω
      exact lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) hω
    · simpa only [one_mul] using (ENNReal.ofReal_le_ofReal (he B (by linarith))).trans
        ((ENNReal.ofReal_le_ofReal hRsmall).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos]))
  · exact (ENNReal.ofReal_le_ofReal hRsmall).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])

/-- The seven failure events of one test have total probability at most
`1/100` when (a) has failure probability at most `1/500` and the six other
bounds have failure probability at most `1/1000` each. -/
theorem qilowB_test_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Fin 7 → Set Ω) (hfirst : μ (E 0) ≤ 1 / 500)
    (hrest : ∀ j : Fin 6, μ (E j.succ) ≤ 1 / 1000) :
    μ (⋃ j, E j) ≤ 1 / 100 := by
  refine (measure_iUnion_fintype_le μ E).trans ?_
  rw [Fin.sum_univ_succ]
  calc
    _ ≤ 1 / 500 + ∑ _j : Fin 6, (1 / 1000 : ℝ≥0∞) :=
      add_le_add hfirst (Finset.sum_le_sum fun j _ ↦ hrest j)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      have h : (1 / 500 + 6 * (1 / 1000) : ℝ) ≤ 1 / 100 := by norm_num
      simpa only [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 500) (by norm_num : (0 : ℝ) ≤ 6 * (1 / 1000)),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 6), ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 500),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

end QuenchedIntermittency
