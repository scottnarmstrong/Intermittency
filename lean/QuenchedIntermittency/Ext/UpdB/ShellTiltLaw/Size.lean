module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
public import AnomalousScaling.Root.Defs.Shell
import Mathlib.Analysis.SpecificLimits.Normed
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field

/-! # The size of a tilted shell on a covered set

Steps D2(c) and D4 of `sections/13-bshells.tex`. The Gaussian tail of the size of the tilted shell on a
unit cube gives a tail and a second moment on every set covered by finitely many unit cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellTilt
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The size of a shell on a set covered by closed cubes is controlled by the sizes on the open
cubes. -/
theorem shellSize_le_of_cover (γ : ℝ) (k l : ℤ) (j : ShellField d) {S : Set (Vec d)} {ι : Type*}
    {z : ι → Vec d} (hS : S ⊆ ⋃ i, closure (cube (z i) l)) {c : ℝ≥0∞}
    (h : ∀ i, shellSize γ k (cube (z i) l) j ≤ c) : shellSize γ k S j ≤ c := by
  unfold shellSize at h ⊢
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hS hx)
  have hc : IsClosed {y : Vec d | ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) *
      ENNReal.ofReal (shellWeight k j y) ≤ c} :=
    isClosed_le (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp
      (ENNReal.continuous_ofReal.comp (rootContinuous_shellWeight k j))) continuous_const
  refine closure_minimal (fun y hy ↦ ?_) hc hi
  refine le_trans ?_ (h i)
  exact mul_le_mul_right (le_iSup₂ (f := fun y (_ : y ∈ cube (z i) l) ↦
    ENNReal.ofReal (shellWeight k j y)) y hy) _

variable {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- The tail of the size of the tilted shell on a set covered by `n` unit cubes. -/
theorem shellTilt_lt_shellSize_le (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {S : Set (Vec d)} {n : ℕ}
    (z : Fin n → Vec d) (hS : S ⊆ ⋃ i, closure (cube (z i) 0)) {t : ℝ} (ht : 1 ≤ t) :
    shellTilt M β Z A {j | ENNReal.ofReal t < shellSize M.gamma 0 S j} ≤
      n * ENNReal.ofReal (Real.exp momentConst * Real.exp (-(t ^ 2 / 2))) := by
  have hP := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  have hsub : {j | ENNReal.ofReal t < shellSize M.gamma 0 S j} ⊆
      ⋃ i, {j | ENNReal.ofReal t < shellSize M.gamma 0 (cube (z i) 0) j} := fun j hj ↦ by
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
    exact not_lt.2 (shellSize_le_of_cover _ _ _ j hS h) hj
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (measureReal_lt_shellSize_le hs hA hβ hβ₁ (z i) ht)

private theorem sq_le_one_add_tsum (X : ℝ≥0∞) :
    X ^ 2 ≤ 1 + ∑' m : ℕ, if ENNReal.ofReal (m + 1) < X then ENNReal.ofReal (((m : ℝ) + 2) ^ 2)
      else 0 := by
  by_cases hX : X = ⊤
  · have h : ∀ m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ 2) ≥ 1 := fun m ↦ by
      rw [ge_iff_le, ENNReal.one_le_ofReal]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h1 : (∑' m : ℕ, if ENNReal.ofReal (m + 1) < X then ENNReal.ofReal (((m : ℝ) + 2) ^ 2)
        else 0) = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
      refine ENNReal.tsum_le_tsum fun m ↦ ?_
      rw [ite_eq_left (by rw [hX]; exact ENNReal.ofReal_lt_top)]
      exact h m
    rw [h1, add_top]
    exact le_top
  by_cases h1 : X ≤ 1
  · exact (pow_le_one₀ zero_le h1).trans le_self_add
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ X = ENNReal.ofReal x :=
    ⟨X.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hX).symm⟩
  have hx : 1 < x := by
    rwa [not_le, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil x
  have h2 : 2 ≤ ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hx)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  rw [hm] at hc hc'
  push_cast at hc hc'
  have h3 : ENNReal.ofReal (m + 1) < ENNReal.ofReal x :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  refine le_trans ?_ (le_trans (ENNReal.le_tsum m) le_add_self)
  rw [ite_eq_left h3, ← ENNReal.ofReal_pow hx0]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx0 (by linarith) 2)

private theorem exp_tail_le (m : ℕ) : Real.exp (-(((m : ℝ) + 1) ^ 2 / 2)) ≤
    Real.exp 1 * Real.exp (-(1 / 2)) ^ (m + 2) := by
  have h : ((m + 2 : ℕ) : ℝ) = m + 2 := by push_cast; ring
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, h]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private theorem summable_tail (K : ℝ) : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ 2 *
    (Real.exp K * Real.exp (-(((m : ℝ) + 1) ^ 2 / 2))) := by
  have hr : ‖Real.exp (-(1 / 2))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have h1 : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ 2 * Real.exp (-(1 / 2)) ^ (m + 2) := by
    have h2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(1 / 2)) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 2 hr
    have h3 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(1 / 2)) ^ n) 2).2 h2
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h3
  refine (h1.mul_left (Real.exp K * Real.exp 1)).of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_tail_le m)
    (Real.exp_pos K).le) (sq_nonneg _)).trans_eq ?_
  ring

private theorem tsum_tail_ne_top (K : ℝ) :
    (∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ 2) *
      ENNReal.ofReal (Real.exp K * Real.exp (-(((m : ℝ) + 1) ^ 2 / 2)))) ≠ ⊤ := by
  simp only [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact (summable_tail K).tsum_ofReal_ne_top

/-- **The second moment of the size of the tilted shell** on a set covered by `n` unit cubes. -/
theorem exists_lintegral_shellSize_sq_le (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℕ) (M : ABKModel d), PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Set (Vec d)) (z : Fin n → Vec d),
      S ⊆ (⋃ i, closure (cube (z i) 0)) →
      ∫⁻ j, shellSize M.gamma 0 S j ^ 2 ∂shellTilt M β Z A ≤ ENNReal.ofReal K := by
  set T := ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 2) ^ 2) *
      ENNReal.ofReal (Real.exp momentConst * Real.exp (-(((m : ℝ) + 1) ^ 2 / 2))) with hT
  have hT1 : T ≠ ⊤ := tsum_tail_ne_top _
  have hfin : 1 + n * T ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hT1⟩
  refine ⟨(1 + n * T).toReal, ENNReal.toReal_pos (by simp) hfin, fun d M hs Z A hA β hβ hβ₁ S z hS ↦ ?_⟩
  have hP := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  rw [ENNReal.ofReal_toReal hfin]
  have hm := measurable_shellSize M.gamma 0 S
  have hms (m : ℕ) : MeasurableSet {j : ShellField d | ENNReal.ofReal (m + 1) <
      shellSize M.gamma 0 S j} := measurableSet_lt measurable_const hm
  refine (lintegral_mono fun j ↦ sq_le_one_add_tsum (shellSize M.gamma 0 S j)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
    lintegral_tsum fun m ↦ (Measurable.ite (hms m) measurable_const measurable_const).aemeasurable]
  refine add_le_add_right ?_ 1
  rw [hT, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m ↦ ?_
  have h1 : (∫⁻ j, (if ENNReal.ofReal (m + 1) < shellSize M.gamma 0 S j then
      ENNReal.ofReal (((m : ℝ) + 2) ^ 2) else 0) ∂shellTilt M β Z A) =
      ENNReal.ofReal (((m : ℝ) + 2) ^ 2) *
        shellTilt M β Z A {j | ENNReal.ofReal (m + 1) < shellSize M.gamma 0 S j} := by
    rw [← lintegral_indicator_const (hms m)]
    exact lintegral_congr fun j ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [h1, mul_left_comm]
  exact mul_le_mul_right (shellTilt_lt_shellSize_le hs hA hβ hβ₁ z hS
    (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) _

end QuenchedIntermittency.ShellTiltLaw
