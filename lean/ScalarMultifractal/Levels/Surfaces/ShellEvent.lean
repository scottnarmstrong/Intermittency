module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Weighted
public import ScalarMultifractal.Levels.Surfaces.Scales
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.Prelim.Count.ShellTails
import AnomalousScaling.Prelim.CountGeo.ShellBounds
import AnomalousScaling.Prelim.CountGeo.ShellSize
import AnomalousScaling.Prelim.CountGeo.SkewSize
import AnomalousScaling.Prelim.RegAB.Skew
import IntermittentField.Exponents.Dimension.Cells

/-!
# The shells above the cutoff of the surface tests (Section 7.2)

`sections/07-levels.tex:40-47`. The event `S_I` bounds the shells of index in `(l̄, 0]` on `81I` by `m`. It fails with
probability at most `C (m+1)^C e^{-m²}`. On `S_I` the field `k_0 - k_l̄` has size at most `C m 3^{-(l̄-i)/2}` on the cubes of
scale `i ≤ l̄` well inside `81I`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

/-- The event `S_I` for the cell of scale `-m` and centre `c`: the normalized suprema over `81I` of the shells of index in
`(l̄, 0]` and of their first two derivatives are at most `m`. -/
@[expose] def shellEvent (γ : ℝ) (c : Vec d) (m : ℕ) : Set (ℤ → ShellField d) :=
  {ω | ∀ i ∈ Finset.Ioc (testCutoff d m) 0, countZeta γ ∅ ω c (4 - (m : ℤ)) i ≤ ENNReal.ofReal m}

/-- `P(S_Iᶜ) ≤ (m + 6000 d (m+1)) (486000 d (m+1))^d e^{-m²}`. -/
theorem measure_shellEvent_compl_le (hd : 1 ≤ d) (M : ABKModel d) (c : Vec d) {m : ℕ} (hm : 1 ≤ m) :
    M.P.toMeasure (shellEvent M.gamma c m)ᶜ ≤
      ENNReal.ofReal ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2))) := by
  have hl := testCutoff_add_two_le hd m
  have hN := zpow_neg_sub_testCutoff_le hd m
  have hpos : (0 : ℝ) < 486000 * d * (m + 1) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hterm (i : ℤ) (hi : i ∈ Finset.Ioc (testCutoff d m) 0) :
      M.P.toMeasure {ω | ENNReal.ofReal m < countZeta M.gamma ∅ ω c (4 - (m : ℤ)) i} ≤
        ENNReal.ofReal ((486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2))) := by
    refine (pre_count_zeta_tail M ∅ c (4 - (m : ℤ)) i m (by exact_mod_cast hm)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [pow_right_comm]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have hi' := (Finset.mem_Ioc.1 hi).1
    calc (3 : ℝ) ^ (4 - (m : ℤ) - i).toNat ≤ (3 : ℝ) ^ (4 + (-(m : ℤ) - testCutoff d m)).toNat :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (3 : ℝ) ^ (4 + (-(m : ℤ) - testCutoff d m)) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      _ = 81 * (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m) := by
          rw [zpow_add₀ (by norm_num)]
          norm_num
      _ ≤ 81 * (6000 * d * (m + 1)) := by gcongr
      _ = _ := by ring
  have hsub : (shellEvent M.gamma c m)ᶜ ⊆ ⋃ i ∈ Finset.Ioc (testCutoff d m) 0,
      {ω | ENNReal.ofReal m < countZeta M.gamma ∅ ω c (4 - (m : ℤ)) i} := fun ω hω ↦ by
    simp only [shellEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨i, hi, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨i, hi, h⟩
  have hcard : ((Finset.Ioc (testCutoff d m) 0).card : ℝ) ≤ m + 6000 * d * (m + 1) := by
    have h1 : ((-(m : ℤ) - testCutoff d m).toNat : ℝ) ≤ (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m) := by
      have h : (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m) = (3 : ℝ) ^ (-(m : ℤ) - testCutoff d m).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h]
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have h2 : (Finset.Ioc (testCutoff d m) 0).card = m + (-(m : ℤ) - testCutoff d m).toNat := by
      rw [Int.card_Ioc]
      omega
    rw [h2]
    push_cast
    linarith
  calc M.P.toMeasure (shellEvent M.gamma c m)ᶜ
      ≤ ∑ i ∈ Finset.Ioc (testCutoff d m) 0, ENNReal.ofReal ((486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2))) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hterm))
    _ = ENNReal.ofReal ((Finset.Ioc (testCutoff d m) 0).card * ((486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc (m + 6000 * d * (m + 1) : ℝ)]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- `∑_{k > l} 3^{γk - qk} ≤ 3 · 3^{γl - ql}` for `q ≥ 1` and `γ ≤ 1/2`. -/
private theorem sum_rpow_le {γ q : ℝ} (hγ : γ ≤ 1 / 2) (hq : 1 ≤ q) (l : ℤ) :
    ∑ k ∈ Finset.Ioc l 0, (3 : ℝ) ^ (γ * k - q * k) ≤ 3 * (3 : ℝ) ^ (γ * l - q * l) := by
  have h := sum_le_of_geometric (F := Finset.Ioc l 0) (k₀ := l) (fun k hk ↦ (Finset.mem_Ioc.1 hk).1.le)
    (f := fun k ↦ (3 : ℝ) ^ (γ * k - q * k)) (A := (3 : ℝ) ^ (γ * l - q * l)) (ρ := (3 : ℝ) ^ (-(1 / 2) : ℝ))
    (by positivity) (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) fun k hk ↦ ?_
  · refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right inv_one_sub_three_rpow_le (by positivity)
  · refine three_rpow_le_geometric ?_
    have hk' : (((k - l).toNat : ℕ) : ℝ) = (k : ℝ) - l := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hk).1.le)
    have : (0 : ℝ) ≤ (k : ℝ) - l := by rw [← hk']; positivity
    rw [hk']
    nlinarith

/-- **The shells above `l̄` are small at the scales of the tests.** On `S_I` and for `γ ≤ 1/2`, if `σ⁻¹ ≤ B 3^{-γi}` and
`i ≤ l̄`, the field `k_0 - k_l̄` has size at most `30 B m 3^{-(l̄-i)/2}` on `y + □_i`, for every `y` with `y + □_{l̄+2} ⊆ 81I`. -/
theorem toReal_skewSize_le_of_mem_shellEvent {γ : ℝ} (hγ : γ ≤ 1 / 2) {c y : Vec d} {m : ℕ}
    (hd : 1 ≤ d) {ω : ℤ → ShellField d} (hω : ω ∈ shellEvent γ c m) (hgood : Cutoff.LowerTailGood ω) {i : ℤ}
    (hi : i ≤ testCutoff d m) (hy : cube y (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ))) (ν : ℝ) {σ B : ℝ} (hσ : 0 < σ)
    (hB : σ⁻¹ ≤ B * (3 : ℝ) ^ (-(γ * i))) :
    (skewSize σ i (cube y i) (fun x ↦ coeffField ν 0 ω x - coeffField ν (testCutoff d m) ω x)).toReal ≤
      30 * B * m * (3 : ℝ) ^ (-(((testCutoff d m : ℝ) - i) / 2)) := by
  set l := testCutoff d m with hl
  have hl0 : l ≤ 0 := by have := testCutoff_add_two_le hd m; omega
  have hB0 : 0 ≤ B := by
    have h1 : (0 : ℝ) < (3 : ℝ) ^ (-(γ * i)) := by positivity
    exact nonneg_of_mul_nonneg_left ((inv_pos.2 hσ).le.trans hB) h1
  have hK : (fun x ↦ coeffField ν 0 ω x - coeffField ν l ω x) = countK ω (l + 2) 0 := by
    funext x
    rw [LocalStability.coeffField_sub_coeffField hgood hl0, countK, add_sub_cancel_right]
  have hbd (k : ℤ) (hk : k ∈ Finset.Ioc (l + 2 - 2) 0) (z : Vec d) (hz : z ∈ cube y (l + 2)) := by
    rw [add_sub_cancel_right] at hk
    have h := hω k hk
    rw [countZeta, pathCentre_empty] at h
    exact countShellSup_bounds (Nat.cast_nonneg m) h (hy hz)
  have h := skewSize_countK_le hσ ω (y := y) (l' := l + 2) (m := 0) (b₁ := fun k ↦ (3 : ℝ) ^ (γ * k - k) * m)
    (b₂ := fun k ↦ (3 : ℝ) ^ (γ * k - 2 * k) * m) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun k hk z hz ↦ (hbd k hk z hz).2.1) (fun k hk z hz ↦ (hbd k hk z hz).2.2)
  rw [add_sub_cancel_right, ← Finset.sum_mul, ← Finset.sum_mul] at h
  have h1 := sum_rpow_le hγ le_rfl l
  have h2 := sum_rpow_le hγ one_le_two l
  simp only [one_mul] at h1
  have hsum : (3 : ℝ) ^ (l + 2) * ((∑ k ∈ Finset.Ioc l 0, (3 : ℝ) ^ (γ * k - k)) * m) +
      (3 : ℝ) ^ (2 * (l + 2)) * ((∑ k ∈ Finset.Ioc l 0, (3 : ℝ) ^ (γ * k - 2 * k)) * m) ≤ 270 * m * (3 : ℝ) ^ (γ * l) := by
    have e1 : (3 : ℝ) ^ (l + 2) * (3 * (3 : ℝ) ^ (γ * l - l)) = 27 * (3 : ℝ) ^ (γ * l) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_intCast, zpow_add₀ (by norm_num)]
      field_simp
      norm_num
    have e2 : (3 : ℝ) ^ (2 * (l + 2)) * (3 * (3 : ℝ) ^ (γ * l - 2 * l)) = 243 * (3 : ℝ) ^ (γ * l) := by
      rw [Real.rpow_sub (by norm_num), show (2 : ℝ) * l = ((2 * l : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
        show 2 * (l + 2) = 2 * l + 4 by ring, zpow_add₀ (by norm_num)]
      field_simp
      norm_num
    calc _ ≤ (3 : ℝ) ^ (l + 2) * (3 * (3 : ℝ) ^ (γ * l - l) * m) +
          (3 : ℝ) ^ (2 * (l + 2)) * (3 * (3 : ℝ) ^ (γ * l - 2 * l) * m) := by gcongr
      _ = ((3 : ℝ) ^ (l + 2) * (3 * (3 : ℝ) ^ (γ * l - l)) + (3 : ℝ) ^ (2 * (l + 2)) * (3 * (3 : ℝ) ^ (γ * l - 2 * l))) * m := by
          ring
      _ = _ := by rw [e1, e2]; ring
  have hsub : cube y i ⊆ cube y (l + 2) := by
    rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball ?_
    gcongr
    · norm_num
    · omega
  have h' := (AnomalousScaling.Prelim.regSkewSize_le_of_subset (K := countK ω (l + 2) 0) hσ hσ hsub
    (show i ≤ l + 2 by omega)).trans (mul_le_mul_right h _)
  rw [div_self hσ.ne', one_mul, ← ENNReal.ofReal_mul (by positivity)] at h'
  rw [hK]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h'.trans (ENNReal.ofReal_le_ofReal ?_))
  have hil : (0 : ℝ) ≤ (l : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hi)
  calc (3 : ℝ) ^ (i - (l + 2)) * (σ⁻¹ * _) ≤ (3 : ℝ) ^ (i - (l + 2)) * ((B * (3 : ℝ) ^ (-(γ * i))) * (270 * m * (3 : ℝ) ^ (γ * l))) := by
        gcongr
    _ = 30 * B * m * (3 : ℝ) ^ ((i : ℝ) - l + -(γ * i) + γ * l) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), show (i : ℝ) - l = ((i - l : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast, show i - (l + 2) = i - l + (-2) by ring, zpow_add₀ (by norm_num)]
        ring
    _ ≤ 30 * B * m * (3 : ℝ) ^ (-(((l : ℝ) - i) / 2)) := by
        gcongr
        · norm_num
        · nlinarith

end ScalarMultifractal.Levels.Surfaces
