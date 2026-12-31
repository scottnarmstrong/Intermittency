module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Levels.OneParent.Regions
public import ScalarMultifractal.Levels.Surfaces.CellEstimate
import AnomalousScaling.Model.Core.Facts
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The bounds of the supremum in the cells near all surfaces

Source: `sections/07-levels.tex:54-63` (Lemma 7.3), for the proof of Proposition 7.5. Lemma 7.3 is applied to every
cell of scale `v` near one of the surfaces; the exceptional events have together a probability smaller than `e^{-Am}`
for every `A`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- A polynomial times `e^{-(A+1)m}` is at most `e^{-Am}` for large `m`. -/
theorem eventually_poly_mul_exp_le (A C : ℝ) (N : ℕ) : ∀ᶠ m : ℕ in atTop,
    C * ((m : ℝ) + 1) ^ N * Real.exp (-((A + 1) * m)) ≤ Real.exp (-(A * m)) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h : Tendsto (fun x : ℝ ↦ C * Real.exp 1 * (x ^ N * Real.exp (-x))) atTop (𝓝 (C * Real.exp 1 * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _).const_mul _
  rw [mul_zero] at h
  filter_upwards [(h.comp hx).eventually_le_const one_pos] with m hm
  simp only [Function.comp_apply] at hm
  have e : Real.exp (-((A + 1) * m)) = Real.exp 1 * Real.exp (-((m : ℝ) + 1)) * Real.exp (-(A * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  calc _ = C * Real.exp 1 * (((m : ℝ) + 1) ^ N * Real.exp (-((m : ℝ) + 1))) * Real.exp (-(A * m)) := by ring
    _ ≤ 1 * Real.exp (-(A * m)) := by gcongr
    _ = _ := one_mul _

/-- `P(S_Iᶜ) ≤ e^{-Am}` for large `m`. -/
theorem eventually_measure_shellEvent_compl_le (d : ℕ) (hd : 1 ≤ d) (A : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ (M : ABKModel d) (c : Vec d),
    M.P.toMeasure (shellEvent M.gamma c m)ᶜ ≤ ENNReal.ofReal (Real.exp (-(A * m))) := by
  filter_upwards [eventually_poly_mul_exp_le A ((1 + 6000 * d) * (486000 * d) ^ d) (d + 1), eventually_ge_atTop 1,
    eventually_ge_atTop ⌈A + 1⌉₊] with m h hm hA M c
  refine (measure_shellEvent_compl_le hd M c hm).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ h))
  have hA' : A + 1 ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hA)
  have h1 : Real.exp (-((m : ℝ) ^ 2)) ≤ Real.exp (-((A + 1) * m)) := Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have h2 : (m : ℝ) + 6000 * d * (m + 1) ≤ (1 + 6000 * d) * (m + 1) := by linarith
  calc _ ≤ (1 + 6000 * d) * (m + 1) * (486000 * d * (m + 1)) ^ d * Real.exp (-((A + 1) * m)) := by gcongr
    _ = _ := by rw [mul_pow (486000 * (d : ℝ))]; ring

/-- `(m+1)^{-2m} ≤ e^{-Am}` for large `m`. -/
private theorem eventually_pow_le (A : ℝ) : ∀ᶠ m : ℕ in atTop,
    ENNReal.ofReal (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m ≤ ENNReal.ofReal (Real.exp (-(A * m))) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hx).eventually_ge_atTop |A|] with m h
  simp only [Function.comp_apply] at h
  have hx0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m), mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (abs_nonneg A) (Nat.cast_nonneg (α := ℝ) m)]

/-- The index `m' = 2 - v` of the cells of scale `v`. -/
private theorem index_bounds {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : ((2 - boxScale d m).toNat : ℤ) = 2 - boxScale d m ∧ m ≤ (2 - boxScale d m).toNat ∧
    ((2 - boxScale d m).toNat : ℝ) ≤ 18003 * d * ((m : ℝ) + 1) ^ 7 := by
  have h1 := boxScale_le d m
  have h2 := testCutoff_add_two_le hd m
  have e : ((2 - boxScale d m).toNat : ℤ) = 2 - boxScale d m := Int.toNat_of_nonneg (by omega)
  refine ⟨e, by omega, ?_⟩
  have h3 := zpow_neg_sub_boxScale_le hd m
  obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(m : ℤ) - boxScale d m by omega)
  rw [hg, zpow_natCast] at h3
  have h4 : (g : ℝ) ≤ 3 ^ g := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have h5 : (((2 - boxScale d m).toNat : ℤ) : ℝ) = 2 + m + g := by
    rw [e, show 2 - boxScale d m = 2 + (m : ℤ) + (g : ℤ) by omega]
    push_cast
    ring
  rw [Int.cast_natCast] at h5
  rw [h5]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h6 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 7 := le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
  have h7 : ((m : ℝ) + 1) ^ 7 ≤ d * ((m : ℝ) + 1) ^ 7 := le_mul_of_one_le_left (by positivity) hd'
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- **The bounds of the supremum near all surfaces.** -/
theorem exists_measure_not_near_bound_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ (γ₀ C : ℝ) (N : ℕ), 0 < γ₀ ∧ 1 ≤ C ∧ ∀ A : ℝ, 0 < A → ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ c : Vec d,
        M.P.toMeasure {ω | ¬ ∀ j ≤ m, ∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
          IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
          ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
            |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
              C * ((m : ℝ) + 1) ^ N * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
                volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)} ≤
        ENNReal.ofReal (Real.exp (-(A * m))) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨γ₀, C, hγ₀, hC, H⟩ := exists_measure_not_cell_bound_le d hd hc
  obtain ⟨Q, hQ⟩ := exists_nat_ge C
  refine ⟨γ₀, (18003 * d) ^ Q, 7 * Q, hγ₀, one_le_pow₀ (by linarith), fun A hA ↦ ?_⟩
  -- one cell
  have h1 : ∀ᶠ t : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ c : Vec d,
        M.P.toMeasure {ω | ¬ ∀ u : H1Function (cube c (3 - (t : ℤ))),
          IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube c (3 - (t : ℤ))) u 0 →
          ∀ᵐ x ∂volume.restrict (cube c (2 - (t : ℤ))),
            |u.toFun x - volumeAverage (cube c (3 - (t : ℤ))) u.toFun| ≤ (t : ℝ) ^ C *
              normalizedL2On (cube c (3 - (t : ℤ))) (fun x ↦ u.toFun x - volumeAverage (cube c (3 - (t : ℤ))) u.toFun)} ≤
        ENNReal.ofReal (2 * Real.exp (-((A + 1) * t))) := by
    filter_upwards [H, eventually_measure_shellEvent_compl_le d hd1 (A + 1), eventually_pow_le (A + 1)] with t H h2 h3 γ M hM hrot hγ c
    refine (H γ M hM hrot hγ c).trans ((add_le_add (h2 M c) h3).trans_eq ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  obtain ⟨t₀, h1⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop t₀, eventually_poly_mul_exp_le A (2 * (432000 * d) ^ d) (7 * d + 1)] with m hm hpoly γ M hM hrot hγ c
  obtain ⟨e, hmt, htC⟩ := index_bounds hd1 m
  set t := (2 - boxScale d m).toNat with ht
  set v := boxScale d m with hv
  have e1 : 3 - (t : ℤ) = v + 1 := by omega
  have e2 : 2 - (t : ℤ) = v := by omega
  have h1 := h1 t (hm.trans hmt) γ M hM hrot hγ
  rw [e1, e2] at h1
  choose F hF hFc using fun j : Fin (m + 1) ↦ exists_finset_nearCells hd1 c (Nat.lt_succ_iff.1 j.2)
  let bad (z : Fin d → ℤ) : Set (ℤ → ShellField d) := {ω | ¬ ∀ u : H1Function (cube (latticePt v z) (v + 1)),
    IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt v z) (v + 1)) u 0 →
    ∀ᵐ x ∂volume.restrict (cube (latticePt v z) v), |u.toFun x - volumeAverage (cube (latticePt v z) (v + 1)) u.toFun| ≤ (t : ℝ) ^ C *
      normalizedL2On (cube (latticePt v z) (v + 1)) (fun x ↦ u.toFun x - volumeAverage (cube (latticePt v z) (v + 1)) u.toFun)}
  have htC' : (t : ℝ) ^ C ≤ (18003 * d) ^ Q * ((m : ℝ) + 1) ^ (7 * Q) := by
    have h2 : (1 : ℝ) ≤ 18003 * d * ((m : ℝ) + 1) ^ 7 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    calc (t : ℝ) ^ C ≤ (18003 * d * ((m : ℝ) + 1) ^ 7) ^ C := Real.rpow_le_rpow (by positivity) htC hC.le
      _ ≤ (18003 * d * ((m : ℝ) + 1) ^ 7) ^ (Q : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hQ
      _ = _ := by rw [Real.rpow_natCast, mul_pow, ← pow_mul]
  have hsub : {ω | ¬ ∀ j ≤ m, ∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt v z) (v + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt v z) (v + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt v z) v), |u.toFun x - volumeAverage (cube (latticePt v z) (v + 1)) u.toFun| ≤
        (18003 * d) ^ Q * ((m : ℝ) + 1) ^ (7 * Q) * normalizedL2On (cube (latticePt v z) (v + 1)) (fun x ↦ u.toFun x -
          volumeAverage (cube (latticePt v z) (v + 1)) u.toFun)} ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))), ⋃ z ∈ F j, bad z := by
    intro ω hω
    by_contra hnot
    refine hω fun j hj z hz u hu ↦ ?_
    simp only [Set.mem_iUnion, not_exists] at hnot
    have h2 := not_not.1 (hnot ⟨j, by omega⟩ (Finset.mem_univ _) z ((hF _ z).2 hz)) u hu
    filter_upwards [h2] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right htC' (normalizedL2On_nonneg _ _))
  have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
  have hone (z : Fin d → ℤ) : M.P.toMeasure (bad z) ≤ ENNReal.ofReal (2 * Real.exp (-((A + 1) * m))) := by
    refine (h1 (latticePt v z)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two))
    exact neg_le_neg (mul_le_mul_of_nonneg_left hmt' (by linarith))
  calc _ ≤ ∑ j : Fin (m + 1), ∑ z ∈ F j, M.P.toMeasure (bad z) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ measure_biUnion_finset_le _ _))
    _ ≤ ∑ j : Fin (m + 1), ENNReal.ofReal ((432000 * d * ((m : ℝ) + 1) ^ 7) ^ d * (2 * Real.exp (-((A + 1) * m)))) := by
        refine Finset.sum_le_sum fun j _ ↦ (Finset.sum_le_card_nsmul _ _ _ fun z _ ↦ hone z).trans ?_
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hFc j) (by positivity))
    _ = ENNReal.ofReal (2 * (432000 * d) ^ d * ((m : ℝ) + 1) ^ (7 * d + 1) * Real.exp (-((A + 1) * m))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, ← pow_mul]
        push_cast
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hpoly

end ScalarMultifractal.Levels.OneParent
