module

public import LagrangianIntermittency.Ext.Floor.BadScales.Shell
import LagrangianIntermittency.Ext.Floor.BadScales.Counts
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Independence.Integration

/-! # The long-shell remainder

A weighted Jensen estimate uses the independent diagonal charges at each
fixed offset. Monotone finite truncations apply the estimate to the
nonnegative series in `sections/06-floor.tex:176–177,197–201`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

private theorem floorBad_convex_exp_square_sum (S : Finset ℤ) :
    ConvexOn ℝ Set.univ (fun f : ℤ → ℝ ↦ Real.exp ((∑ k ∈ S, f k ^ 2) / 4)) := by
  have hc : ConvexOn ℝ Set.univ (fun f : ℤ → ℝ ↦ ∑ k ∈ S, f k ^ 2) := by
    refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
    change (∑ k ∈ S, (a * f k + b * g k) ^ 2) ≤ a * (∑ k ∈ S, f k ^ 2) + b * (∑ k ∈ S, g k ^ 2)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even 2)).2
      (Set.mem_univ (f k)) (Set.mem_univ (g k)) ha hb hab
  have hdiv : ConvexOn ℝ Set.univ (fun f : ℤ → ℝ ↦ (∑ k ∈ S, f k ^ 2) / 4) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hc.smul (by norm_num : (0 : ℝ) ≤ 4⁻¹)
  refine ⟨convex_univ, fun f hf g hg a b ha hb hab ↦ ?_⟩
  exact (Real.exp_le_exp.2 (hdiv.2 hf hg ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

private theorem floorBad_geom_weights (n : ℕ) :
    ∑ l ∈ Finset.range n, (1 / 3 : ℝ) * (2 / 3) ^ l ≤ 1 := by
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1) n]
  norm_num
  have hn : 0 ≤ (2 / 3 : ℝ) ^ n := by positivity
  linarith

private theorem floorBad_lintegral_finite_long {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℤ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hmom : ∀ j, (∫⁻ ω, ENNReal.ofReal (Real.exp (X j ω ^ 2 / 4)) ∂μ) ≤ 2)
    (S : Finset ℤ) (n : ℕ) :
    let w : ℕ → ℝ := fun l ↦ (1 / 3) * (2 / 3) ^ l
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k ∈ S,
      (∑ l ∈ Finset.range n, w l * X (k + (l : ℤ) + 1) ω) ^ 2) / 4)) ∂μ) ≤
      (2 : ℝ≥0∞) ^ S.card := by
  intro w
  let F : (ℤ → ℝ) → ℝ := fun f ↦ Real.exp ((∑ k ∈ S, f k ^ 2) / 4)
  let Y : ℕ → ℤ → Ω → ℝ := fun l k ↦ X (k + (l : ℤ) + 1)
  let W : ℝ := 1 - ∑ l ∈ Finset.range n, w l
  have hW : 0 ≤ W := sub_nonneg.2 (floorBad_geom_weights n)
  have hw (l : ℕ) : 0 ≤ w l := by dsimp [w]; positivity
  have hsum : W + ∑ l ∈ Finset.range n, w l = 1 := by dsimp [W]; ring
  have hJ (ω : Ω) : F (fun k ↦ ∑ l ∈ Finset.range n, w l * Y l k ω) ≤
      W + ∑ l ∈ Finset.range n, w l * F (fun k ↦ Y l k ω) := by
    have h := (floorBad_convex_exp_square_sum S).map_add_sum_le
      (t := Finset.range n) (w := w) (v := W) (p := fun l k ↦ Y l k ω) (q := 0)
      (fun l _ ↦ hw l) hsum (fun _ _ ↦ Set.mem_univ _) hW (Set.mem_univ _)
    change F (W • (0 : ℤ → ℝ) + ∑ l ∈ Finset.range n, w l • (fun k ↦ Y l k ω)) ≤
      W • F 0 + ∑ l ∈ Finset.range n, w l • F (fun k ↦ Y l k ω) at h
    have heq : (∑ l ∈ Finset.range n, w l • (fun k ↦ Y l k ω)) =
        (fun k ↦ ∑ l ∈ Finset.range n, w l * Y l k ω) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [smul_zero, zero_add, heq, smul_eq_mul,
      show F 0 = 1 by simp [F], mul_one] using h
  have hF (l : ℕ) : (∫⁻ ω, ENNReal.ofReal (F (fun k ↦ Y l k ω)) ∂μ) ≤
      (2 : ℝ≥0∞) ^ S.card := by
    let V : ℤ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (Real.exp (Y l k ω ^ 2 / 4))
    have hV (k : ℤ) : Measurable (V k) :=
      ENNReal.measurable_ofReal.comp (((hX _).pow_const 2).div_const 4).exp
    have hfun (k : ℤ) : V k = (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t ^ 2 / 4))) ∘
        X (k + (l : ℤ) + 1) := rfl
    have hindV : iIndepFun V μ := by
      rw [funext hfun]
      exact (iIndepFun.precomp (g := fun k : ℤ ↦ k + (l : ℤ) + 1)
        (by intro a b hab; dsimp at hab; omega) hind).comp _ (fun _ ↦ by fun_prop)
    have hprod (ω : Ω) : ENNReal.ofReal (F (fun k ↦ Y l k ω)) = ∏ k ∈ S, V k ω := by
      dsimp only [F, V]
      rw [Finset.sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    calc
      _ = ∏ k ∈ S, ∫⁻ ω, V k ω ∂μ := by
        simp_rw [hprod]
        exact lintegral_prod_eq_prod_lintegral_of_indepFun S V hindV hV
      _ ≤ ∏ _k ∈ S, (2 : ℝ≥0∞) := Finset.prod_le_prod fun k _ ↦ hmom (k + (l : ℤ) + 1)
      _ = _ := Finset.prod_const _
  have h_meas (l : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (F (fun k ↦ Y l k ω))) :=
    ENNReal.measurable_ofReal.comp
      (((Finset.measurable_fun_sum S (fun k _ ↦ (hX _).pow_const 2)).div_const 4).exp)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal W +
        ∑ l ∈ Finset.range n, ENNReal.ofReal (w l) * ENNReal.ofReal (F (fun k ↦ Y l k ω)) ∂μ := by
      refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hJ ω)).trans_eq ?_
      rw [ENNReal.ofReal_add hW (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (Real.exp_pos _).le),
        ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg (hw l) (Real.exp_pos _).le)]
      simp_rw [ENNReal.ofReal_mul (hw _)]
      rfl
    _ = ENNReal.ofReal W + ∑ l ∈ Finset.range n, ENNReal.ofReal (w l) *
        (∫⁻ ω, ENNReal.ofReal (F (fun k ↦ Y l k ω)) ∂μ) := by
      have hsum' := lintegral_finsetSum (μ := μ) (Finset.range n)
        (f := fun l ω ↦ ENNReal.ofReal (w l) * ENNReal.ofReal (F (fun k ↦ Y l k ω)))
        (fun l _ ↦ measurable_const.mul (h_meas l))
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hsum']
      simp_rw [lintegral_const_mul _ (h_meas _)]
    _ ≤ ENNReal.ofReal W * (2 : ℝ≥0∞) ^ S.card +
        ∑ l ∈ Finset.range n, ENNReal.ofReal (w l) * (2 : ℝ≥0∞) ^ S.card := by
      refine add_le_add ?_ (Finset.sum_le_sum fun l _ ↦ mul_le_mul_right (hF l) _)
      calc
        ENNReal.ofReal W = ENNReal.ofReal W * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (one_le_pow₀ (by norm_num)) _
    _ = _ := by
      rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hw l),
        ← ENNReal.ofReal_add hW (Finset.sum_nonneg fun l _ ↦ hw l), hsum, ENNReal.ofReal_one, one_mul]

private theorem floorBad_measure_long_normalized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℤ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hx0 : ∀ j ω, 0 ≤ X j ω) (hind : iIndepFun X μ)
    (hmom : ∀ j, (∫⁻ ω, ENNReal.ofReal (Real.exp (X j ω ^ 2 / 4)) ∂μ) ≤ 2)
    (S : Finset ℤ) (t : ℝ) (ht : 0 ≤ t) :
    μ (⋂ k ∈ S, {ω | ENNReal.ofReal t < ∑' l : ℕ,
      ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3) ^ l * X (k + (l : ℤ) + 1) ω)}) ≤
      ENNReal.ofReal (Real.exp (-((t ^ 2 / 4 - Real.log 2) * S.card))) := by
  let w : ℕ → ℝ := fun l ↦ (1 / 3 : ℝ) * (2 / 3) ^ l
  let P (k : ℤ) (n : ℕ) (ω : Ω) : ℝ := ∑ l ∈ Finset.range n, w l * X (k + (l : ℤ) + 1) ω
  let E (n : ℕ) : Set Ω := ⋂ k ∈ S, {ω | t < P k n ω}
  have hw (l : ℕ) : 0 ≤ w l := by dsimp [w]; positivity
  have he (k : ℤ) (n : ℕ) (ω : Ω) : ENNReal.ofReal (P k n ω) =
      ∑ l ∈ Finset.range n, ENNReal.ofReal (w l * X (k + (l : ℤ) + 1) ω) :=
    ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (hw l) (hx0 _ _)
  have hmono (k : ℤ) (ω : Ω) : Monotone (fun n ↦ P k n ω) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
      (fun l _ _ ↦ mul_nonneg (hw l) (hx0 _ _))
  have hcover : (⋂ k ∈ S, {ω | ENNReal.ofReal t < ∑' l : ℕ,
      ENNReal.ofReal (w l * X (k + (l : ℤ) + 1) ω)}) ⊆ ⋃ n, E n := by
    intro ω hω
    have hk (k : ℤ) (hk : k ∈ S) : ∀ᶠ n in Filter.atTop, t < P k n ω := by
      have hh := Set.mem_iInter₂.1 hω k hk
      change ENNReal.ofReal t < ∑' l : ℕ, ENNReal.ofReal (w l * X (k + (l : ℤ) + 1) ω) at hh
      rw [ENNReal.tsum_eq_iSup_nat] at hh
      obtain ⟨n, hn'⟩ := lt_iSup_iff.1 hh
      rw [← he] at hn'
      have hs : t < P k n ω := lt_of_not_ge fun h ↦
        (not_le_of_gt hn') (ENNReal.ofReal_le_ofReal h)
      exact Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hs.trans_le (hmono k ω hm)⟩
    obtain ⟨n, hn'⟩ := (S.eventually_all.2 hk).exists
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 hn'⟩
  have hE : Monotone E := by
    intro n m hnm ω hω
    exact Set.mem_iInter₂.2 fun k hk ↦ (Set.mem_iInter₂.1 hω k hk).trans_le (hmono k ω hnm)
  refine (measure_mono hcover).trans ?_
  rw [hE.measure_iUnion]
  apply iSup_le
  intro n
  let B : ℝ := t ^ 2 * S.card / 4
  let V (ω : Ω) := ENNReal.ofReal (Real.exp ((∑ k ∈ S, P k n ω ^ 2) / 4 - B))
  have hV : Measurable V := by
    have hm (k : ℤ) : Measurable (P k n) :=
      Finset.measurable_fun_sum _ (fun l _ ↦ (hX _).const_mul _)
    exact ENNReal.measurable_ofReal.comp
      ((((Finset.measurable_fun_sum S (fun k _ ↦ (hm k).pow_const 2)).div_const _).sub_const _).exp)
  refine (meas_le_lintegral₀ hV.aemeasurable (fun ω hω ↦ ?_)).trans ?_
  · have hs : t ^ 2 * S.card ≤ ∑ k ∈ S, P k n ω ^ 2 := by
      calc
        _ = ∑ _k ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun k hk ↦
          pow_le_pow_left₀ ht ((Set.mem_iInter₂.1 hω k hk : t < P k n ω).le) 2
    exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by dsimp [B]; linarith))
  · have hv (ω : Ω) : V ω = ENNReal.ofReal (Real.exp (-B)) *
        ENNReal.ofReal (Real.exp ((∑ k ∈ S, P k n ω ^ 2) / 4)) := by
      dsimp only [V]
      rw [sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hv]
    rw [lintegral_const_mul]
    · refine (mul_le_mul_right (floorBad_lintegral_finite_long μ X hX hind hmom S n) _).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      dsimp only [B]
      ring
    · have hm (k : ℤ) : Measurable (P k n) :=
        Finset.measurable_fun_sum _ (fun l _ ↦ (hX _).const_mul _)
      exact ENNReal.measurable_ofReal.comp
        (((Finset.measurable_fun_sum S (fun k _ ↦ (hm k).pow_const 2)).div_const _).exp)

private def floorBad_laterIndex (k : ℤ) : ℕ ≃ {j : ℤ // k < j} where
  toFun l := ⟨k + l + 1, by omega⟩
  invFun j := (j.1 - k - 1).toNat
  left_inv l := by dsimp; omega
  right_inv j := by apply Subtype.ext; have := j.2; dsimp; omega

private theorem floorBad_long_weight (l : ℕ) :
    (3 : ℝ) ^ (-((l : ℝ) + 1) / 2) ≤ (2 / 3 : ℝ) ^ l := by
  have hbase : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rw [inv_eq_one_div, div_le_iff₀ hs]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  calc
    _ = ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (l + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    _ ≤ (2 / 3 : ℝ) ^ (l + 1) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)

private theorem floorBad_long_subset {Ω : Type*} (X : ℤ → Ω → ℝ)
    (hx : ∀ j ω, 0 ≤ X j ω) (k : ℤ) (T : ℝ) :
    {ω | ENNReal.ofReal T <
      ∑' j : {j : ℤ // k < j}, ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * X j.1 ω)}
    ⊆ {ω | ENNReal.ofReal (T / 3) < ∑' l : ℕ,
          ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3) ^ l * X (k + (l : ℤ) + 1) ω)} := by
  intro ω hω
  change ENNReal.ofReal T <
    ∑' j : {j : ℤ // k < j}, ENNReal.ofReal
      ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * X j.1 ω) at hω
  rw [← (floorBad_laterIndex k).tsum_eq] at hω
  have hdom :
      ∑' l : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((l : ℝ) + 1) / 2) * X (k + (l : ℤ) + 1) ω)
      ≤ (3 : ℝ≥0∞) * ∑' l : ℕ,
          ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3) ^ l * X (k + (l : ℤ) + 1) ω) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l ↦ ?_
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2 / 3 : ℝ) ^ l * X (k + (l : ℤ) + 1) ω :=
        mul_le_mul_of_nonneg_right (floorBad_long_weight l) (hx _ _)
      _ = _ := by ring
  have hc (l : ℕ) : (((floorBad_laterIndex k l : ℤ) - k : ℤ) : ℝ) = (l : ℝ) + 1 := by
    change (((k + (l : ℤ) + 1 - k : ℤ) : ℝ)) = _
    push_cast
    ring
  simp_rw [hc] at hω
  have hlt : ENNReal.ofReal T < (3 : ℝ≥0∞) * _ := hω.trans_le hdom
  change ENNReal.ofReal (T / 3) < ∑' l : ℕ,
    ENNReal.ofReal ((1 / 3 : ℝ) * (2 / 3) ^ l * X (k + (l : ℤ) + 1) ω)
  by_contra! h
  have hmul := mul_le_mul_right h (3 : ℝ≥0∞)
  have heq : (3 : ℝ≥0∞) * ENNReal.ofReal (T / 3) = ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [heq] at hmul
  exact (not_le_of_gt hlt) hmul

/-- Long-shell contributions exceed a common level at a quarter of the
indices with exponentially small probability. -/
theorem floorBad_long_count (M : ABKModel d) (x : Vec d) (I : Finset ℤ)
    (T : ℝ) (hT : 0 ≤ T) (hA : Real.log 2 ≤ T ^ 2 / 36) :
    let badX : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
      {ω | ENNReal.ofReal T < ∑' j : {j : ℤ // k < j},
        ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * floorCharge M j.1 j.1 le_rfl x ω.1)}
    let EX := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badX k}.ncard : ℝ)}
    MeasurableSet EX ∧ (Cutoff.cutoffSampleLaw M).toMeasure EX ≤
      ENNReal.ofReal (Real.exp (-(T ^ 2 / 144 - (5 / 4) * Real.log 2) * I.card)) := by
  intro badX EX
  let X (j : ℤ) := floorCharge M j j le_rfl x
  have hX (j : ℤ) : Measurable (X j) :=
    (floorCharge_measurable_shell M j j le_rfl x).comp (measurable_pi_apply j)
  have hind : iIndepFun X M.P.toMeasure :=
    M.shellPrefix.independent.comp
      (fun j s ↦ floorCharge M j j le_rfl x (fun _ ↦ s))
      (fun j ↦ floorCharge_measurable_shell M j j le_rfl x)
  have hval : Measurable (Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d) :=
    measurable_subtype_coe
  have hmeas (k : ℤ) : MeasurableSet (badX k) :=
    measurableSet_lt measurable_const (Measurable.tsum fun j ↦
      ENNReal.measurable_ofReal.comp (((hX j.1).comp hval).const_mul _))
  refine ⟨measurableSet_le measurable_const
    (floorBad_measurable_ncard (Ω := Cutoff.CutoffSample d) (I : Set ℤ) badX (fun k _ ↦ hmeas k)), ?_⟩
  let A : ℝ := T ^ 2 / 36 - Real.log 2
  have hbound := floorBad_measure_count (Cutoff.cutoffSampleLaw M).toMeasure I badX A
    (sub_nonneg.2 hA) (fun S _ ↦ ?_)
  · refine hbound.trans_eq ?_
    congr 2
    dsimp only [A]
    ring
  · let Q (k : ℤ) : Set (ℤ → ShellField d) := {ω | ENNReal.ofReal T <
        ∑' j : {j : ℤ // k < j}, ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * X j.1 ω)}
    have he : (⋂ k ∈ S, badX k) =
        (Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d) ⁻¹' (⋂ k ∈ S, Q k) := by
      rw [Set.preimage_iInter₂]
      rfl
    rw [he, Provider.Stream.measure_preimage_val_cutoffSampleLaw]
    have hn (j : ℤ) (ω : ℤ → ShellField d) := floorCharge_nonneg M j j le_rfl x ω
    refine (measure_mono (Set.iInter₂_mono fun k _ ↦ floorBad_long_subset X hn k T)).trans ?_
    refine (floorBad_measure_long_normalized M.P.toMeasure X hX hn hind
      (fun j ↦ floorCharge_diagonal_exp_sq M j x) S (T / 3) (by positivity)).trans_eq ?_
    congr 2
    dsimp only [A]
    ring

end

end LagrangianIntermittency
