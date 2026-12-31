module

public import AnomalousScaling.LocalStability.Modified34.Sum
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The fourth moment of the shell series

`‖𝖬_l‖_{L^4} ≤ C` (AZ `sections/12-local-stability.tex:348`), for the weighted series
`locModifiedShells`: `U_l` is covered by `3^{d(l-k)_+}` cubes of scale `k`, and the series is
summed by Minkowski's inequality.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

theorem measurable_locModifiedShells (γ : ℝ) (z' : Vec d) (l n : ℤ) :
    Measurable (locModifiedShells γ z' l n) := by
  have h : ∀ (k : ℤ) (c : ℝ≥0∞), Measurable fun ω : ℤ → ShellField d ↦
      c * Root.shellSize γ k (cube z' l) (ω k) := fun k c ↦
    ((Root.measurable_shellSize γ k _).comp (measurable_pi_apply k)).const_mul c
  exact (Measurable.tsum fun t ↦ h _ _).add (Finset.measurable_sum _ fun k _ ↦ h _ _)

/-- `z + □_l` is covered by `3^{dt}` cubes of scale `l - t`. -/
private theorem modified_cube_cover (z : Vec d) (l : ℤ) (t : ℕ) :
    ∃ w : Fin ((3 ^ t) ^ d) → Vec d, cube z l ⊆ ⋃ i, closure (cube (w i) (l - t)) := by
  set h : ℝ := (3 : ℝ) ^ (l - t) with hh
  have h0 : 0 < h := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ l = h * ((3 ^ t : ℕ) : ℝ) := by
    rw [hh, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ three_ne_zero,
      sub_add_cancel]
  let c : (Fin d → Fin (3 ^ t)) → Vec d := fun a i ↦
    z i - (3 : ℝ) ^ l / 2 + h * (((a i : ℕ) : ℝ) + 1 / 2)
  refine ⟨fun i ↦ c (finFunctionFinEquiv.symm i), fun x hx ↦ ?_⟩
  rw [show cube z l = Metric.ball z ((3 : ℝ) ^ l / 2) from TwoLevel.azDipole_cube_eq_ball z l,
    Metric.mem_ball, dist_pi_lt_iff (half_pos (zpow_pos three_pos _))] at hx
  set u : Fin d → ℝ := fun i ↦ (x i - z i + (3 : ℝ) ^ l / 2) / h with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ by
    have h1 := (abs_lt.1 (Real.dist_eq (x i) (z i) ▸ hx i)).1
    exact div_nonneg (by linarith only [h1]) h0.le
  have huN : ∀ i, ⌊u i⌋₊ < 3 ^ t := fun i ↦ by
    have h1 := (abs_lt.1 (Real.dist_eq (x i) (z i) ▸ hx i)).2
    rw [Nat.floor_lt (hu0 i), hu, div_lt_iff₀ h0, mul_comm, ← hl]
    linarith only [h1]
  refine Set.mem_iUnion.2 ⟨finFunctionFinEquiv fun i ↦ ⟨⌊u i⌋₊, huN i⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [show ∀ y : Vec d, cube y (l - t) = Metric.ball y (h / 2) from
      fun y ↦ TwoLevel.azDipole_cube_eq_ball y _,
    closure_ball _ (half_pos h0).ne', Metric.mem_closedBall, dist_pi_le_iff (half_pos h0).le]
  intro i
  have hxi : x i = z i - (3 : ℝ) ^ l / 2 + h * u i := by
    rw [hu, mul_div_cancel₀ _ h0.ne']
    ring
  have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (hu0 i)) h0.le
  have h2 := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (u i)).le h0.le
  rw [Real.dist_eq, abs_le, hxi]
  simp only [c]
  constructor <;> linarith only [h1, h2]

private theorem modified_eLpNorm_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c : ℝ≥0∞) {F : α → ℝ≥0∞} (hF : Measurable F) :
    eLpNorm (fun ω ↦ c * F ω) 4 μ = c * eLpNorm F 4 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top
      (hF.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
  rw [lintegral_const_mul _ (hF.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), ← ENNReal.rpow_mul]
  norm_num

/-- Minkowski's inequality in `L^4` for a series of nonnegative functions. -/
private theorem modified_eLpNorm_tsum_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : ℕ → α → ℝ≥0∞} (hF : ∀ t, Measurable (F t)) :
    eLpNorm (fun ω ↦ ∑' t, F t ω) 4 μ ≤ ∑' t, eLpNorm (F t) 4 μ := by
  have hS : ∀ N, Measurable fun ω ↦ ∑ t ∈ Finset.range N, F t ω := fun N ↦
    Finset.measurable_sum _ fun t _ ↦ hF t
  have hform : ∀ G : α → ℝ≥0∞, Measurable G →
      eLpNorm G 4 μ ^ (4 : ℝ) = ∫⁻ ω, G ω ^ (4 : ℝ) ∂μ := fun G hG ↦ by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top
      hG.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [← ENNReal.rpow_le_rpow_iff (z := 4) (by norm_num),
    hform _ (Measurable.tsum hF)]
  have hpow : ∀ ω, (∑' t, F t ω) ^ (4 : ℝ) =
      ⨆ N, (∑ t ∈ Finset.range N, F t ω) ^ (4 : ℝ) := fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow 4 (by norm_num)).map_iSup _
  simp_rw [hpow]
  rw [lintegral_iSup (fun N ↦ (hS N).pow_const _) fun a b h ω ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) (by norm_num)]
  refine iSup_le fun N ↦ ?_
  rw [← hform _ (hS N)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hfun : (fun ω ↦ ∑ t ∈ Finset.range N, F t ω) = ∑ t ∈ Finset.range N, F t := by
    funext ω
    rw [Finset.sum_apply]
  rw [hfun]
  exact (eLpNorm_sum_le (by norm_num)).trans (ENNReal.sum_le_tsum _)

/-- `‖𝖬_l‖_{L^4} ≤ C`, uniformly in the model, the cube and the cutoff. -/
theorem exists_eLpNorm_locModifiedShells_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (z' : Vec d) (l n : ℤ),
      eLpNorm (locModifiedShells M.gamma z' l n) 4 M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨Cs, hCs, hshell⟩ := Root.eLpNorm_shellSize_le
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  set r : ℝ := (3 : ℝ) ^ (-(1 / 128) : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set g : ℕ → ℝ := fun t ↦ (1 + t) * r ^ t with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (by positivity) (pow_nonneg hr0 _)
  have hgs : Summable g := by
    have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    refine ((summable_geometric_of_lt_one hr0 hr1).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 hn)).congr fun t ↦ ?_
    rw [hg, pow_one]
    ring
  have hG0 : 0 ≤ ∑' t, g t := tsum_nonneg hg0
  set A : ℝ := Cs * (3 + 2 * d) with hA
  have hA0 : 0 ≤ A := mul_nonneg hCs0 (by positivity)
  have h3A : 3 * Cs ≤ A := by
    rw [hA, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hCs0
  refine ⟨A * (∑' t, g t) + A * (∑' t, g t), by positivity, fun M z' l n ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  set F : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
    Root.shellSize M.gamma k (cube z' l) (ω k) with hF
  have hFm : ∀ k, Measurable (F k) := fun k ↦
    (Root.measurable_shellSize M.gamma k _).comp (measurable_pi_apply k)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmom : ∀ (k : ℤ) (N : ℕ) (w : Fin N → Vec d), cube z' l ⊆ (⋃ i, closure (cube (w i) k)) →
      ∀ B : ℝ, Real.log (1 + N) ≤ B → 1 ≤ B →
        eLpNorm (F k) 4 μ ≤ ENNReal.ofReal (Cs * (2 + B)) := by
    intro k N w hw B hB hB1
    have h := hshell d M k _ N w hw 4 (by norm_num)
    rw [ENNReal.ofReal_ofNat, h4] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) hCs0))
    refine (Real.sqrt_le_sqrt hB).trans (Real.sqrt_le_iff.2 ⟨zero_le_one.trans hB1, ?_⟩)
    exact le_self_pow₀ hB1 two_ne_zero
  -- the scales below `l`
  have hlow : ∀ t : ℕ, eLpNorm (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((t : ℝ) / 128))) *
      F (l - t) ω) 4 μ ≤ ENNReal.ofReal (A * g t) := by
    intro t
    obtain ⟨w, hw⟩ := modified_cube_cover z' l t
    have hlog : Real.log (1 + (((3 ^ t) ^ d : ℕ) : ℝ)) ≤ 1 + 2 * d * t := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (t * d) := one_le_pow₀ (by norm_num)
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      refine (Real.log_le_log (by positivity) (show (1 : ℝ) + 3 ^ (t * d) ≤ 2 * 3 ^ (t * d) by
        linarith only [h1])).trans ?_
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos three_pos).trans (by norm_num)
      refine add_le_add h2 ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans_eq ?_)
      push_cast
      ring
    have h := hmom (l - t) _ w hw _ hlog (le_add_of_nonneg_right (by positivity))
    have hrt : (3 : ℝ) ^ (-((t : ℝ) / 128)) = r ^ t := by
      rw [hr, ← Real.rpow_mul_natCast zero_le_three]
      congr 1
      ring
    rw [modified_eLpNorm_const_mul μ _ (hFm _), hrt]
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : Cs * (2 + (1 + 2 * d * t)) ≤ A * (1 + t) := by
      rw [hA, mul_assoc Cs]
      refine mul_le_mul_of_nonneg_left ?_ hCs0
      have : (0 : ℝ) ≤ 3 * t + 2 * d := by positivity
      linarith only [this]
    refine (mul_le_mul_of_nonneg_left h5 (pow_nonneg hr0 _)).trans_eq ?_
    rw [hg]
    ring
  -- the scales above `l`
  have hhigh : ∀ j : ℕ, eLpNorm (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^
      (-(1 - M.gamma) * (((l + 1 + j : ℤ) : ℝ) - l))) * F (l + 1 + j) ω) 4 μ ≤
        ENNReal.ofReal (A * g j) := by
    intro j
    have hγ4 : M.gamma ≤ 1 / 4 := M.shellPrefix.gamma_le_quarter
    have hmono : cube z' l ⊆ cube z' (l + 1 + j) := by
      have hb : ∀ k : ℤ, cube z' k = Metric.ball z' ((3 : ℝ) ^ k / 2) := fun k ↦
        TwoLevel.azDipole_cube_eq_ball z' k
      rw [hb l, hb (l + 1 + j)]
      exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num)
          (show l ≤ l + 1 + (j : ℤ) by omega)) zero_le_two)
    have hcov : cube z' l ⊆ ⋃ _ : Fin 1, closure (cube z' (l + 1 + j)) := fun x hx ↦
      Set.mem_iUnion.2 ⟨0, subset_closure (hmono hx)⟩
    have h := hmom (l + 1 + j) 1 (fun _ ↦ z') hcov 1
      (by
        rw [Nat.cast_one, one_add_one_eq_two]
        exact (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)) le_rfl
    have hw : (3 : ℝ) ^ (-(1 - M.gamma) * (((l + 1 + j : ℤ) : ℝ) - l)) ≤ r ^ j := by
      rw [hr, ← Real.rpow_mul_natCast zero_le_three]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have h1 : 0 ≤ (3 / 4 - M.gamma) * ((j : ℝ) + 1) :=
        mul_nonneg (by linarith only [hγ4]) (by positivity)
      have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith only [h1, h2, hγ4]
    rw [modified_eLpNorm_const_mul μ _ (hFm _)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) h).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : Cs * (2 + 1) ≤ A * (1 + j) := by
      rw [show Cs * (2 + 1) = 3 * Cs by ring]
      exact h3A.trans (le_mul_of_one_le_right hA0 (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    refine (mul_le_mul_of_nonneg_left h5 (pow_nonneg hr0 _)).trans_eq ?_
    rw [hg]
    ring
  have hsum : ∑' t, ENNReal.ofReal (A * g t) = ENNReal.ofReal (A * ∑' t, g t) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg hA0 (hg0 t)) (hgs.mul_left A),
      tsum_mul_left]
  set P : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∑' t : ℕ,
    ENNReal.ofReal ((3 : ℝ) ^ (-((t : ℝ) / 128))) * F (l - t) ω with hP
  set w : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal ((3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - l))) * F k ω with hw
  have hwm : ∀ k, Measurable (w k) := fun k ↦ (hFm k).const_mul _
  have hsplit : locModifiedShells M.gamma z' l n = P + ∑ k ∈ Finset.Ioc l n, w k := by
    funext ω
    rw [Pi.add_apply, Finset.sum_apply]
    rfl
  have hPm : Measurable P := Measurable.tsum fun t ↦ (hFm _).const_mul _
  rw [hsplit, ENNReal.ofReal_add (mul_nonneg hA0 hG0) (mul_nonneg hA0 hG0)]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
  · refine (modified_eLpNorm_tsum_le μ fun t ↦ (hFm _).const_mul _).trans ?_
    exact (ENNReal.tsum_le_tsum hlow).trans_eq hsum
  · refine (eLpNorm_sum_le (by norm_num)).trans ?_
    have himage : Finset.Ioc l n =
        (Finset.range (n - l).toNat).image fun j : ℕ ↦ l + 1 + (j : ℤ) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · exact fun h ↦ ⟨(k - l - 1).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himage, Finset.sum_image fun a _ b _ h ↦ by omega]
    exact (Finset.sum_le_sum fun j _ ↦ hhigh j).trans
      ((ENNReal.sum_le_tsum _).trans_eq hsum)

end AnomalousScaling.LocalStability
