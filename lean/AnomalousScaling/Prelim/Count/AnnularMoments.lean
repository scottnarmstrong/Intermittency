module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Count.CubeSplit
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Pullback.Response
import Algsuperdiff.Section4.Provider.BoundsEaL.MinkowskiLp

/-!
# Moments of the annular columns

AZ 05:274–276. The finite-family maximum is bounded by the sum of the
q-th powers so that its L^q bound uses the q-th root of the cardinality.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

theorem count_cutoff_error_measurable (M : ABKModel d) (y : Vec d) (l m : ℤ)
    {s : ℝ} (hs : 0 < s) :
    Measurable (fun ω : ℤ → ShellField d ↦
      homogErrorS s 1 y l (coeffField M.nu m ω) (sigmaBar M m)) := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine measurable_homogErrorS_of M.nu_pos hR y l
    (fun ω a b ↦ (continuous_coeffField M.nu m ω).matrix_elem a b)
    (fun ω z a b ↦ coeffField_add_swap M.nu m ω z a b) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR y l).2.1)
    hs (Annealed.sigmaBar M m).2
  intro _ _ _ z _ a b
  exact measurable_coeffField_entry_of M.nu m z (Cutoff.measurableSet_lowerTailGoodSet d)
    (fun L _ a b ↦ (ShellField.measurable_eval_entry z a b).comp (measurable_pi_apply L)) a b

theorem count_shifted_error_moment_s (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ H A δ : ℝ, 1 ≤ H ∧ 0 < A ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ δ → ∀ (y : Vec d) (l : ℤ) (q : ℝ), 1 ≤ q → 2 * q ≤ (H * γ)⁻¹ →
        (∫⁻ ω, (ENNReal.ofReal (homogErrorS s 1 y l
          (coeffField M.nu (l - 2) ω) (sigmaBar M (l - 2)) ^ 2)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (A * q * γ) := by
  obtain ⟨H, δ, hH, hδ, hmom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  let A : ℝ := 4 * (9 : ℝ) ^ d * (H * s⁻¹) ^ 2
  have hH₀ := zero_lt_one.trans_le hH
  refine ⟨H, A, min δ (s / 8), hH, by dsimp [A]; positivity,
    lt_min hδ.1 (by positivity), ?_⟩
  intro γ M hM hR hγδ y l q hq hqH
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  let k := l - 2
  let D := descendantsAtScale (originCube d l) k
  let f (z : Vec d) (j : ℤ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (homogErrorS s 1 z j (coeffField M.nu k ω) (sigmaBar M k) ^ 2)
  have hfm (z : Vec d) (j : ℤ) : Measurable (f z j) :=
    ENNReal.measurable_ofReal.comp ((count_cutoff_error_measurable M z j k hs0).pow_const 2)
  have hq₀ := zero_lt_one.trans_le hq
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hs : s ∈ Set.Icc (8 * γ) 1 := by
    refine ⟨?_, hs1⟩
    linarith only [hγδ.trans (min_le_right δ (s / 8))]
  have hcell (z : Vec d) :
      (∫⁻ ω, f z k ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (2 * (H * s⁻¹) ^ 2 * q * γ) := by
    have hm := (hmom γ M hM hR (hγδ.trans (min_le_left ..)) k s hs 1 hI z).2
      (2 * q) (by linarith only [hq]) hqH
    let B := H * s⁻¹ * Real.sqrt (2 * q * γ)
    have hpoint (ω : ℤ → ShellField d) : f z k ω ^ q =
        ENNReal.ofReal (homogErrorS s 1 z k (coeffField M.nu k ω) (sigmaBar M k)) ^
          (2 * q) := by
      dsimp only [f]
      rw [ENNReal.ofReal_pow (homogErrorS_nonneg hs0 _ _ _ _ _),
        ← ENNReal.rpow_natCast_mul]
      norm_num
    have hh := ENNReal.rpow_le_rpow hm (one_div_nonneg.2 hq₀.le)
    change (∫⁻ ω, _ ∂M.P.toMeasure) ^ (1 / q) ≤ (ENNReal.ofReal B ^ (2 * q)) ^ (1 / q) at hh
    simp_rw [hpoint]
    rw [← ENNReal.rpow_mul, show 2 * q * (1 / q) = 2 by field_simp,
      ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ B by dsimp [B]; positivity) (by norm_num : (0 : ℝ) ≤ 2)] at hh
    rw [Real.rpow_two] at hh
    have he : B ^ 2 = 2 * (H * s⁻¹) ^ 2 * q * γ := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact hh.trans_eq (congrArg ENNReal.ofReal he)
  let G (P : TriadicCube d) := f (y + triadicCubeShift P) k
  have hpt (ω : ℤ → ShellField d) : f y l ω ≤ 2 * ∑ P ∈ D, G P ω := by
    have ha := coeffField_isUniformlyElliptic M.nu_pos k ω (rotCube_isDomain hI y l).2.1
    have h := pre_count_cube_error_sq_le_two_generations hI ha
      hs0 hσ
    dsimp only [f, G, k, D]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg]
    exact fun P _ ↦ sq_nonneg _
  have hMink := lintegral_rpow_finsetSum_le (mu := M.P.toMeasure) hq G (fun P ↦ (hfm _ k).aemeasurable) D
  have hcard : D.card = (9 : ℕ) ^ d := by
    have h : k ≤ (originCube d l).scale := by change l - 2 ≤ l; omega
    rw [show D = descendantsAtScale (originCube d l) k from rfl,
      descendantsAtScale_eq_descendantsAtDepth _ h, descendantsAtDepth_card]
    change ((3 : ℕ) ^ d) ^ (l - (l - 2)).toNat = _
    rw [show (l - (l - 2)).toNat = 2 by omega, ← pow_mul, mul_comm d 2, pow_mul]
    norm_num
  change (∫⁻ ω, f y l ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ _
  calc
    _ ≤ (∫⁻ ω, ((2 : ℝ≥0∞) * ∑ P ∈ D, G P ω) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hpt ω) hq₀.le)
        (one_div_nonneg.2 hq₀.le)
    _ = 2 * (∫⁻ ω, (∑ P ∈ D, G P ω) ^ q ∂M.P.toMeasure) ^ (1 / q) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
      rw [lintegral_const_mul _ ((Finset.measurable_fun_sum D fun P _ ↦ hfm (y + triadicCubeShift P) k).pow_const q),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq₀.le),
        ← ENNReal.rpow_mul, show q * (1 / q) = 1 by field_simp, ENNReal.rpow_one]
    _ ≤ 2 * ∑ P ∈ D, ENNReal.ofReal (2 * (H * s⁻¹) ^ 2 * q * γ) :=
      mul_le_mul_right (hMink.trans (Finset.sum_le_sum fun P _ ↦ hcell _)) _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hcard]
      push_cast
      congr 1
      dsimp only [A]
      ring


/-- Uniform moments of the annular columns of the count array, for any exponent `s ∈ (0,1]`. -/
theorem pre_count_annular_column_moment_s (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ H A δ : ℝ, 1 ≤ H ∧ 0 < A ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ δ → ∀ (Cd : ℝ), 100 ≤ Cd → ∀ (T : Finset ℤ) (x : Vec d) (i : ℤ)
          (q : ℝ), 1 ≤ q → 2 * d / s ≤ q → 2 * q ≤ (H * γ)⁻¹ →
        (∫⁻ ω, countZS s Cd M.nu (sigmaBar M) T ω x i ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (A * q * γ) := by
  classical
  obtain ⟨H, K, δ, hH, hK, hδ, hm⟩ := count_shifted_error_moment_s d cstar hcstar s hs0 hs1
  let D : ℝ := 2 * (3 : ℝ) ^ d
  let r := (3 : ℝ) ^ (-(s / 2))
  have hr : 0 < r := Real.rpow_pos_of_pos three_pos _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs0])
  have hD₁ : 1 ≤ D := by
    have hh : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    dsimp only [D]
    linarith only [hh]
  let A := D * K / (1 - r)
  have hA : 0 < A := div_pos (mul_pos (zero_lt_one.trans_le hD₁) hK) (sub_pos.2 hr₁)
  refine ⟨H, A, δ, hH, hA, hδ, ?_⟩
  intro γ M hM hR hγδ Cd hCd T x i q hq hqd hqH
  have hq₀ := zero_lt_one.trans_le hq
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  let p := 1 / q
  have hp : 0 ≤ p := one_div_nonneg.2 hq₀.le
  have hp₁ : p ≤ 1 := (div_le_iff₀ hq₀).2 (by simpa only [one_mul] using hq)
  let B := ENNReal.ofReal (K * q * γ)
  let k (n : ℕ) := i - 1 - (n : ℤ)
  let S (n : ℕ) := whitneyCentres Cd T x i (k n)
  have hS (n : ℕ) := ncard_whitneyCentres_le hCd T x i (k n)
  let J (n : ℕ) (y : Vec d) (ω : ℤ → ShellField d) := ENNReal.ofReal
    (homogErrorS s 1 y (k n) (coeffField M.nu (k n - 2) ω) (sigmaBar M (k n - 2)) ^ 2)
  have hJ (n : ℕ) (y : Vec d) : Measurable (J n y) :=
    ENNReal.measurable_ofReal.comp ((count_cutoff_error_measurable M y (k n) (k n - 2)
      hs0).pow_const 2)
  let V (n : ℕ) (ω : ℤ → ShellField d) := ⨆ y ∈ S n, J n y ω
  have hV (n : ℕ) : Measurable (V n) := by
    have : Countable (S n) := (hS n).1.countable.to_subtype
    have he : V n = fun ω ↦ ⨆ y : S n, J n y ω :=
      funext fun ω ↦ (iSup_subtype'' (S n) (fun y ↦ J n y ω)).symm
    rw [he]
    exact Measurable.iSup fun y : S n ↦ hJ n y
  have hpow (n : ℕ) (y : Vec d) : ∫⁻ ω, J n y ω ^ q ∂M.P.toMeasure ≤ B ^ q := by
    have h := ENNReal.rpow_le_rpow (hm γ M hM hR hγδ y (k n) q hq hqH) hq₀.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq₀.ne', ENNReal.rpow_one] at h
  have hVnorm (n : ℕ) :
      (∫⁻ ω, V n ω ^ q ∂M.P.toMeasure) ^ p ≤
        ENNReal.ofReal (D * (3 : ℝ) ^ (s / 2 * ((n : ℝ) + 1))) * B := by
    let F := (hS n).1.toFinset
    have hpt (ω : ℤ → ShellField d) : V n ω ^ q ≤ ∑ y ∈ F, J n y ω ^ q := by
      change (⨆ y ∈ S n, J n y ω) ^ q ≤ _
      rw [← iSup_subtype'' (S n) (fun y ↦ J n y ω), iSup_rpow_of_pos _ hq₀]
      refine iSup_le fun y : S n ↦ Finset.single_le_sum (f := fun z ↦ J n z ω ^ q) (fun _ _ ↦ zero_le) ?_
      exact (hS n).1.mem_toFinset.2 y.2
    have hi : ∫⁻ ω, V n ω ^ q ∂M.P.toMeasure ≤ (F.card : ℝ≥0∞) * B ^ q := calc
      _ ≤ ∫⁻ ω, ∑ y ∈ F, J n y ω ^ q ∂M.P.toMeasure := lintegral_mono hpt
      _ = ∑ y ∈ F, ∫⁻ ω, J n y ω ^ q ∂M.P.toMeasure :=
        lintegral_finsetSum _ (fun y _ ↦ (hJ n y).pow_const q)
      _ ≤ ∑ _y ∈ F, B ^ q := Finset.sum_le_sum fun y _ ↦ hpow n y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (F.card : ℝ) ≤ D * (3 : ℝ) ^ ((d : ℝ) * ((n : ℝ) + 1)) := by
      have hh := (hS n).2
      rw [Set.ncard_eq_toFinset_card _ (hS n).1] at hh
      change (F.card : ℝ) ≤ D * (3 : ℝ) ^ ((d : ℤ) * (i - k n)) at hh
      rw [← Real.rpow_intCast] at hh
      push_cast at hh
      have he : (i : ℝ) - (k n : ℝ) = n + 1 := by dsimp only [k]; push_cast; ring
      rwa [he] at hh
    have hdi : (d : ℝ) * p ≤ s / 2 := by
      dsimp only [p]
      rw [mul_one_div, div_le_iff₀ hq₀]
      rw [div_le_iff₀ hs0] at hqd
      linarith only [hqd]
    have hpw : (F.card : ℝ) ^ p ≤ D * (3 : ℝ) ^ (s / 2 * ((n : ℝ) + 1)) := calc
      _ ≤ (D * (3 : ℝ) ^ ((d : ℝ) * ((n : ℝ) + 1))) ^ p :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hp
      _ = D ^ p * (3 : ℝ) ^ ((d : ℝ) * p * ((n : ℝ) + 1)) := by
        rw [Real.mul_rpow (zero_le_one.trans hD₁) (by positivity), ← Real.rpow_mul three_pos.le]
        congr 2
        ring
      _ ≤ _ := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hD₁ hp₁).trans_eq (Real.rpow_one D))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hdi (by positivity))) (by positivity) (zero_le_one.trans hD₁)
    have hh := ENNReal.rpow_le_rpow hi hp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_mul,
      show q * p = 1 by dsimp only [p]; field_simp, ENNReal.rpow_one,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp] at hh
    exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpw) _)
  let w (n : ℕ) := (3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))
  let f (n : ℕ) (ω : ℤ → ShellField d) := ENNReal.ofReal (w n) * V n ω
  have hf (n : ℕ) : Measurable (f n) := measurable_const.mul (hV n)
  change (∫⁻ ω, (∑' n, f n ω) ^ q ∂M.P.toMeasure) ^ p ≤ _
  refine (lintegral_rpow_tsum_le_tsum_rpow hq f (fun n ↦ (hf n).aemeasurable)).trans ?_
  have hterm (n : ℕ) :
      (∫⁻ ω, f n ω ^ q ∂M.P.toMeasure) ^ p ≤ ENNReal.ofReal (D * r ^ n) * B := by
    simp only [f, ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
    rw [lintegral_const_mul _ ((hV n).pow_const q), ENNReal.mul_rpow_of_nonneg _ _ hp,
      ← ENNReal.rpow_mul, show q * p = 1 by dsimp only [p]; field_simp, ENNReal.rpow_one]
    refine (mul_le_mul_right (hVnorm n) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ w n by dsimp [w]; positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc
      _ = D * (3 : ℝ) ^ (-(s / 2 * ((n : ℝ) + 1))) := by
        rw [mul_left_comm, show w n = _ from rfl, ← Real.rpow_add three_pos]
        congr 2
        ring
      _ ≤ _ := by
        rw [show r ^ n = (3 : ℝ) ^ (-(s / 2 : ℝ) * n) by
          dsimp only [r]; rw [← Real.rpow_mul_natCast three_pos.le]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (zero_le_one.trans hD₁)
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one hr.le hr₁).mul_left D),
    tsum_mul_left, tsum_geometric_of_lt_one hr.le hr₁, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [A, B]
  rw [div_eq_mul_inv]
  ring

/-- Uniform moments of the annular columns of the count array. -/
theorem pre_count_annular_column_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ H A δ : ℝ, 1 ≤ H ∧ 0 < A ∧ 0 < δ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ δ → ∀ (Cd : ℝ), 100 ≤ Cd → ∀ (T : Finset ℤ) (x : Vec d) (i : ℤ)
          (q : ℝ), 1 ≤ q → 2 * d / (1 / 256 : ℝ) ≤ q → 2 * q ≤ (H * γ)⁻¹ →
        (∫⁻ ω, countZ Cd M.nu (sigmaBar M) T ω x i ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (A * q * γ) :=
  pre_count_annular_column_moment_s d cstar hcstar (1 / 256) (by norm_num) (by norm_num)

end AnomalousScaling
