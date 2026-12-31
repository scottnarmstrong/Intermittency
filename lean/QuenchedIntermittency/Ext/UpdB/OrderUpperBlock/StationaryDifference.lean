module

public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Fresh.Shell.Stationary
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Fresh.Fresh.Geometry
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Fresh.Shell.MeanValue
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation

/-! # The one-shell matrix of a cube against the stationary matrix at the centre

Step 5f(b) of Section 11 (`sections/12-order.tex:233`): for `y` in the inner cube `x + □_{r-1}` and
a shell `r < k ≤ l`, the sub-Gaussian norm of `Ψ_{k,W}(y) - Ψ_k(x)`, `W = x + □_l`, is at most
`C 3^{γk} (3^{-(k-r)/2} + 3^{-(l-k)})`. The passage from large cubes to the stationary matrix uses
that this norm is lower semicontinuous under almost sure convergence.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal Topology

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

private theorem norm_sub_swap (A B C : Mat d) :
    |matrixOperatorNorm (A - B) - matrixOperatorNorm (A - C)| ≤ matrixOperatorNorm (B - C) := by
  simp only [matrixOperatorNorm, map_sub]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev]

private theorem norm_add_split (A B C : Mat d) :
    matrixOperatorNorm (A - C) ≤ matrixOperatorNorm (A - B) + matrixOperatorNorm (B - C) := by
  simp only [matrixOperatorNorm, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

variable [NeZero d]

private theorem measurable_shellMatrix {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {y : Vec d} (hy : y ∈ U) (k : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ oneShellMatrix hU (ω k) y :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_oneShellMatrix hU hy i j).comp (ShellField.measurable_shellCoordinate k)

omit [NeZero d] in
private theorem measurable_norm_sub {f g : (ℤ → ShellField d) → Mat d} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun ω ↦ matrixOperatorNorm (f ω - g ω) :=
  ShellField.continuous_matrixOperatorNorm.measurable.comp (Measurable.of_eval fun _ ↦
    Measurable.of_eval fun _ ↦ (hf.eval.eval).sub (hg.eval.eval))

omit [NeZero d] in
private theorem centre_mem (x : Vec d) (l : ℤ) : x ∈ cube x l :=
  mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)

/-- The matrices of the growing cubes converge almost surely to the stationary matrix. -/
theorem ae_tendsto_oneShellMatrix_cube (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar)
    (k l : ℤ) (x : Vec d) : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n : ℕ ↦ matrixOperatorNorm
      (oneShellMatrix (cube_isDomain x (l + n)) (ω k) x - oneShellStationary x (ω k)))
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_oneShellStationary_bounds d
  let Y (n : ℕ) (ω : ℤ → ShellField d) := matrixOperatorNorm
    (oneShellMatrix (cube_isDomain x (l + n)) (ω k) x - oneShellStationary x (ω k))
  let K := C * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * ((3 : ℝ) ^ k / 3 ^ (l - 1)) ^ d
  have hK : 0 ≤ K := by positivity
  have hYm (n : ℕ) : Measurable (Y n) :=
    measurable_norm_sub (measurable_shellMatrix _ (centre_mem x _) k)
      (measurable_oneShellStationary_eval x k)
  have hY (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * (1 / 3) ^ n) := by
    refine ((hbd M γ cstar hM k x).2.2 _ (cube_isDomain x (l + n)) (3 ^ (l + n - 1))
      (by positivity) (euclideanBall_subset_cube_of_mem_inner (centre_mem x _))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e : (3 : ℝ) ^ k / 3 ^ (l + n - 1) = 3 ^ k / 3 ^ (l - 1) * (1 / 3) ^ n := by
      rw [show l + (n : ℤ) - 1 = l - 1 + n by ring, zpow_add₀ three_ne_zero, zpow_natCast, one_div,
        inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ ((3 : ℝ) ^ n)]
    rw [e, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne d)))
  have hsum : ∫⁻ ω, ∑' n, ENNReal.ofReal (Y n ω ^ 2) ∂M.P.toMeasure ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ ((hYm n).pow_const 2).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hY)
    exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)).mul_left K).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    ((hYm n).pow_const 2).ennreal_ofReal) hsum] with ω hω
  have h₁ := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h₂ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
  have h₃ := (Real.continuous_sqrt.tendsto _).comp h₂
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃
  refine h₃.congr fun n ↦ ?_
  change √(ENNReal.ofReal (Y n ω ^ 2)).toReal = Y n ω
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (matrixOperatorNorm_nonneg _)]

/-- The difference of the matrix of a cube and the stationary matrix, at the centre. -/
theorem exists_psi2Norm_centre_sub_stationary_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (x : Vec d), k ≤ l →
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        (oneShellMatrix (cube_isDomain x l) (ω k) x - oneShellStationary x (ω k))) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ (k - l)) := by
  obtain ⟨C, hC, h⟩ := exists_psi2Norm_oneShellMatrix_sub_trace_le d
  refine ⟨C * 3 ^ ((d : ℝ) / 2), by positivity, fun M γ cstar hM k l x hkl ↦ ?_⟩
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  have hW := measurable_shellMatrix (cube_isDomain x l) (centre_mem x l) k
  have hbd (n : ℕ) : psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
      (oneShellMatrix (cube_isDomain x l) (ω k) x -
        oneShellMatrix (cube_isDomain x (l + n)) (ω k) x)) M.P.toMeasure ≤
      ENNReal.ofReal (C * a * ((3 : ℝ) ^ k / 3 ^ (l - 1)) ^ ((d : ℝ) / 2)) :=
    le_self_add.trans (h M γ cstar hM k _ _ (cube_isDomain x l) (cube_isDomain x (l + n))
      (compare_cube_mono x (by omega)) x (centre_mem x l) _ (by positivity)
      (euclideanBall_subset_cube_of_mem_inner (centre_mem x _)))
  refine (OrderTilt.psi2Norm_le_of_ae_tendsto (by positivity) (fun n ↦ measurable_norm_sub hW
      (measurable_shellMatrix (cube_isDomain x (l + n)) (centre_mem x _) k))
    (.of_forall hbd) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · filter_upwards [ae_tendsto_oneShellMatrix_cube M γ cstar hM k l x] with ω hω
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ norm_sub_swap _ _ _) hω)
  · have e : (3 : ℝ) ^ k / 3 ^ (l - 1) = 3 * 3 ^ (k - l) := by
      rw [← zpow_sub₀ three_ne_zero, ← zpow_one_add₀ three_ne_zero]
      congr 1
      ring
    have hs : (3 : ℝ) ^ (k - l) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hp : ((3 : ℝ) ^ (k - l)) ^ ((d : ℝ) / 2) ≤ 3 ^ (k - l) := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact Real.rpow_le_self_of_le_one (by positivity) hs (by linarith only [hd'])
    rw [e, Real.mul_rpow (by norm_num) (by positivity)]
    calc _ = C * 3 ^ ((d : ℝ) / 2) * a * ((3 : ℝ) ^ (k - l)) ^ ((d : ℝ) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

private theorem increment_le {D s t : ℝ} (hD : 1 ≤ D) (hs₀ : 0 ≤ s) (hs : s ≤ 1) (ht : 0 ≤ t)
    (hts : t ≤ D * s) : t * (1 + Real.posLog t⁻¹) ≤ 2 * D * √s := by
  have hD₀ := zero_le_one.trans hD
  have hss : s ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith only [hs, hs₀])
  rcases ht.eq_or_lt with rfl | ht
  · simpa using by positivity
  rcases le_total t 1 with h1 | h1
  · have hr : 0 < √t := Real.sqrt_pos.2 ht
    have hrt : √t * √t = t := Real.mul_self_sqrt ht.le
    have hlog : Real.posLog t⁻¹ ≤ 2 * ((√t)⁻¹ - 1) := by
      rw [Real.posLog_eq_log (by rw [abs_of_pos (inv_pos.2 ht)]; exact (one_le_inv₀ ht).2 h1)]
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
      have e : Real.log t⁻¹ = 2 * Real.log (√t)⁻¹ := by
        rw [Real.log_inv, Real.log_inv, Real.log_sqrt ht.le]
        ring
      rw [e]
      linarith only [h]
    have h₁ : t * (1 + Real.posLog t⁻¹) ≤ 2 * √t := by
      refine (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) ht.le).trans ?_
      have e : t * (√t)⁻¹ = √t := by
        rw [mul_inv_eq_iff_eq_mul₀ hr.ne', hrt]
      have : t * (1 + 2 * ((√t)⁻¹ - 1)) = 2 * √t - t := by linear_combination 2 * e
      linarith only [this, ht]
    have h₂ : √t ≤ D * √s := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hts.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt hs₀, sq]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD₀ hD) hs₀
    linarith only [h₁, h₂]
  · rw [(Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos (inv_pos.2 ht)]; exact inv_le_one_of_one_le₀ h1),
      add_zero, mul_one]
    have := mul_le_mul_of_nonneg_left hss hD₀
    have h₀ : 0 ≤ D * √s := by positivity
    linarith only [this, hts, h₀]

/-- The matrix of a shell `r < k ≤ l` on `x + □_l`, on the inner cube `x + □_{r-1}`, against the
stationary matrix at the centre. -/
theorem exists_psi2Norm_oneShell_sub_stationary_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l r : ℤ) (x : Vec d), r < k → k ≤ l → ∀ y ∈ cube x (r - 1),
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        (oneShellMatrix (cube_isDomain x l) (ω k) y - oneShellStationary x (ω k))) M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (√((3 : ℝ) ^ (r - k)) + 3 ^ (k - l))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_psi2Norm_centre_sub_stationary_le d hd
  obtain ⟨C₂, hC₂, h₂⟩ := exists_psi2Norm_oneShellMatrix_sub_le d
  have hD : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast one_le_two.trans hd)
  refine ⟨C₁ + C₂ * (2 * √(d : ℝ)), by positivity, fun M γ cstar hM k l r x hrk hkl y hy ↦ ?_⟩
  let a := (3 : ℝ) ^ (γ * (k : ℝ))
  have ha : 0 < a := by positivity
  have hyW : y ∈ cube x l := compare_cube_mono x (by omega) hy
  have hx := centre_mem x l
  let F (ω : ℤ → ShellField d) := matrixOperatorNorm
    (oneShellMatrix (cube_isDomain x l) (ω k) y - oneShellMatrix (cube_isDomain x l) (ω k) x)
  let G (ω : ℤ → ShellField d) := matrixOperatorNorm
    (oneShellMatrix (cube_isDomain x l) (ω k) x - oneShellStationary x (ω k))
  have hF : Measurable F :=
    measurable_norm_sub (measurable_shellMatrix _ hyW k) (measurable_shellMatrix _ hx k)
  have hsplit : psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
      (oneShellMatrix (cube_isDomain x l) (ω k) y - oneShellStationary x (ω k))) M.P.toMeasure ≤
      psi2Norm F M.P.toMeasure + psi2Norm G M.P.toMeasure := by
    refine (psi2Norm_mono_ae (Y := fun ω ↦ F ω + G ω) (.of_forall fun ω ↦ ?_)).trans
      (psi2Norm_add_le hF.aestronglyMeasurable)
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Real.norm_of_nonneg
      (add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _))]
    exact norm_add_split _ _ _
  let t := √(vecNormSq (y - x)) / (3 : ℝ) ^ k
  have hdist : √(vecNormSq (y - x)) ≤ √(d : ℝ) * 3 ^ r := by
    have hc := (mem_cube_iff_norm_sub_lt.1 hy).le
    have h3 : (3 : ℝ) ^ (r - 1) / 2 ≤ 3 ^ r := by
      have : (3 : ℝ) ^ (r - 1) ≤ 3 ^ r := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h0 : (0 : ℝ) < 3 ^ (r - 1) := by positivity
      linarith only [this, h0]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc vecNormSq (y - x) = ∑ i, (y - x) i ^ 2 := by simp only [vecNormSq, vecDot, sq]
      _ ≤ ∑ _i : Fin d, ((3 : ℝ) ^ r) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (y - x) i).trans (hc.trans h3)) 2
      _ = _ := by simp
  have ht := increment_le (D := √(d : ℝ)) (s := 3 ^ (r - k)) (t := t) hD (by positivity)
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) (by positivity) (by
      rw [zpow_sub₀ three_ne_zero, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdist (by positivity))
  have hF' : psi2Norm F M.P.toMeasure ≤
      ENNReal.ofReal (C₂ * a * (2 * √(d : ℝ) * √((3 : ℝ) ^ (r - k)))) := by
    refine (h₂ M γ cstar hM k l x y hyW x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (C₂ * a), ← inv_div (√(vecNormSq (y - x)))]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine (hsplit.trans (add_le_add hF' (h₁ M γ cstar hM k l x hkl))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu : 0 ≤ √((3 : ℝ) ^ (r - k)) := Real.sqrt_nonneg _
  have hv : (0 : ℝ) < 3 ^ (k - l) := by positivity
  have p₁ : 0 ≤ C₁ * a * √((3 : ℝ) ^ (r - k)) := by positivity
  have p₂ : 0 ≤ C₂ * (2 * √(d : ℝ)) * a * 3 ^ (k - l) := by positivity
  change _ + C₁ * a * 3 ^ (k - l) ≤ (C₁ + C₂ * (2 * √(d : ℝ))) * a * _
  linear_combination p₁ + p₂

end QuenchedIntermittency.OrderBlock
