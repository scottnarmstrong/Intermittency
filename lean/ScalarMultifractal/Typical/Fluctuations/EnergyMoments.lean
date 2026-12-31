module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Dissipation.Moments.Osc.Directional
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Frozen.eq_cubeMatrix_iff
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Genealogy.Split.Main.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ScalarMultifractal.Typical.Fluctuations.OneStep

/-! # Moments for the comparison of the energy with the gradient (Lemma 10.10)

Source: `sections/10b-heights.tex:105-120`. The fourth moment of the columns of the cell matrices,
the second and fourth moments of the error of a cube, and a deterministic inequality between the
energy density and the squared mean gradient of a cell. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- Powers of `γ` and its logarithm against `γ^{1/8}`. -/
theorem rate_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ ≤ γ ^ (1 / 8 : ℝ) ∧ Real.sqrt γ ≤ γ ^ (1 / 8 : ℝ) ∧ Real.sqrt γ * |Real.log γ| ≤
      3 * γ ^ (1 / 8 : ℝ) ∧
      γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) ≤ 2 * γ ^ (1 / 8 : ℝ) := by
  have hp : 0 < γ ^ (1 / 8 : ℝ) := by positivity
  have h1 (s : ℝ) (hs : 0 < s) : γ ^ s * |Real.log γ| ≤ 1 / s := by
    have h := (Real.abs_log_mul_self_rpow_lt γ s hγ hγ1 hs).le
    rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hγ s), mul_comm] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← Real.rpow_one γ]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  · rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 8 + 3 / 8 by norm_num, Real.rpow_add hγ,
      mul_assoc, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((h1 (3 / 8) (by norm_num)).trans (by norm_num)) hp.le
  · have h2 : (γ ^ (1 / 4 : ℝ) * |Real.log γ|) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
             ((h1 (1 / 4) (by norm_num)).trans (by norm_num)) (by norm_num)
        _ = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul hγ.le] at h2
    norm_num at h2
    rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.rpow_add hγ, mul_assoc, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num; exact h2) hp.le

theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h]), abs_of_nonpos h]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- The squared length of a column is continuous in the matrix. -/
theorem continuous_sq_column (ξ : Vec d) : Continuous fun A : Mat d ↦
    vecNorm (matVecMul A ξ) ^ 2 := by
  refine (Fresh.Vector.continuous_euclideanVecNorm.comp ?_).pow 2
  unfold matVecMul
  fun_prop

/-- The squared length of a column is measurable in the matrix. -/
theorem measurable_sq_column (ξ : Vec d) : Measurable fun A : Mat d ↦
    vecNorm (matVecMul A ξ) ^ 2 := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  exact (continuous_sq_column ξ).measurable

/-- The fourth moment of the columns is at most `C e^{C H}`. -/
theorem exists_column_fourth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
        haveI := neZero_of_model M
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) ^ 2) ^ 2)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.exp (6 * height M.nu γ cstar m n)) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exists_structureFn_le d hd cstar hcstar κ hκ 4 (by norm_num)
  refine ⟨(d : ℝ) ^ (4 / 2 : ℝ) * C, γ₀, by positivity, hγ₀,
    fun γ hγ hle M hM hrot n m hnm hρ ξ hξ ↦ ?_⟩
  have := neZero_of_model M
  have hc (y : cellIndex d n (m - 2)) : SecondOrder.soCentre n (n + 2) y = y.1 := by
    apply SecondOrder.soCentre_eq le_rfl
    · simp
    · simp only [sub_self, add_sub_cancel_right]
      exact Proof.recurrence_zero_mem_cellIndex d _ _
  have hQ (y : cellIndex d n (m - 2)) : cube (latticePt n y.1) n ⊆ cube 0 m := by
    have h := cell_subset_cube (d := d) hnm (z := 0) (z' := y.1)
      (by simpa only [sub_zero] using y.2)
    change cube (latticePt n y.1) n ⊆ cube (latticePt n 0) m at h
    simpa only [TwoLevel.latticePt_zero] using h
  have h := osc_ancestor_moment_le hd hcstar M hM hrot ξ hξ (le_refl n) hnm (p := 4) (by norm_num)
  simp only [hc] at h
  have hA : growthExponent d 4 ≤ 4 := by
    unfold growthExponent
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hH0 : 0 ≤ height M.nu γ cstar m n := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  calc _ = ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y : cellIndex d n (m - 2) ↦
        vecNorm (cubeAverage M.nu_pos m 0 ω (cube (latticePt n y.1) n) ξ) ^ (4 : ℝ))
          ∂M.P.toMeasure := by
        refine lintegral_congr fun ω ↦ ?_
        congr 2
        funext y
        rw [(eq_cubeMatrix_iff M.nu_pos m 0 _ (cube_isDomain _ _) (hQ y) ω _).1 rfl ξ, ← pow_mul,
          show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul' le_rfl (H γ hγ hle M hM hrot n m m hnm le_rfl hρ ξ hξ)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by
          positivity))
        exact mul_le_mul_of_nonneg_right (by linarith) hH0

/-- The second and fourth moments of the error of a cube. -/
theorem exists_cubeError_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (m : ℤ) (x : Vec d) (l : ℤ), l ≤ m →
        Measurable (cubeError M m x l (1 / 32)) ∧ (∀ ω, 0 ≤ cubeError M m x l (1 / 32) ω) ∧
        ∫⁻ ω, ENNReal.ofReal
          ((cubeError M m x l (1 / 32) ω ^ 2 + cubeError M m x l (1 / 32) ω ^ 4) / Real.sqrt γ)
          ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨C, c, γ₀, hC, hc, hγ₀, H⟩ := cubeError_moment_le d hd cstar hcstar κ hκ
  refine ⟨2 * C ^ 2 + 16 * C ^ 4, min γ₀ (min (c / 4) 1), by positivity, by positivity,
    fun γ hγ hle M hM hrot m x l hl ↦ ?_⟩
  simp only [le_min_iff] at hle
  have := neZero_of_model M
  have hE : Measurable (cubeError M m x l (1 / 32)) := Root.measurable_rootAdjustedError M.nu_pos
    (R := 1) (one_mem _) _ _ _ (by norm_num) (Annealed.sigmaBar M l).2
  have hE₀ (ω : ℤ → ShellField d) : 0 ≤ cubeError M m x l (1 / 32) ω :=
    homogErrorS_nonneg (by norm_num) _ _ _ _ _
  refine ⟨hE, hE₀, ?_⟩
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hs2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hle.2.2
  have hp (p : ℕ) (h1 : 1 ≤ p) (h4 : p ≤ 4) :
      ∫⁻ ω, ENNReal.ofReal (cubeError M m x l (1 / 32) ω ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (p * γ)) ^ p) := by
    have h4' : (p : ℝ) ≤ 4 := by exact_mod_cast h4
    have h := H γ hγ hle.1 M hM hrot m x l hl p (by exact_mod_cast h1) (by
      rw [le_div_iff₀ hγ]
      have := mul_le_mul_of_nonneg_right h4' hγ.le
      linarith [hle.2.1])
    rw [ENNReal.ofReal_natCast] at h
    have h2 := pow_le_pow_left' h p
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := fun ω ↦ cubeError M m x l (1 / 32) ω)
      (μ := M.P.toMeasure) (p := (p : NNReal))
      (by exact_mod_cast (by omega : p ≠ 0)) hE.aestronglyMeasurable
    simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at h3
    rw [h3, ← ENNReal.ofReal_pow (by positivity)] at h2
    refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) h2
    rw [Real.enorm_of_nonneg (hE₀ ω), ENNReal.ofReal_pow (hE₀ ω)]
  have h2 := hp 2 (by norm_num) (by norm_num)
  have h4 := hp 4 (by norm_num) (by norm_num)
  have e2 : (C * Real.sqrt ((2 : ℕ) * γ)) ^ 2 = 2 * C ^ 2 * γ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have e4 : (C * Real.sqrt ((4 : ℕ) * γ)) ^ 4 = 16 * C ^ 4 * γ ^ 2 := by
    rw [mul_pow, show 4 = 2 * 2 by norm_num, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)];
      push_cast; ring
  rw [e2] at h2
  rw [e4] at h4
  calc _ = ENNReal.ofReal (Real.sqrt γ)⁻¹ *
         (∫⁻ ω, ENNReal.ofReal (cubeError M m x l (1 / 32) ω ^ 2) ∂M.P.toMeasure +
        ∫⁻ ω, ENNReal.ofReal (cubeError M m x l (1 / 32) ω ^ 4) ∂M.P.toMeasure) := by
        rw [← lintegral_add_left (hE.pow_const 2).ennreal_ofReal,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (pow_nonneg (hE₀ ω) _),
          ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
    _ ≤ ENNReal.ofReal (Real.sqrt γ)⁻¹ * (ENNReal.ofReal (2 * C ^ 2 * γ) +
      ENNReal.ofReal (16 * C ^ 4 * γ ^ 2)) :=
        mul_le_mul' le_rfl (add_le_add h2 h4)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hs]
        have h5 : γ ^ 2 ≤ γ := by nlinarith [hle.2.2]
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 16 * C ^ 4 by positivity)
        calc _ ≤ (2 * C ^ 2 + 16 * C ^ 4) * Real.sqrt γ ^ 2 := by rw [hs2]; linarith
          _ = _ := by ring

/-- One cell: the excess of the squared mean gradient `a` over `r y` is controlled by the error `e`
of the cell. -/
theorem abs_energy_sub_le {a y e r g b : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (he : 0 ≤ e) (hr : 0 < r)
    (hg : 0 < g) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : a ≤ (1 + Real.sqrt 2 * e + 2 * e ^ 2) * (r * y)) :
    |y - b * a| ≤ y - b * a + 2 * (3 / 2 * g * a ^ 2 + (e ^ 2 + e ^ 4) / g + |b * r - 1| * y) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := Real.sqrt_nonneg 2
  set w := Real.sqrt 2 * e + 2 * e ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have h1 : a - r * y ≤ a * w := by
    have hry : 0 ≤ r * y := by positivity
    rcases le_total a (r * y) with h3 | h3
    · have := mul_nonneg ha hw0
      linarith
    · have := mul_le_mul_of_nonneg_right h3 hw0
      nlinarith only [this, h, hw]
  have hP : a * w ≤ 3 / 2 * g * a ^ 2 + (e ^ 2 + e ^ 4) / g := by
    have k1 : 0 ≤ (g * a - Real.sqrt 2 * e) ^ 2 / (2 * g) := by positivity
    have k2 : 0 ≤ (g * a - e ^ 2) ^ 2 / g := by positivity
    have k3 : (g * a - Real.sqrt 2 * e) ^ 2 / (2 * g) = g * a ^ 2 / 2 - a * (Real.sqrt 2 * e) +
      e ^ 2 / g := by
      field_simp
      ring_nf
      rw [h2]; ring
    have k4 : (g * a - e ^ 2) ^ 2 / g = g * a ^ 2 - 2 * a * e ^ 2 + e ^ 4 / g := by
      field_simp
      ring
    rw [hw, add_div]
    linarith
  have hP0 : 0 ≤ a * w := mul_nonneg ha hw0
  have h3 : b * a - y ≤ a * w + |b * r - 1| * y := by
    have h4 : b * (a - r * y) ≤ a * w := by
      calc _ ≤ b * (a * w) := mul_le_mul_of_nonneg_left h1 hb
        _ ≤ 1 * (a * w) := mul_le_mul_of_nonneg_right hb1 hP0
        _ = _ := one_mul _
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self (b * r - 1)) hy
    linarith
  have h6 : 0 ≤ |b * r - 1| * y := by positivity
  rcases abs_cases (y - b * a) with h7 | h7 <;> rw [h7.1] <;> linarith

end ScalarMultifractal.Typical.Fluctuations
