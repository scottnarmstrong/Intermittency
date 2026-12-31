module

public import IntermittentField.Inviscid.Negative.Cells
public import SpontaneousStochasticity.Fractional.Gagliardo
import IntermittentField.Genealogy.Config.Cells
import AnomalousScaling.Model.Core.Facts

/-!
# The cell projection error in Gagliardo form (Step 1 of the proof of Theorem 3.1(c))

`sections/07-inviscid.tex:159-160`: for `Q ∈ 𝒞_n(D)`, `∫_Q |f - (f)_Q|² ≤ |Q|^{-1} ∫_Q ∫_Q |f(x) - f(y)|²` and
`|x - y| ≤ √d 3^n` on `Q × Q`, hence `‖f - P_n f‖²_{L²(D)} ≤ d^{(d+2s)/2} 3^{2sn} ·`(Gagliardo energy of `f`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open SpontaneousStochasticity.Fractional
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- `(∫⁻ a)² ≤ μ(univ) ∫⁻ a²`. -/
theorem ivneg_lintegral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {a : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) : (∫⁻ x, a x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, a x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
    (aemeasurable_const (b := (1 : ℝ≥0∞))) ha
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ x, a x ∂μ) ^ 2 ≤ ((μ Set.univ) ^ (1 / (2 : ℝ)) * (∫⁻ x, a x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (2 : ℝ))),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      simp only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one,
        ENNReal.rpow_two]


/-- Points of one cell of scale `n` are at Euclidean distance at most `√d 3^n`. -/
theorem ivneg_dist_le_of_cellOf {n : ℤ} {x y : Vec d} (h : cellOf n y = cellOf n x) :
    ‖(WithLp.toLp 2 y - WithLp.toLp 2 x : Eucl d)‖ ≤ Real.sqrt d * (3 : ℝ) ^ n := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hi : ∀ i, (y i - x i) ^ 2 ≤ ((3 : ℝ) ^ n) ^ 2 := fun i ↦ by
    have := congrFun h i
    simp only [cellOf, round_eq] at this
    have h1 : |y i / 3 ^ n - x i / 3 ^ n| < 1 := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor this
      simpa using this
    rw [← sub_div, abs_div, abs_of_pos h3, div_lt_one h3] at h1
    exact sq_le_sq' (by linarith [abs_lt.1 h1]) (by linarith [abs_lt.1 h1])
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  calc ∑ i, (y i - x i) ^ 2 ≤ ∑ _i : Fin d, ((3 : ℝ) ^ n) ^ 2 := Finset.sum_le_sum fun i _ ↦ hi i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]


/-- The Gagliardo kernel on `Vec d` (Euclidean distance). -/
private noncomputable def ivneg_kernel (s : ℝ) (φ : Vec d → ℂ) (x y : Vec d) : ℝ≥0∞ :=
  ‖φ y - φ x‖ₑ ^ 2 * ENNReal.ofReal
    ((‖(WithLp.toLp 2 y - WithLp.toLp 2 x : Eucl d)‖ ^ ((d : ℝ) + 2 * s))⁻¹)

private theorem ivneg_energy_eq (s : ℝ) (φ : Vec d → ℂ) :
    fractionalEnergy s volume (fun x : Eucl d ↦ φ (WithLp.ofLp x)) =
      ∫⁻ x, ∫⁻ y, ivneg_kernel s φ x y := by
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  unfold fractionalEnergy
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  simp only [ivneg_kernel, finrank_euclideanSpace_fin]
  rfl

/-- On one cell, the squared oscillation is at most `(√d 3^n)^{d+2s}` times the kernel. -/
private theorem ivneg_kernel_bound {s : ℝ} (hs : 0 < s) {n : ℤ} (φ : Vec d → ℂ) {x y : Vec d}
    (h : cellOf n y = cellOf n x) :
    ‖φ y - φ x‖ₑ ^ 2 ≤ ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
      ivneg_kernel s φ x y := by
  set r := ‖(WithLp.toLp 2 y - WithLp.toLp 2 x : Eucl d)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hle : r ≤ Real.sqrt d * (3 : ℝ) ^ n := ivneg_dist_le_of_cellOf h
  have hq : (0 : ℝ) < (d : ℝ) + 2 * s := by positivity
  rcases hr0.eq_or_lt with h0 | hpos
  · have : y = x := by
      have := norm_eq_zero.1 h0.symm
      simpa [sub_eq_zero] using this
    subst this
    simp
  · have hrq : 0 < r ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
    have hRK : 1 ≤ ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal ((r ^ ((d : ℝ) + 2 * s))⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, one_le_div hrq]
      exact Real.rpow_le_rpow hr0 hle hq.le
    calc ‖φ y - φ x‖ₑ ^ 2 = ‖φ y - φ x‖ₑ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖φ y - φ x‖ₑ ^ 2 * (ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal ((r ^ ((d : ℝ) + 2 * s))⁻¹)) := mul_le_mul_right hRK _
      _ = _ := by unfold ivneg_kernel; rw [← hr]; ring


/-- The pointwise cell estimate: Jensen on the cell of `x ∈ D`. -/
private theorem ivneg_pointwise {s : ℝ} (hs : 0 < s) {n : ℤ} (hn : n ≤ 0) {φ : Vec d → ℂ}
    (hφ : Integrable φ (volume.restrict (cube (0 : Vec d) 0))) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ‖φ x - ivneg_avg n φ x‖ₑ ^ 2 ≤ ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ *
      (Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
      ∫⁻ y in cube (0 : Vec d) 0, ivneg_kernel s φ x y := by
  set A := ivneg_cell n x with hAdef
  set c : ℝ := (((3 : ℝ) ^ n) ^ d)⁻¹ with hc
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hc0 : 0 < c := by positivity
  have hvol : volume A = ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := ivneg_volume_cell hn hx
  have hAfin : volume A ≠ ⊤ := by rw [hvol]; finiteness
  have hAm : MeasurableSet A := ivneg_measurableSet_cell n x
  have hcv : ENNReal.ofReal c * volume A = 1 := by
    rw [hvol, ← ENNReal.ofReal_pow h3.le, ← ENNReal.ofReal_mul hc0.le, hc, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have hcv' : c * (volume A).toReal = 1 := by
    rw [hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal h3.le, hc, inv_mul_cancel₀ (by positivity)]
  have hint : Integrable φ (volume.restrict A) :=
    hφ.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hAfin.lt_top⟩
  have hdiff : φ x - ivneg_avg n φ x = c • ∫ y in A, (φ x - φ y) := by
    rw [integral_sub (integrable_const _) hint, setIntegral_const, smul_sub, ivneg_avg, ← hc,
      smul_smul, Measure.real, hcv', one_smul]
  have h1 : ‖φ x - ivneg_avg n φ x‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ y in A, ‖φ x - φ y‖ₑ := by
    rw [hdiff, enorm_smul, Real.enorm_of_nonneg hc0.le]
    exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
  have h2 : (∫⁻ y in A, ‖φ x - φ y‖ₑ) ^ 2 ≤ volume A * ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2 := by
    have := ivneg_lintegral_sq_le (volume.restrict A) (a := fun y ↦ ‖φ x - φ y‖ₑ)
      (((integrable_const (φ x)).sub hint).aestronglyMeasurable.enorm)
    simpa only [Measure.restrict_apply_univ] using this
  have h3' : ∀ y ∈ A, ‖φ x - φ y‖ₑ ^ 2 ≤ ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^
      ((d : ℝ) + 2 * s)) * ivneg_kernel s φ x y := fun y hy ↦ by
    rw [← enorm_neg, neg_sub]
    exact ivneg_kernel_bound hs φ hy.2
  have h4 : ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2 ≤ ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^
      ((d : ℝ) + 2 * s)) * ∫⁻ y in cube (0 : Vec d) 0, ivneg_kernel s φ x y := by
    calc ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2 ≤ ∫⁻ y in A, ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^
          ((d : ℝ) + 2 * s)) * ivneg_kernel s φ x y := setLIntegral_mono' hAm h3'
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set Set.inter_subset_left) _
  calc ‖φ x - ivneg_avg n φ x‖ₑ ^ 2 ≤ (ENNReal.ofReal c * ∫⁻ y in A, ‖φ x - φ y‖ₑ) ^ 2 :=
        pow_le_pow_left' h1 2
    _ = ENNReal.ofReal c ^ 2 * (∫⁻ y in A, ‖φ x - φ y‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ ENNReal.ofReal c ^ 2 * (volume A * ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2) := mul_le_mul_right h2 _
    _ = ENNReal.ofReal c * (ENNReal.ofReal c * volume A) * ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2 := by ring
    _ = ENNReal.ofReal c * ∫⁻ y in A, ‖φ x - φ y‖ₑ ^ 2 := by rw [hcv, mul_one]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal ((Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
          ∫⁻ y in cube (0 : Vec d) 0, ivneg_kernel s φ x y) := mul_le_mul_right h4 _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le]


private theorem ivneg_const_eq {s : ℝ} (n : ℤ) :
    (((3 : ℝ) ^ n) ^ d)⁻¹ * (Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s) =
      (d : ℝ) ^ (((d : ℝ) + 2 * s) / 2) * ((3 : ℝ) ^ n) ^ (2 * s) := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  rw [Real.mul_rpow (Real.sqrt_nonneg _) h3.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm (1 / 2 : ℝ), Real.rpow_add h3, Real.rpow_natCast]
  have : (d : ℝ) ^ (((d : ℝ) + 2 * s) * (1 / 2)) = (d : ℝ) ^ (((d : ℝ) + 2 * s) / 2) := by
    congr 1; ring
  rw [this]
  field_simp

/-- **The cell projection error**: `‖f - P_n f‖²_{L²(D)} ≤ d^{(d+2s)/2} 3^{2sn} ×`(Gagliardo energy of `f`),
for `n ≤ 0` and `f ∈ L¹(D)`; the energy is SS's `fractionalEnergy` on Euclidean coordinates. -/
theorem ivneg_proj_error {s : ℝ} (hs : 0 < s) {n : ℤ} (hn : n ≤ 0) {φ : Vec d → ℂ}
    (hφ : Integrable φ (volume.restrict (cube (0 : Vec d) 0))) :
    ∫⁻ x in cube (0 : Vec d) 0, ‖φ x - ivneg_avg n φ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((d : ℝ) ^ (((d : ℝ) + 2 * s) / 2) * ((3 : ℝ) ^ n) ^ (2 * s)) *
        fractionalEnergy s volume (fun x : Eucl d ↦ φ (WithLp.ofLp x)) := by
  rw [ivneg_energy_eq, ← ivneg_const_eq n, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ x in cube (0 : Vec d) 0, ‖φ x - ivneg_avg n φ x‖ₑ ^ 2
      ≤ ∫⁻ x in cube (0 : Vec d) 0, ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ *
          (Real.sqrt d * (3 : ℝ) ^ n) ^ ((d : ℝ) + 2 * s)) *
          ∫⁻ y in cube (0 : Vec d) 0, ivneg_kernel s φ x y :=
        setLIntegral_mono' (measurableSet_cube 0 0) fun x hx ↦ ivneg_pointwise hs hn hφ hx
    _ ≤ _ := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun x ↦ ?_)
        exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

end IntermittentField
