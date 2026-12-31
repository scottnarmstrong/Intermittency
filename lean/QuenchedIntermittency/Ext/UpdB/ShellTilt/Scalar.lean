module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A small exponential tilt by a sub-Gaussian variable

The moments of Step D2 of `sections/13-bshells.tex` (lines 190–197), for a variable `X` with `E e^{X²/4} ≤ 2`
and a tilt parameter `β ≤ 1/2`. The Taylor remainders of `e^{βX}` replace the hyperbolic functions of the
source. -/

public section

open MeasureTheory
open scoped ENNReal

namespace QuenchedIntermittency.ShellTilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- The numerical constant which dominates the moments of the tilt. -/
@[expose] noncomputable def momentConst : ℝ := 3081 * Real.exp 8

theorem momentConst_pos : 0 < momentConst := by unfold momentConst; positivity

private theorem poly_exp_le (x : ℝ) :
    (1 + x ^ 2 + x ^ 6) * Real.exp (2 * |x|) ≤ momentConst * Real.exp (x ^ 2 / 4) := by
  have hu : 0 ≤ x ^ 2 / 8 := by positivity
  have h₀ := Real.one_le_exp hu
  have h₁ := Real.pow_div_factorial_le_exp _ hu 1
  have h₃ := Real.pow_div_factorial_le_exp _ hu 3
  norm_num [Nat.factorial] at h₁ h₃
  have hp : 1 + x ^ 2 + x ^ 6 ≤ 3081 * Real.exp (x ^ 2 / 8) := by
    have : (x ^ 2 / 8) ^ 3 = x ^ 6 / 512 := by ring
    rw [this] at h₃
    linarith
  have he : Real.exp (2 * |x|) ≤ Real.exp 8 * Real.exp (x ^ 2 / 8) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith only [sq_nonneg (|x| - 8), sq_abs x]
  calc
    _ ≤ 3081 * Real.exp (x ^ 2 / 8) * (Real.exp 8 * Real.exp (x ^ 2 / 8)) := by gcongr
    _ = momentConst * (Real.exp (x ^ 2 / 8) * Real.exp (x ^ 2 / 8)) := by unfold momentConst; ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem exp_remainder_le (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial| ≤ |x| ^ n * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact_mod_cast h

/-- A function dominated by `(1 + X² + X⁶) e^{2|X|}` is integrable, with an explicit bound. -/
theorem integrable_of_le_poly_exp (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ 2) {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F μ)
    (hle : ∀ ω, |F ω| ≤ (1 + X ω ^ 2 + X ω ^ 6) * Real.exp (2 * |X ω|)) :
    Integrable F μ ∧ ∫ ω, |F ω| ∂μ ≤ 2 * momentConst := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / 4)) μ :=
    ((hX.pow_const 2).div_const _).exp.aestronglyMeasurable
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ Real.exp (X ω ^ 2 / 4) := .of_forall fun _ ↦ (Real.exp_pos _).le
  have hi : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / 4)) μ :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt (by norm_num))⟩
  have h2 : ∫ ω, Real.exp (X ω ^ 2 / 4) ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
    exact (ENNReal.toReal_mono (by norm_num) h).trans_eq (by norm_num)
  have hb (ω : Ω) := (hle ω).trans (poly_exp_le (X ω))
  have hFi : Integrable F μ := (hi.const_mul momentConst).mono' hF (.of_forall hb)
  refine ⟨hFi, (integral_mono hFi.abs (hi.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 momentConst_pos.le

private theorem abs_le_poly_exp {x a : ℝ} (h : a ≤ 1 + x ^ 2 + x ^ 6) :
    a ≤ (1 + x ^ 2 + x ^ 6) * Real.exp (2 * |x|) :=
  h.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

/-- The second moment of a variable with `E e^{X²/4} ≤ 2`. -/
theorem memLp_two_of_exp_sq (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ 2) :
    MemLp X 2 μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ 2 * momentConst := by
  obtain ⟨h₁, h₂⟩ := integrable_of_le_poly_exp hX h (F := fun ω ↦ X ω ^ 2)
    (hX.pow_const 2).aestronglyMeasurable fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact abs_le_poly_exp (by nlinarith only [sq_nonneg (X ω ^ 3)])
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 h₁, ?_⟩
  simpa only [abs_of_nonneg (sq_nonneg (X _))] using h₂

variable [IsProbabilityMeasure μ]

/-- The moment generating function of a centred variable near `0`. -/
theorem mgf_near_zero (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ 2) (h0 : ∫ ω, X ω ∂μ = 0) {t : ℝ}
    (ht : |t| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧ 1 ≤ ∫ ω, Real.exp (t * X ω) ∂μ ∧
      ∫ ω, Real.exp (t * X ω) ∂μ ≤ 1 + 2 * momentConst * t ^ 2 := by
  have htx (ω : Ω) : |t * X ω| ≤ |X ω| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hXi : Integrable X μ := (memLp_two_of_exp_sq hX h).1.integrable one_le_two
  obtain ⟨hi, -⟩ := integrable_of_le_poly_exp hX h (F := fun ω ↦ Real.exp (t * X ω))
    (hX.const_mul t).exp.aestronglyMeasurable fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
      · linarith only [le_abs_self (t * X ω), htx ω, abs_nonneg (X ω)]
      · nlinarith only [sq_nonneg (X ω), sq_nonneg (X ω ^ 3)]
  obtain ⟨hi₂, h₂⟩ := integrable_of_le_poly_exp hX h (F := fun ω ↦ X ω ^ 2 * Real.exp (2 * |X ω|))
    ((hX.pow_const 2).mul ((continuous_abs.measurable.comp hX).const_mul 2).exp).aestronglyMeasurable fun ω ↦ by
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith only [sq_nonneg (X ω ^ 3)]
  have hlin : ∫ ω, (1 + t * X ω) ∂μ = 1 := by
    rw [integral_add (integrable_const _) (hXi.const_mul _), integral_const_mul, h0]
    simp
  have hli : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const _).add (hXi.const_mul _)
  refine ⟨hi, ?_, ?_⟩
  · rw [← hlin]
    exact integral_mono hli hi fun ω ↦ by linarith [Real.add_one_le_exp (t * X ω)]
  · have hpt (ω : Ω) : Real.exp (t * X ω) ≤
        1 + t * X ω + t ^ 2 * |X ω ^ 2 * Real.exp (2 * |X ω|)| := by
      have h₁ := (abs_le.1 (exp_remainder_le (t * X ω) 2)).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
        Nat.cast_one, div_one, zero_add, mul_one, sq_abs] at h₁
      have h₃ : (t * X ω) ^ 2 * Real.exp |t * X ω| ≤ t ^ 2 * |X ω ^ 2 * Real.exp (2 * |X ω|)| := by
        have he : Real.exp |t * X ω| ≤ Real.exp (2 * |X ω|) :=
          Real.exp_le_exp.2 (by linarith only [htx ω, abs_nonneg (X ω)])
        rw [abs_of_nonneg (by positivity : 0 ≤ X ω ^ 2 * Real.exp (2 * |X ω|)), mul_pow, mul_assoc]
        gcongr
      linarith
    have hq : Integrable (fun ω ↦ t ^ 2 * |X ω ^ 2 * Real.exp (2 * |X ω|)|) μ :=
      hi₂.abs.const_mul _
    have hs : Integrable (fun ω ↦ 1 + t * X ω + t ^ 2 * |X ω ^ 2 * Real.exp (2 * |X ω|)|) μ :=
      hli.add hq
    refine (integral_mono hi hs hpt).trans ?_
    rw [integral_add hli hq, hlin, integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

/-- The normalized density `G = e^{βX} / E e^{βX}`: it has mean `1`, `E G² ≤ e^{8Kβ²}` and
`E (G - 1)² ≤ 8Kβ²`. -/
theorem density_moments (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ 2) (h0 : ∫ ω, X ω ∂μ = 0) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    let G : Ω → ℝ := fun ω ↦ Real.exp (β * X ω) / ∫ ω, Real.exp (β * X ω) ∂μ
    MemLp G 2 μ ∧ ∫ ω, G ω ∂μ = 1 ∧ ∫ ω, G ω ^ 2 ∂μ ≤ Real.exp (8 * momentConst * β ^ 2) ∧
      ∫ ω, (G ω - 1) ^ 2 ∂μ ≤ 8 * momentConst * β ^ 2 := by
  intro G
  obtain ⟨hi, h₁, -⟩ := mgf_near_zero hX h h0 (t := β) (by rw [abs_of_nonneg hβ]; linarith)
  obtain ⟨hi₂, -, h₂⟩ := mgf_near_zero hX h h0 (t := 2 * β)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  set c := ∫ ω, Real.exp (β * X ω) ∂μ with hc
  have hc₀ : 0 < c := by linarith
  have hsq (ω : Ω) : G ω ^ 2 = Real.exp (2 * β * X ω) / c ^ 2 := by
    simp only [G, div_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hG2 : ∫ ω, G ω ^ 2 ∂μ ≤ 1 + 8 * momentConst * β ^ 2 := by
    simp only [hsq]
    rw [integral_div]
    refine (div_le_self (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (one_le_pow₀ h₁)).trans ?_
    linarith only [h₂]
  have hGm : MemLp G 2 μ := by
    refine (memLp_two_iff_integrable_sq
      ((hX.const_mul β).exp.div_const c).aestronglyMeasurable).2
      ((hi₂.div_const _).congr (.of_forall fun ω ↦ (hsq ω).symm))
  have hG1 : ∫ ω, G ω ∂μ = 1 := by
    simp only [G]
    rw [integral_div, div_self hc₀.ne']
  refine ⟨hGm, hG1, hG2.trans ?_, ?_⟩
  · linarith [Real.add_one_le_exp (8 * momentConst * β ^ 2)]
  · have hGi := hGm.integrable one_le_two
    have he : ∫ ω, (G ω - 1) ^ 2 ∂μ = ∫ ω, G ω ^ 2 ∂μ - 1 := by
      have h3 (ω : Ω) : (G ω - 1) ^ 2 = G ω ^ 2 - 2 * G ω + 1 := by ring
      have e₁ : Integrable (fun ω ↦ 2 * G ω) μ := hGi.const_mul 2
      have e₂ : Integrable (fun ω ↦ G ω ^ 2 - 2 * G ω) μ := hGm.integrable_sq.sub e₁
      simp only [h3]
      rw [integral_add e₂ (integrable_const _), integral_sub hGm.integrable_sq e₁,
        integral_const_mul, hG1, integral_const, probReal_univ, one_smul]
      ring
    linarith only [he, hG2]

/-- The mean of `Y` under the tilt is `β E[Y X]` up to `C β³`, if `Y` and `Y X²` are centred. -/
theorem abs_tilted_mean_sub_le (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ 2) (h0 : ∫ ω, X ω ∂μ = 0)
    (hY : MemLp Y 2 μ) (hY0 : ∫ ω, Y ω ∂μ = 0) (hYX : ∫ ω, Y ω * X ω ^ 2 ∂μ = 0) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    |∫ ω, Y ω * (Real.exp (β * X ω) / ∫ ω, Real.exp (β * X ω) ∂μ) ∂μ - β * ∫ ω, Y ω * X ω ∂μ| ≤
      (1 + 2 * momentConst) * (∫ ω, Y ω ^ 2 ∂μ + 2 * momentConst) * β ^ 3 := by
  have hK := momentConst_pos
  obtain ⟨hi, h₁, h₂⟩ := mgf_near_zero hX h h0 (t := β) (by rw [abs_of_nonneg hβ]; linarith)
  obtain ⟨hi₂, -, -⟩ := mgf_near_zero hX h h0 (t := 2 * β)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  set c := ∫ ω, Real.exp (β * X ω) ∂μ with hc
  have hc₀ : 0 < c := by linarith
  obtain ⟨hX2, hX2'⟩ := memLp_two_of_exp_sq hX h
  have hY2 := hY.integrable_sq
  have heL : MemLp (fun ω ↦ Real.exp (β * X ω)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hX.const_mul β).exp.aestronglyMeasurable).2
      (hi₂.congr (.of_forall fun ω ↦ ?_))
    simp only [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hXsq : MemLp (fun ω ↦ X ω ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hX.pow_const 2).aestronglyMeasurable).2
      (integrable_of_le_poly_exp hX h ((hX.pow_const 2).pow_const 2).aestronglyMeasurable
        fun ω ↦ ?_).1
    rw [abs_of_nonneg (by positivity)]
    refine abs_le_poly_exp ?_
    nlinarith only [sq_nonneg (X ω ^ 2 - 1), sq_nonneg (X ω), sq_nonneg (X ω * (X ω ^ 2 - 1)),
      sq_nonneg (X ω ^ 3)]
  obtain ⟨hZ, hZ'⟩ := integrable_of_le_poly_exp hX h
    (F := fun ω ↦ (|X ω| ^ 3 * Real.exp |X ω|) ^ 2)
    ((((continuous_abs.measurable.comp hX).pow_const 3).mul (continuous_abs.measurable.comp hX).exp).pow_const 2).aestronglyMeasurable fun ω ↦ by
      rw [abs_of_nonneg (by positivity), mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      have : |X ω| ^ (3 * 2) = X ω ^ 6 := by
        rw [show 3 * 2 = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [this, Nat.cast_ofNat]
      gcongr
      linarith only [sq_nonneg (X ω)]
  simp only [abs_of_nonneg (sq_nonneg (|X _| ^ 3 * Real.exp |X _|))] at hZ'
  have i₀ := hY.integrable one_le_two
  have i₁ : Integrable (fun ω ↦ Y ω * X ω) μ := hY.integrable_mul hX2
  have i₂ : Integrable (fun ω ↦ Y ω * X ω ^ 2) μ := hY.integrable_mul hXsq
  have i₃ : Integrable (fun ω ↦ Y ω * Real.exp (β * X ω)) μ := hY.integrable_mul heL
  set E := ∫ ω, Y ω * X ω ∂μ with hE
  let S := ∫ ω, Y ω ^ 2 ∂μ + 2 * momentConst
  have hS : 0 ≤ S := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
  have hmain : |∫ ω, Y ω * Real.exp (β * X ω) ∂μ - β * E| ≤ S * β ^ 3 := by
    let R (ω : Ω) := Y ω * Real.exp (β * X ω) - Y ω - β * (Y ω * X ω) - β ^ 2 / 2 * (Y ω * X ω ^ 2)
    have hR : ∫ ω, R ω ∂μ = ∫ ω, Y ω * Real.exp (β * X ω) ∂μ - β * E := by
      have e₁ : Integrable (fun ω ↦ β * (Y ω * X ω)) μ := i₁.const_mul _
      have e₂ : Integrable (fun ω ↦ β ^ 2 / 2 * (Y ω * X ω ^ 2)) μ := i₂.const_mul _
      have e₃ : Integrable (fun ω ↦ Y ω * Real.exp (β * X ω) - Y ω) μ := i₃.sub i₀
      have e₄ : Integrable (fun ω ↦ Y ω * Real.exp (β * X ω) - Y ω - β * (Y ω * X ω)) μ := e₃.sub e₁
      simp only [R]
      rw [integral_sub e₄ e₂, integral_sub e₃ e₁, integral_sub i₃ i₀, integral_const_mul,
        integral_const_mul, hY0, hYX]
      ring
    rw [← hR, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hY2.add hZ).const_mul (β ^ 3))
      (.of_forall fun ω ↦ ?_)).trans ?_
    · have hr := exp_remainder_le (β * X ω) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
        Nat.cast_one, div_one, zero_add, mul_one, Nat.reduceAdd, Nat.cast_ofNat,
        Nat.succ_eq_add_one] at hr
      have hβx : |β * X ω| = β * |X ω| := by rw [abs_mul, abs_of_nonneg hβ]
      have he : Real.exp (β * |X ω|) ≤ Real.exp |X ω| :=
        Real.exp_le_exp.2 (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      rw [show R ω = Y ω * (Real.exp (β * X ω) - (1 + β * X ω + (β * X ω) ^ 2 / 2)) by
        simp only [R]; ring, Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ |Y ω| * ((β * |X ω|) ^ 3 * Real.exp (β * |X ω|)) := by rw [hβx] at hr; gcongr
        _ ≤ |Y ω| * ((β * |X ω|) ^ 3 * Real.exp |X ω|) := by gcongr
        _ = β ^ 3 * (|Y ω| * (|X ω| ^ 3 * Real.exp |X ω|)) := by ring
        _ ≤ β ^ 3 * (Y ω ^ 2 + (|X ω| ^ 3 * Real.exp |X ω|) ^ 2) := by
          gcongr
          rw [← sq_abs (Y ω)]
          nlinarith only [sq_nonneg (|Y ω| - |X ω| ^ 3 * Real.exp |X ω|), sq_nonneg (|Y ω|),
            sq_nonneg (|X ω| ^ 3 * Real.exp |X ω|)]
    · rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add hY2 hZ, mul_comm]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hZ') (by positivity)
  have hEb : |E| ≤ S := by
    rw [hE, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hY2.add hX2.integrable_sq)
      (.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← sq_abs (Y ω), ← sq_abs (X ω)]
      nlinarith only [sq_nonneg (|Y ω| - |X ω|), sq_nonneg (|Y ω|), sq_nonneg (|X ω|)]
    · simp only [Pi.add_apply]
      rw [integral_add hY2 hX2.integrable_sq]
      linarith only [hX2']
  have hrw : ∫ ω, Y ω * (Real.exp (β * X ω) / c) ∂μ - β * E =
      ((∫ ω, Y ω * Real.exp (β * X ω) ∂μ - β * E) - β * E * (c - 1)) / c := by
    simp only [← mul_div_assoc]
    rw [integral_div]
    field_simp
    ring
  rw [hrw, abs_div, abs_of_pos hc₀]
  refine (div_le_self (abs_nonneg _) h₁).trans ((abs_sub _ _).trans ?_)
  have h₃ : |β * E * (c - 1)| ≤ β * S * (2 * momentConst * β ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (by linarith : 0 ≤ c - 1)]
    gcongr
    linarith only [h₂]
  calc
    _ ≤ S * β ^ 3 + β * S * (2 * momentConst * β ^ 2) := add_le_add hmain h₃
    _ = _ := by simp only [S]; ring

end QuenchedIntermittency.ShellTilt
