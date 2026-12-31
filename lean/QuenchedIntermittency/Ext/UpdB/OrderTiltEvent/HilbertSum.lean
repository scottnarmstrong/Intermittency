module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-! # Sums of independent centred vectors of a Hilbert space

Section 11, Step 6c (`12-order.tex:298–306`). If `Z₁, …, Z_N` are independent centred vectors of a separable
Hilbert space with `E exp (|Z_q|²/σ²) ≤ 2`, then `P[|Z₁ + ⋯ + Z_N| > t] ≤ 2 exp (-t²/(8Nσ²))` for
`0 < t ≤ 4Nσ`.

In place of the second derivative of `cosh |x|` the proof uses that `cosh √s` is convex in `s`, which
gives `cosh |x + z| ≤ cosh |x| cosh |z| + ⟨x, z⟩ (sinh |x|/|x|) (sinh |z|/|z|)`, and
`e^b - b ≤ e^{b²}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTiltEvent

/-- `cosh √s` is convex: a term by term comparison of the power series. -/
private theorem cosh_sqrt_convex {p q w v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h : w + v = 1) :
    Real.cosh √(w * p + v * q) ≤ w * Real.cosh √p + v * Real.cosh √q := by
  have hs {s : ℝ} (hs : 0 ≤ s) : HasSum (fun n : ℕ ↦ s ^ n / (2 * n).factorial) (Real.cosh √s) := by
    have := Real.hasSum_cosh √s
    simpa only [pow_mul, Real.sq_sqrt hs] using this
  refine hasSum_le (fun n ↦ ?_) (hs (by positivity)) (((hs hp).mul_left w).add ((hs hq).mul_left v))
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [smul_eq_mul] using (convexOn_pow n).2 hp hq hw hv h

private theorem exp_sub_le {b : ℝ} (hb : 0 ≤ b) : Real.exp b - b ≤ Real.exp (b ^ 2) := by
  rcases le_total b 1 with h | h
  · have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, h⟩))).2
    linarith [Real.add_one_le_exp (b ^ 2)]
  · linarith [Real.exp_le_exp.2 (show b ≤ b ^ 2 by nlinarith)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The one-step inequality: the increment of `cosh |·|` is linear up to `cosh |x| (e^{|z|²} - 1)`. -/
private theorem cosh_norm_add_le (x z : H) :
    Real.cosh ‖x + z‖ ≤ Real.cosh ‖x‖ * Real.exp (‖z‖ ^ 2) +
      Real.sinh ‖x‖ / ‖x‖ * inner ℝ x z := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_add, norm_zero, Real.cosh_zero, one_mul, inner_zero_left, mul_zero, add_zero]
    exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 (by linarith [sq_nonneg ‖z‖]))
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb : 0 < ‖z‖ := norm_pos_iff.2 hz
  set a := ‖x‖
  set b := ‖z‖
  obtain ⟨hc1, hc2⟩ := abs_le.1 (abs_real_inner_le_norm x z)
  set c : ℝ := inner ℝ x z
  let u := c / (a * b)
  have hu : c = a * b * u := by simp only [u]; field_simp
  have hu1 : -1 ≤ u := by rw [le_div_iff₀ (by positivity)]; linarith
  have hu2 : u ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : ‖x + z‖ = √((1 - u) / 2 * (a - b) ^ 2 + (1 + u) / 2 * (a + b) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x + z)), norm_add_sq_real]
    congr 1
    change a ^ 2 + 2 * c + b ^ 2 = _
    rw [hu]
    ring
  have h2 := cosh_sqrt_convex (sq_nonneg (a - b)) (sq_nonneg (a + b))
    (show 0 ≤ (1 - u) / 2 by linarith) (show 0 ≤ (1 + u) / 2 by linarith) (by ring)
  rw [← h1, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.cosh_abs, Real.cosh_abs, Real.cosh_sub,
    Real.cosh_add] at h2
  have hsa : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.2 ha.le
  have hsb : 0 ≤ Real.sinh b - b := sub_nonneg.2 (Real.self_le_sinh_iff.2 hb.le)
  have h3 : u * Real.sinh a * (Real.sinh b - b) ≤ Real.cosh a * (Real.sinh b - b) := by
    refine mul_le_mul_of_nonneg_right ?_ hsb
    exact (mul_le_of_le_one_left hsa hu2).trans (Real.sinh_lt_cosh a).le
  have h4 : Real.sinh a / a * c = u * Real.sinh a * b := by rw [hu]; field_simp
  have h5 := mul_le_mul_of_nonneg_left (exp_sub_le hb.le) (Real.cosh_pos a).le
  rw [← Real.cosh_add_sinh] at h5
  rw [h4]
  linarith

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One centred vector: `E cosh (m |x + Z|) ≤ 2^{m²σ²} cosh (m |x|)` for `0 ≤ mσ ≤ 1`. -/
private theorem lintegral_cosh_add_le {Z : Ω → H} (hZ : Measurable Z) (h0 : ∫ ω, Z ω ∂μ = 0)
    {σ m : ℝ} (hσ : 0 < σ) (hm : 0 ≤ m) (hmσ : m * σ ≤ 1)
    (hi : Integrable (fun ω ↦ Real.exp (‖Z ω‖ ^ 2 / σ ^ 2)) μ)
    (h2 : ∫ ω, Real.exp (‖Z ω‖ ^ 2 / σ ^ 2) ∂μ ≤ 2) (x : H) :
    ∫⁻ ω, ENNReal.ofReal (Real.cosh (m * ‖x + Z ω‖)) ∂μ ≤
      ENNReal.ofReal (2 ^ (m * σ) ^ 2 * Real.cosh (m * ‖x‖)) := by
  let q := (m * σ) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) hmσ
  let e (ω : Ω) := Real.exp (‖Z ω‖ ^ 2 / σ ^ 2)
  have he (ω : Ω) : Real.exp (‖m • Z ω‖ ^ 2) = e ω ^ q := by
    rw [← Real.exp_mul, norm_smul, Real.norm_of_nonneg hm]
    congr 1
    simp only [q]
    field_simp
  have hem : AEStronglyMeasurable (fun ω ↦ e ω ^ q) μ := by
    simp only [← he]
    exact (hZ.const_smul m).norm.pow_const 2 |>.exp.aestronglyMeasurable
  have he1 (ω : Ω) : 1 ≤ e ω := Real.one_le_exp (by positivity)
  have hqi : Integrable (fun ω ↦ e ω ^ q) μ := hi.mono' hem (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (he1 ω) hq1).trans_eq (Real.rpow_one _))
  have hq2 : ∫ ω, e ω ^ q ∂μ ≤ 2 ^ q := by
    have := (Real.concaveOn_rpow hq0 hq1).le_map_integral (μ := μ) (f := e)
      ((Real.continuous_rpow_const hq0).continuousOn) isClosed_Ici
      (.of_forall fun ω ↦ (zero_le_one.trans (he1 ω))) hi hqi
    exact this.trans (Real.rpow_le_rpow (integral_nonneg fun ω ↦ (Real.exp_pos _).le) h2 hq0)
  have hZi : Integrable Z μ := by
    refine Integrable.mono' (hi.const_mul σ) hZ.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have h1 := Real.add_one_le_exp (‖Z ω‖ ^ 2 / σ ^ 2)
    have h3 : ‖Z ω‖ / σ ≤ ‖Z ω‖ ^ 2 / σ ^ 2 + 1 := by
      rw [← div_pow]
      nlinarith [sq_nonneg (‖Z ω‖ / σ - 1 / 2)]
    exact (div_le_iff₀' hσ).1 (h3.trans h1)
  let c := Real.sinh ‖m • x‖ / ‖m • x‖
  let B (ω : Ω) := Real.cosh ‖m • x‖ * e ω ^ q + c * inner ℝ (m • x) (m • Z ω)
  have hin : Integrable (fun ω ↦ inner ℝ (m • x) (m • Z ω)) μ := (hZi.smul m).const_inner _
  have hBi : Integrable B μ := (hqi.const_mul _).add (hin.const_mul c)
  have hB : ∫ ω, B ω ∂μ ≤ 2 ^ q * Real.cosh (m * ‖x‖) := by
    have h3 : ∫ ω, inner ℝ (m • x) (m • Z ω) ∂μ = 0 := by
      rw [integral_inner (f := fun ω ↦ m • Z ω) (hZi.smul m), integral_smul, h0, smul_zero, inner_zero_right]
    simp only [B]
    rw [integral_add (hqi.const_mul _) (hin.const_mul c), integral_const_mul, integral_const_mul, h3,
      mul_zero, add_zero, norm_smul, Real.norm_of_nonneg hm, mul_comm]
    exact mul_le_mul_of_nonneg_right hq2 (Real.cosh_pos _).le
  have hle (ω : Ω) : Real.cosh (m * ‖x + Z ω‖) ≤ B ω := by
    have := cosh_norm_add_le (m • x) (m • Z ω)
    rwa [he, ← smul_add, norm_smul m (x + Z ω), Real.norm_of_nonneg hm] at this
  calc ∫⁻ ω, ENNReal.ofReal (Real.cosh (m * ‖x + Z ω‖)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω)
    _ = ENNReal.ofReal (∫ ω, B ω ∂μ) := (ofReal_integral_eq_lintegral_ofReal hBi
        (.of_forall fun ω ↦ (Real.cosh_pos _).le.trans (hle ω))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hB

/-- **Sums of independent centred vectors of a Hilbert space.** If `E Z_q = 0` and
`E exp (|Z_q|²/σ²) ≤ 2` for the independent vectors `Z_q`, `q ∈ s`, and `0 < t ≤ 4Nσ` with `N = #s`,
then `P[|∑ Z_q| > t] ≤ 2 exp (-t²/(8Nσ²))`. -/
theorem measure_norm_sum_gt_le {ι : Type*} {Z : ι → Ω → H} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (s : Finset ι) {σ t : ℝ} (hσ : 0 < σ)
    (h0 : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hi : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (‖Z i ω‖ ^ 2 / σ ^ 2)) μ)
    (h2 : ∀ i ∈ s, ∫ ω, Real.exp (‖Z i ω‖ ^ 2 / σ ^ 2) ∂μ ≤ 2) (ht : 0 < t)
    (ht' : t ≤ 4 * s.card * σ) :
    μ {ω | t < ‖∑ i ∈ s, Z i ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (8 * s.card * σ ^ 2))) := by
  classical
  have hN : (0 : ℝ) < s.card := by
    by_contra h
    have h1 : (s.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h1] at ht'
    linarith
  set N : ℝ := (s.card : ℝ) with hNdef
  let m := t / (4 * N * σ ^ 2)
  have hm : 0 < m := by positivity
  have hmσ : m * σ ≤ 1 := by
    simp only [m]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht' hσ.le]
  -- the exponential moment, by induction
  have key : ∀ u ⊆ s, ∫⁻ ω, ENNReal.ofReal (Real.cosh (m * ‖∑ i ∈ u, Z i ω‖)) ∂μ ≤
      ENNReal.ofReal ((2 ^ (m * σ) ^ 2) ^ u.card) := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | insert a u ha ih =>
      intro hu
      have has := hu (Finset.mem_insert_self a u)
      have ih' := ih ((Finset.subset_insert a u).trans hu)
      let S (ω : Ω) := ∑ i ∈ u, Z i ω
      have hS : Measurable S := Finset.measurable_fun_sum u fun i _ ↦ hZ i
      have hindS : IndepFun S (Z a) μ := by
        have := hind.indepFun_finsetSum_of_notMem hZ ha
        rwa [Finset.sum_fn] at this
      let g (p : H × H) := ENNReal.ofReal (Real.cosh (m * ‖p.1 + p.2‖))
      have hg : Measurable g := by
        refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
        exact Real.continuous_cosh.comp (by fun_prop)
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (hZ a).aemeasurable).1 hindS
      calc ∫⁻ ω, ENNReal.ofReal (Real.cosh (m * ‖∑ i ∈ insert a u, Z i ω‖)) ∂μ
          = ∫⁻ ω, g (S ω, Z a ω) ∂μ := by
            refine lintegral_congr fun ω ↦ ?_
            simp only [g, S]
            rw [Finset.sum_insert ha, add_comm]
        _ = ∫⁻ p, g p ∂((μ.map S).prod (μ.map (Z a))) := by
            rw [← hmap, lintegral_map hg (hS.prodMk (hZ a))]
        _ = ∫⁻ x, ∫⁻ ω, g (x, Z a ω) ∂μ ∂(μ.map S) := by
            rw [lintegral_prod _ hg.aemeasurable]
            refine lintegral_congr fun x ↦ ?_
            exact lintegral_map (hg.comp measurable_prodMk_left) (hZ a)
        _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (m * σ) ^ 2 * Real.cosh (m * ‖x‖)) ∂(μ.map S) :=
            lintegral_mono fun x ↦ lintegral_cosh_add_le (hZ a) (h0 a has) hσ hm.le hmσ (hi a has)
              (h2 a has) x
        _ = ENNReal.ofReal (2 ^ (m * σ) ^ 2) *
              ∫⁻ ω, ENNReal.ofReal (Real.cosh (m * ‖S ω‖)) ∂μ := by
            have hc : Measurable fun x : H ↦ ENNReal.ofReal (Real.cosh (m * ‖x‖)) :=
              ENNReal.measurable_ofReal.comp
                (Real.continuous_cosh.comp (by fun_prop)).measurable
            simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (m * σ) ^ 2 by positivity)]
            rw [lintegral_const_mul _ hc, lintegral_map hc hS]
        _ ≤ ENNReal.ofReal (2 ^ (m * σ) ^ 2) * ENNReal.ofReal ((2 ^ (m * σ) ^ 2) ^ u.card) := by
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ', Finset.card_insert_of_notMem ha]
  -- Markov's inequality
  have hsub : {ω | t < ‖∑ i ∈ s, Z i ω‖} ⊆ {ω | ENNReal.ofReal (Real.exp (m * t) / 2) ≤
      ENNReal.ofReal (Real.cosh (m * ‖∑ i ∈ s, Z i ω‖))} := fun ω hω ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t < ‖∑ i ∈ s, Z i ω‖ := hω
    have h3 : Real.exp (m * t) ≤ Real.exp (m * ‖∑ i ∈ s, Z i ω‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1.le hm.le)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(m * ‖∑ i ∈ s, Z i ω‖))]
  have hmeas : Measurable fun ω ↦ ENNReal.ofReal (Real.cosh (m * ‖∑ i ∈ s, Z i ω‖)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_cosh.measurable.comp
      ((Finset.measurable_fun_sum s fun i _ ↦ hZ i).norm.const_mul m))
  have hpos : 0 < Real.exp (m * t) / 2 := by positivity
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hmeas.aemeasurable
    (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (key s subset_rfl) _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : (2 : ℝ) ^ (m * σ) ^ 2 ≤ Real.exp ((m * σ) ^ 2) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 (mul_le_of_le_one_left (sq_nonneg _) ?_)
    linarith [Real.log_le_sub_one_of_pos two_pos]
  have h3 : ((2 : ℝ) ^ (m * σ) ^ 2) ^ s.card ≤ Real.exp (N * (m * σ) ^ 2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hlog _
  rw [div_le_iff₀ hpos]
  refine h3.trans ?_
  rw [show 2 * Real.exp (-t ^ 2 / (8 * N * σ ^ 2)) * (Real.exp (m * t) / 2) =
    Real.exp (-t ^ 2 / (8 * N * σ ^ 2) + m * t) by rw [Real.exp_add]; ring]
  refine Real.exp_le_exp.2 ?_
  have h4 : N * (m * σ) ^ 2 = t ^ 2 / (N * σ ^ 2) / 16 := by
    simp only [m]; field_simp; norm_num
  have h5 : -t ^ 2 / (8 * N * σ ^ 2) + m * t = t ^ 2 / (N * σ ^ 2) / 8 := by
    simp only [m]; field_simp; norm_num
  have h6 : 0 ≤ t ^ 2 / (N * σ ^ 2) := by positivity
  rw [h4, h5]
  linarith

end QuenchedIntermittency.OrderTiltEvent
