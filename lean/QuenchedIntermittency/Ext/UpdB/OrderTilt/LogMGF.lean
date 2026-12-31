module

public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Tilted
import AnomalousScaling.Fresh.Vector.Moments

/-! # Log-moment generating functions of sub-Gaussian variables

Section 11, Step 1(ii), for abstract real variables: the logarithm of the moment generating function
and its derivative depend on a centred sub-Gaussian variable in a Lipschitz way, the logarithm is at
most quadratic, and the entropy inequality (e.ord1.entropy) bounds the moments under the exponential
tilt by the sub-Gaussian norm.
-/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderTilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
  {b : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The sub-Gaussian norm under an image measure. -/
theorem psi2Norm_map {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω → Ω'} (hg : Measurable g)
    {f : Ω' → ℝ} (hf : Measurable f) : psi2Norm f (μ.map g) = psi2Norm (fun ω ↦ f (g ω)) μ := by
  unfold psi2Norm
  simp only [lintegral_map (((hf.norm.pow_const 2).div_const _).exp.ennreal_ofReal) hg]

omit [IsProbabilityMeasure μ] in
/-- Exponential moments of the absolute value of a sub-Gaussian variable. -/
theorem integrable_exp_mul_abs (hX : AEMeasurable X μ) (hb : 0 ≤ b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * |X ω|)) μ ∧
      ∫ ω, Real.exp (t * |X ω|) ∂μ ≤ 2 * Real.exp (t ^ 2 * b ^ 2 / 2) :=
  Fresh.Vector.integral_exp_mul_le_of_psi2Norm (S := fun ω ↦ |X ω|)
    (continuous_abs.measurable.comp_aemeasurable hX) (fun _ ↦ abs_nonneg _) hb
    ((psi2Norm_norm X).trans_le h) t

omit [IsProbabilityMeasure μ] in
/-- Every exponential moment of a sub-Gaussian variable is integrable. -/
theorem integrable_exp_mul_of_psi2Norm (hX : AEMeasurable X μ) (hb : 0 ≤ b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  refine (integrable_exp_mul_abs hX hb h |t|).1.mono' (hX.const_mul t).exp.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← abs_mul]
  exact Real.exp_le_exp.2 (le_abs_self _)

omit [IsProbabilityMeasure μ] in
/-- Every point is interior to the domain of the moment generating function. -/
theorem mem_interior_integrableExpSet (hX : AEMeasurable X μ) (hb : 0 ≤ b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
  rw [show integrableExpSet X μ = Set.univ from
    Set.eq_univ_of_forall (integrable_exp_mul_of_psi2Norm hX hb h), interior_univ]
  trivial

omit [IsProbabilityMeasure μ] in
/-- A sub-Gaussian variable is square integrable, with second moment at most `8 b²`. -/
theorem memLp_two_of_psi2Norm (hX : AEMeasurable X μ) (hb : 0 ≤ b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) : MemLp X 2 μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ 8 * b ^ 2 := by
  obtain ⟨h₁, h₂⟩ := Fresh.Vector.integral_pow_le_of_psi2Norm (S := fun ω ↦ |X ω|)
    (continuous_abs.measurable.comp_aemeasurable hX)
    (fun _ ↦ abs_nonneg _) hb ((psi2Norm_norm X).trans_le h) two_ne_zero
  simp only [sq_abs, Nat.cast_ofNat] at h₁ h₂
  refine ⟨(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 h₁, h₂.trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- The moment generating function of a centred variable is at least one. -/
theorem one_le_mgf (hX : Integrable X μ) (h0 : ∫ ω, X ω ∂μ = 0) {t : ℝ}
    (ht : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) : 1 ≤ mgf X μ t := by
  have h := integral_mono ((integrable_const (1 : ℝ)).add (hX.const_mul t)) ht
    (fun ω ↦ (add_comm _ _).trans_le (Real.add_one_le_exp (t * X ω)))
  simp only [Pi.add_apply, integral_add (integrable_const (1 : ℝ)) (hX.const_mul t),
    integral_const_mul, h0, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at h
  exact h

private theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ D * Real.exp (a * |x|)) (x y : ℝ) :
    |f x - f y| ≤ D * (|x - y| * (Real.exp (a * |x|) + Real.exp (a * |y|))) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (C := D * (Real.exp (a * |x|) + Real.exp (a * |y|))) (s := Set.uIcc y x) (x := y) (y := x)
    (fun z _ ↦ (hf z).hasDerivWithinAt) (fun z hz ↦ ?_) (convex_uIcc _ _) Set.left_mem_uIcc
    Set.right_mem_uIcc
  · refine h.trans_eq ?_
    rw [Real.norm_eq_abs]
    ring
  · refine (hb z).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have hz' : |z| ≤ max |x| |y| := by
      rcases Set.mem_uIcc.1 hz with h | h
      · exact (abs_le_max_abs_abs h.1 h.2).trans_eq (max_comm _ _)
      · exact abs_le_max_abs_abs h.1 h.2
    rcases le_max_iff.1 hz' with h | h
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ha)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ha)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)

omit [IsProbabilityMeasure μ] in
private theorem integral_abs_sub_mul_exp_le {δ K : ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hb : 0 ≤ b) (hXb : psi2Norm X μ ≤ ENNReal.ofReal b) (hYb : psi2Norm Y μ ≤ ENNReal.ofReal b)
    (hδ : 0 ≤ δ) (hXY : psi2Norm (fun ω ↦ X ω - Y ω) μ ≤ ENNReal.ofReal δ) :
    let W ω := |X ω - Y ω| * (Real.exp ((K + 1) * |X ω|) + Real.exp ((K + 1) * |Y ω|))
    Integrable W μ ∧ ∫ ω, W ω ∂μ ≤ 9 * δ * Real.exp ((K + 1) ^ 2 * b ^ 2) := by
  intro W
  set E := Real.exp ((K + 1) ^ 2 * b ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨hd, hd₂⟩ := memLp_two_of_psi2Norm (hX.sub hY) hδ hXY
  have key : ∀ {Z : Ω → ℝ}, AEMeasurable Z μ → psi2Norm Z μ ≤ ENNReal.ofReal b →
      Integrable (fun ω ↦ Real.exp ((K + 1) * |Z ω|) ^ 2) μ ∧
        ∫ ω, Real.exp ((K + 1) * |Z ω|) ^ 2 ∂μ ≤ (3 / 2 * E) ^ 2 := by
    intro Z hZ hZb
    have h := integrable_exp_mul_abs hZ hb hZb (2 * (K + 1))
    have e : ∀ ω, Real.exp ((K + 1) * |Z ω|) ^ 2 = Real.exp (2 * (K + 1) * |Z ω|) := fun ω ↦ by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [show (2 * (K + 1)) ^ 2 * b ^ 2 / 2 = (K + 1) ^ 2 * b ^ 2 + (K + 1) ^ 2 * b ^ 2 by ring,
      Real.exp_add, ← hE]
    nlinarith only [mul_pos hE0 hE0]
  have hd' : ∫ ω, |X ω - Y ω| ^ 2 ∂μ ≤ (3 * δ) ^ 2 := by
    simp only [sq_abs]
    exact hd₂.trans (by nlinarith only [sq_nonneg δ])
  have hdi : Integrable (fun ω ↦ |X ω - Y ω| ^ 2) μ := by
    simp only [sq_abs]
    exact hd.integrable_sq
  have hprod : ∀ {Z : Ω → ℝ}, AEMeasurable Z μ → psi2Norm Z μ ≤ ENNReal.ofReal b →
      Integrable (fun ω ↦ |X ω - Y ω| * Real.exp ((K + 1) * |Z ω|)) μ ∧
        ∫ ω, |X ω - Y ω| * Real.exp ((K + 1) * |Z ω|) ∂μ ≤ 3 * δ * (3 / 2 * E) :=
    fun hZ hZb ↦ Fresh.Vector.integrable_mul_and_integral_mul_le 
      (continuous_abs.measurable.comp_aemeasurable (hX.sub hY))
      ((continuous_abs.measurable.comp_aemeasurable hZ).const_mul _).exp (fun _ ↦ abs_nonneg _) (fun _ ↦ (Real.exp_pos _).le) hdi
      (key hZ hZb).1 (by positivity) (by positivity) hd' (key hZ hZb).2
  obtain ⟨i₁, h₁⟩ := hprod hX hXb
  obtain ⟨i₂, h₂⟩ := hprod hY hYb
  simp only [W, mul_add]
  refine ⟨i₁.add i₂, ?_⟩
  rw [integral_add i₁ i₂]
  linarith only [h₁, h₂]

/-- Replacing a centred variable of sub-Gaussian norm at most `b` by another one at sub-Gaussian
distance `δ` changes the logarithm of the moment generating function and its derivative by at
most `C (1 + K) e^{C K²} δ`, with `C` depending only on `b`. -/
theorem abs_cgf_sub_add_abs_deriv_cgf_sub_le {δ K : ℝ} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (hb : 0 ≤ b) (hXb : psi2Norm X μ ≤ ENNReal.ofReal b)
    (hYb : psi2Norm Y μ ≤ ENNReal.ofReal b) (hX0 : ∫ ω, X ω ∂μ = 0) (hY0 : ∫ ω, Y ω ∂μ = 0)
    (hδ : 0 ≤ δ) (hXY : psi2Norm (fun ω ↦ X ω - Y ω) μ ≤ ENNReal.ofReal δ) (hK : 0 ≤ K) :
    |cgf X μ K - cgf Y μ K| + |deriv (cgf X μ) K - deriv (cgf Y μ) K| ≤
      36 * Real.exp (4 * b ^ 2) * ((1 + K) * Real.exp (4 * b ^ 2 * K ^ 2)) * δ := by
  obtain ⟨hW, hW'⟩ := integral_abs_sub_mul_exp_le (K := K) hX hY hb hXb hYb hδ hXY
  set W := fun ω ↦ |X ω - Y ω| * (Real.exp ((K + 1) * |X ω|) + Real.exp ((K + 1) * |Y ω|))
  set E := Real.exp ((K + 1) ^ 2 * b ^ 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hX2 := (memLp_two_of_psi2Norm hX hb hXb).1.integrable one_le_two
  have hY2 := (memLp_two_of_psi2Norm hY hb hYb).1.integrable one_le_two
  have iX := integrable_exp_mul_of_psi2Norm hX hb hXb K
  have iY := integrable_exp_mul_of_psi2Norm hY hb hYb K
  have nX := mem_interior_integrableExpSet hX hb hXb K
  have nY := mem_interior_integrableExpSet hY hb hYb K
  have jX : Integrable (fun ω ↦ X ω * Real.exp (K * X ω)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet nX 1
  have jY : Integrable (fun ω ↦ Y ω * Real.exp (K * Y ω)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet nY 1
  have hexp (x : ℝ) : Real.exp (K * x) ≤ Real.exp (K * |x|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self x) hK)
  have hsplit (x : ℝ) : Real.exp ((K + 1) * |x|) = Real.exp (K * |x|) * Real.exp |x| := by
    rw [← Real.exp_add]
    ring_nf
  have p₁ (x y : ℝ) := abs_sub_le_of_deriv (f := fun x ↦ Real.exp (K * x))
    (f' := fun x ↦ Real.exp (K * x) * K) (a := K + 1) (by positivity) (D := 1 + K) (by positivity)
    (fun x ↦ by simpa using ((hasDerivAt_id x).const_mul K).exp) (fun x ↦ by
      rw [abs_of_nonneg (by positivity), hsplit]
      have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
      calc _ ≤ Real.exp (K * |x|) * (1 + K) :=
            mul_le_mul (hexp x) (by linarith) hK (Real.exp_pos _).le
        _ = (1 + K) * (Real.exp (K * |x|) * 1) := by ring
        _ ≤ _ := by gcongr) x y
  have p₂ (x y : ℝ) := abs_sub_le_of_deriv (f := fun x ↦ x * Real.exp (K * x))
    (f' := fun x ↦ 1 * Real.exp (K * x) + x * (Real.exp (K * x) * K)) (a := K + 1) (by positivity)
    (D := 1 + K) (by positivity)
    (fun x ↦ (hasDerivAt_id x).mul (by simpa using ((hasDerivAt_id x).const_mul K).exp))
    (fun x ↦ by
      rw [show 1 * Real.exp (K * x) + x * (Real.exp (K * x) * K) =
        Real.exp (K * x) * (1 + K * x) by ring, abs_mul, abs_of_pos (Real.exp_pos _), hsplit]
      have h1 : 1 + |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
      have h2 : |1 + K * x| ≤ (1 + K) * Real.exp |x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_nonneg hK]
        nlinarith only [h1, hK, abs_nonneg x, mul_le_mul_of_nonneg_left h1 hK]
      calc _ ≤ Real.exp (K * |x|) * ((1 + K) * Real.exp |x|) :=
            mul_le_mul (hexp x) h2 (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring) x y
  have q₁ : |mgf X μ K - mgf Y μ K| ≤ (1 + K) * (9 * δ * E) := by
    rw [mgf, mgf, ← integral_sub iX iY]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hW.const_mul (1 + K))
      (.of_forall fun ω ↦ p₁ (X ω) (Y ω))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW' (by positivity)
  have q₂ : |(∫ ω, X ω * Real.exp (K * X ω) ∂μ) - ∫ ω, Y ω * Real.exp (K * Y ω) ∂μ| ≤
      (1 + K) * (9 * δ * E) := by
    rw [← integral_sub jX jY]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hW.const_mul (1 + K))
      (.of_forall fun ω ↦ p₂ (X ω) (Y ω))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hW' (by positivity)
  have q₃ : |∫ ω, Y ω * Real.exp (K * Y ω) ∂μ| ≤ 2 * E := by
    obtain ⟨h₁, h₂⟩ := integrable_exp_mul_abs hY hb hYb (K + 1)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h₁ (.of_forall fun ω ↦ ?_)).trans (h₂.trans ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, hsplit, mul_comm]
      exact mul_le_mul (hexp _) (by linarith [Real.add_one_le_exp |Y ω|]) (abs_nonneg _)
        (Real.exp_pos _).le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      linarith only [show 0 ≤ (K + 1) ^ 2 * b ^ 2 by positivity]
  have mX := one_le_mgf hX2 hX0 iX
  have mY := one_le_mgf hY2 hY0 iY
  set m := mgf X μ K
  set m' := mgf Y μ K
  set N := ∫ ω, X ω * Real.exp (K * X ω) ∂μ
  set N' := ∫ ω, Y ω * Real.exp (K * Y ω) ∂μ
  have r₁ : |Real.log m - Real.log m'| ≤ |m - m'| := by
    have key : ∀ {u v : ℝ}, 1 ≤ u → 1 ≤ v → Real.log u - Real.log v ≤ |u - v| := by
      intro u v hu hv
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity)]
      refine (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
      exact div_le_self (abs_nonneg _) hv
    exact abs_le.2 ⟨by linarith [key mY mX, abs_sub_comm m m'], key mX mY⟩
  have hm : 0 < m := one_pos.trans_le mX
  have hm' : 0 < m' := one_pos.trans_le mY
  have r₂ : |N / m - N' / m'| ≤ |N - N'| + |N'| * |m - m'| := by
    rw [show N / m - N' / m' = (N - N') / m - N' * (m - m') / (m * m') by field_simp; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hm]
      exact div_le_self (abs_nonneg _) mX
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < m * m')]
      exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le mX mY)
  rw [deriv_cgf nX, deriv_cgf nY]
  change |Real.log m - Real.log m'| + |N / m - N' / m'| ≤ _
  have hEE : E * E ≤ Real.exp (4 * b ^ 2) * Real.exp (4 * b ^ 2 * K ^ 2) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith only [mul_nonneg (sq_nonneg b) (sq_nonneg (K - 1))]
  have hS : 0 ≤ (1 + K) * δ := by positivity
  calc |Real.log m - Real.log m'| + |N / m - N' / m'|
      ≤ |m - m'| + (|N - N'| + |N'| * |m - m'|) := add_le_add r₁ r₂
    _ ≤ (1 + K) * (9 * δ * E) + ((1 + K) * (9 * δ * E) + 2 * E * ((1 + K) * (9 * δ * E))) :=
        add_le_add q₁ (add_le_add q₂ (mul_le_mul q₃ q₁ (abs_nonneg _) (by positivity)))
    _ ≤ 36 * ((1 + K) * δ) * (E * E) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1
          (zero_le_one.trans hE1)) hS
        nlinarith only [this]
    _ ≤ 36 * ((1 + K) * δ) * (Real.exp (4 * b ^ 2) * Real.exp (4 * b ^ 2 * K ^ 2)) :=
        mul_le_mul_of_nonneg_left hEE (by positivity)
    _ = _ := by ring

end QuenchedIntermittency.OrderTilt
