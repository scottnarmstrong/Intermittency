module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.Integration

/-! # The Lyapunov bound for sums of independent random variables

For independent centred real random variables `ξ_k` (a finite family) with finite moments of order
`p ∈ (2, 3]`,
`|E e^{i Σ ξ_k} − exp(−½ Σ E ξ_k²)| ≤ 2 Σ E |ξ_k|^p`
(`norm_charFun_sum_sub_gaussian_le`). This is the inequality of the proof of Theorem 4.6, Step 4
(`10-pf-noise.tex`). `norm_charFun_map_sum_sub_gaussian_le` is the form for vectors, tested against
a direction `u`. The form conditional on a σ-algebra is in `MatrixChaos.Common.CondCLT.Conditional`.
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace

namespace MatrixChaos

/-- Second-order Taylor bound for `u ↦ e^{iu}`. -/
private theorem condCLT_norm_exp_sub_linear_le (u : ℝ) :
    ‖cexp (u * I) - 1 - u * I‖ ≤ u ^ 2 / 2 := by
  have key : ∀ v : ℝ, 0 ≤ v → ‖cexp (v * I) - 1 - v * I‖ ≤ v ^ 2 / 2 := by
    intro v hv
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (s * I) - 1 - s * I)
        ((cexp (s * I) - 1) * I) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
      exact ((h1.cexp.sub_const 1).sub h1).congr_deriv (by ring)
    have hcont : Continuous fun s : ℝ => (cexp (s * I) - 1) * I := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
      (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hint
    rw [← hint]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s) hv
      (.of_forall fun s hs => ?_) (continuous_id.intervalIntegrable _ _)).trans_eq (by simp)
    rw [norm_mul, norm_I, mul_one, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_of_nonneg hs.1.le)
  rcases le_total 0 u with hu | hu
  · exact key u hu
  · have hconj : cexp (u * I) - 1 - u * I =
        starRingEnd ℂ (cexp ((-u : ℝ) * I) - 1 - (-u : ℝ) * I) := by
      simp [← Complex.exp_conj, sub_eq_add_neg]
    rw [hconj, RCLike.norm_conj, ← neg_sq]
    exact key (-u) (neg_nonneg.2 hu)

/-- `|e^{iu} − 1 − iu + u²/2| ≤ |u|^p` for `p ∈ [2, 3]`. -/
private theorem condCLT_norm_exp_remainder_le {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) (u : ℝ) :
    ‖cexp (u * I) - 1 - u * I + (u : ℂ) ^ 2 / 2‖ ≤ |u| ^ p := by
  have hnorm : ‖(u : ℂ) * I‖ = |u| := by simp
  rcases le_total |u| 1 with hu | hu
  · have h := Complex.exp_bound (x := u * I) (hnorm.trans_le hu) (n := 3) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, ((u : ℂ) * I) ^ m / m.factorial =
        1 + u * I - (u : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, I_sq, Nat.factorial, sub_eq_add_neg, neg_div]
    rw [hsum, hnorm] at h
    have h3 : |u| ^ (3 : ℕ) ≤ |u| ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg u) hu (by linarith) (by simpa using hp3)
    calc ‖cexp (u * I) - 1 - u * I + (u : ℂ) ^ 2 / 2‖
        = ‖cexp (u * I) - (1 + u * I - (u : ℂ) ^ 2 / 2)‖ := by ring_nf
      _ ≤ |u| ^ 3 * 1 := h.trans (by gcongr; norm_num [Nat.factorial])
      _ ≤ |u| ^ p := by rwa [mul_one]
  · have h2 : u ^ 2 ≤ |u| ^ p := by
      rw [← sq_abs, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu (by simpa using hp)
    have hsq : ‖(u : ℂ) ^ 2 / 2‖ = u ^ 2 / 2 := by simp
    calc ‖cexp (u * I) - 1 - u * I + (u : ℂ) ^ 2 / 2‖
        ≤ u ^ 2 / 2 + u ^ 2 / 2 :=
          (norm_add_le _ _).trans (add_le_add (condCLT_norm_exp_sub_linear_le u) hsq.le)
      _ ≤ |u| ^ p := by linarith

/-- `|e^{-w/2} − 1 + w/2| ≤ w^{p/2}` for `w ≥ 0` and `p ∈ [2, 4]`. -/
private theorem condCLT_abs_exp_remainder_le {p w : ℝ} (hp : 2 ≤ p) (hp4 : p ≤ 4) (hw : 0 ≤ w) :
    |Real.exp (-w / 2) - (1 - w / 2)| ≤ w ^ (p / 2) := by
  rcases le_total w 1 with h | h
  · have h1 := Real.abs_exp_sub_one_sub_id_le (x := -w / 2)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have h2 : w ^ (2 : ℕ) ≤ w ^ (p / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hw h (by linarith) (by push_cast; linarith)
    calc |Real.exp (-w / 2) - (1 - w / 2)| = |Real.exp (-w / 2) - 1 - -w / 2| := by ring_nf
      _ ≤ (-w / 2) ^ 2 := h1
      _ ≤ w ^ (p / 2) := le_trans (by nlinarith) h2
  · have h1 : w ≤ w ^ (p / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ p / 2 by linarith)
    have h2 := Real.add_one_le_exp (-w / 2)
    have h3 : Real.exp (-w / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- The Lyapunov bound for one centred variable. -/
private theorem condCLT_single {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ (ENNReal.ofReal p) P) (hmean : ∫ ω, ξ ω ∂P = 0) :
    ‖∫ ω, cexp (ξ ω * I) ∂P - (Real.exp (-(∫ ω, ξ ω ^ 2 ∂P) / 2) : ℂ)‖ ≤
      2 * ∫ ω, |ξ ω| ^ p ∂P := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : MemLp ξ 2 P := hξ.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp)
  have h1 : Integrable ξ P := h2.integrable one_le_two
  have hsq : Integrable (fun ω => ξ ω ^ 2) P := h2.integrable_sq
  have hpow : Integrable (fun ω => |ξ ω| ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp0] using hξ.integrable_norm_rpow'
  set v := ∫ ω, ξ ω ^ 2 ∂P with hv
  have hv0 : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  have hexp : Integrable (fun ω => cexp (ξ ω * I)) P :=
    .of_bound (by have := hξ.aestronglyMeasurable.aemeasurable; fun_prop) 1
      (.of_forall fun ω => (norm_exp_ofReal_mul_I _).le)
  have hlin : Integrable (fun ω => (ξ ω : ℂ) * I) P := h1.ofReal.mul_const I
  have hquad : Integrable (fun ω => (ξ ω : ℂ) ^ 2 / 2) P := by
    simpa using (hsq.ofReal (𝕜 := ℂ)).div_const 2
  -- the Taylor expansion of the characteristic function
  have hR : ∫ ω, (cexp (ξ ω * I) - 1 - ξ ω * I + (ξ ω : ℂ) ^ 2 / 2) ∂P =
      ∫ ω, cexp (ξ ω * I) ∂P - (1 - (v : ℂ) / 2) := by
    have hi1 : Integrable (fun ω => cexp (ξ ω * I) - 1) P := hexp.sub (integrable_const 1)
    have hi2 : Integrable (fun ω => cexp (ξ ω * I) - 1 - ξ ω * I) P := hi1.sub hlin
    have e1 : ∫ ω, (ξ ω : ℂ) * I ∂P = 0 := by
      rw [integral_mul_const, integral_complex_ofReal, hmean, ofReal_zero, zero_mul]
    have e2 : ∫ ω, (ξ ω : ℂ) ^ 2 / 2 ∂P = (v : ℂ) / 2 := by
      rw [integral_div, hv, ← integral_complex_ofReal]
      simp
    rw [integral_add hi2 hquad, integral_sub hi1 hlin, integral_sub hexp (integrable_const 1),
      e1, e2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hA : ‖∫ ω, cexp (ξ ω * I) ∂P - (1 - (v : ℂ) / 2)‖ ≤ ∫ ω, |ξ ω| ^ p ∂P := by
    rw [← hR]
    exact norm_integral_le_of_norm_le hpow
      (.of_forall fun ω => condCLT_norm_exp_remainder_le hp hp3 _)
  -- Jensen: `v^{p/2} ≤ E|ξ|^p`
  have hJ : v ^ (p / 2) ≤ ∫ ω, |ξ ω| ^ p ∂P := by
    have hcomp : (fun ω => (ξ ω ^ 2) ^ (p / 2)) = fun ω => |ξ ω| ^ p := by
      funext ω
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    have h := (convexOn_rpow (p := p / 2) (by linarith)).map_integral_le
      (μ := P) (f := fun ω => ξ ω ^ 2)
      (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (.of_forall fun ω => sq_nonneg (ξ ω)) hsq (by simpa only [Function.comp_def, hcomp])
    simpa only [hcomp] using h
  have hB : ‖(1 - (v : ℂ) / 2) - (Real.exp (-v / 2) : ℂ)‖ ≤ ∫ ω, |ξ ω| ^ p ∂P := by
    have hcast : (1 - (v : ℂ) / 2) - (Real.exp (-v / 2) : ℂ) =
        ((1 - v / 2 - Real.exp (-v / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (condCLT_abs_exp_remainder_le hp (by linarith) hv0).trans hJ
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 - (v : ℂ) / 2) _).trans (add_le_add hA hB)

/-- `|∏ a_k − ∏ b_k| ≤ Σ |a_k − b_k|` for complex numbers of modulus at most one. -/
private theorem condCLT_norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hB : ‖∏ k ∈ s, b k‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => hb k)
    calc ‖a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k‖
        = ‖a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a j - b j) * ∏ k ∈ s, b k‖ := by ring_nf
      _ ≤ ‖a j‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ + ‖a j - b j‖ * ‖∏ k ∈ s, b k‖ := by
        simpa only [norm_mul] using norm_add_le (a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k))
          ((a j - b j) * ∏ k ∈ s, b k)
      _ ≤ 1 * (∑ k ∈ s, ‖a k - b k‖) + ‖a j - b j‖ * 1 := by
        gcongr
        exact ha j
      _ = ‖a j - b j‖ + ∑ k ∈ s, ‖a k - b k‖ := by ring

/-- **Lyapunov bound.** For a finite family of independent centred real random variables with finite
moments of order `p ∈ (2, 3]`, the characteristic function of the sum at `1` is close to the
Gaussian one: `|E e^{i Σ ξ_k} − exp(−½ Σ E ξ_k²)| ≤ 2 Σ E |ξ_k|^p`. -/
theorem norm_charFun_sum_sub_gaussian_le {p : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) {Ω ι : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hind : iIndepFun ξ P) (hξ : ∀ k, MemLp (ξ k) (ENNReal.ofReal p) P)
    (hmean : ∀ k, ∫ ω, ξ k ω ∂P = 0) :
    ‖∫ ω, cexp ((∑ k, ξ k ω : ℝ) * I) ∂P - (Real.exp (-(∑ k, ∫ ω, ξ k ω ^ 2 ∂P) / 2) : ℂ)‖ ≤
      2 * ∑ k, ∫ ω, |ξ k ω| ^ p ∂P := by
  have hprod : ∫ ω, cexp ((∑ k, ξ k ω : ℝ) * I) ∂P = ∏ k, ∫ ω, cexp (ξ k ω * I) ∂P := by
    simp_rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact hind.integral_fun_prod_comp (f := fun _ (x : ℝ) => cexp (x * I))
      (fun k => (hξ k).aestronglyMeasurable.aemeasurable)
      fun _ => (by fun_prop : Continuous fun x : ℝ => cexp (x * I)).aestronglyMeasurable
  have hgauss : (Real.exp (-(∑ k, ∫ ω, ξ k ω ^ 2 ∂P) / 2) : ℂ) =
      ∏ k, (Real.exp (-(∫ ω, ξ k ω ^ 2 ∂P) / 2) : ℂ) := by
    rw [← ofReal_prod, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hprod, hgauss, Finset.mul_sum]
  refine (condCLT_norm_prod_sub_prod_le _ (fun k => ?_) fun k => ?_).trans
    (Finset.sum_le_sum fun k _ => condCLT_single hp.le hp3 (hξ k) (hmean k))
  · exact (norm_integral_le_of_norm_le_const (C := 1)
      (.of_forall fun ω => (norm_exp_ofReal_mul_I _).le)).trans_eq (by simp)
  · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ ∫ ω, ξ k ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    linarith

/-- **Lyapunov bound, vector form.** For independent random vectors `ξ_k` whose components along `u`
are centred with finite moments of order `p ∈ (2, 3]`, the characteristic function of the sum at `u`
is close to the Gaussian one. No normalization of `u` is needed. -/
theorem norm_charFun_map_sum_sub_gaussian_le {p : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) {Ω ι E : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ξ : ι → Ω → E} (hind : iIndepFun ξ P)
    (hm : ∀ k, AEMeasurable (ξ k) P) (u : E)
    (hξ : ∀ k, MemLp (fun ω => ⟪u, ξ k ω⟫) (ENNReal.ofReal p) P)
    (hmean : ∀ k, ∫ ω, ⟪u, ξ k ω⟫ ∂P = 0) :
    ‖charFun (P.map fun ω => ∑ k, ξ k ω) u -
        (Real.exp (-(∑ k, ∫ ω, ⟪u, ξ k ω⟫ ^ 2 ∂P) / 2) : ℂ)‖ ≤
      2 * ∑ k, ∫ ω, |⟪u, ξ k ω⟫| ^ p ∂P := by
  have h : charFun (P.map fun ω => ∑ k, ξ k ω) u =
      ∫ ω, cexp ((∑ k, ⟪u, ξ k ω⟫ : ℝ) * I) ∂P := by
    rw [charFun_apply, integral_map (Finset.aemeasurable_fun_sum _ fun k _ => hm k)
      (by fun_prop : Continuous fun x : E => cexp (⟪x, u⟫ * I)).aestronglyMeasurable]
    simp_rw [real_inner_comm u, inner_sum]
  rw [h]
  exact norm_charFun_sum_sub_gaussian_le hp hp3 (ξ := fun k ω => ⟪u, ξ k ω⟫)
    (hind.comp (fun _ x => ⟪u, x⟫) fun _ => (continuous_const.inner continuous_id).measurable)
    hξ hmean

end MatrixChaos
