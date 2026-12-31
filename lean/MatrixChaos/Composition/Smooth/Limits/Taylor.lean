module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Line integrals of random `C¹` fields: two-point bounds and Taylor remainders

Generalizing `Composition/Jacobian/Difference.lean` to fields with values in any complete normed
space: if `q`-th moments of `fderiv (F ω)` are bounded on the segment `[x, x + v]`, then so are those
of `F ω (x + v) - F ω x` (Jensen along the segment and Fubini), and if the `q`-th moments of
`fderiv (F ω) y - fderiv (F ω) z` are bounded by `C ‖y - z‖^q`, then the Taylor remainder
`F ω (x + v) - F ω x - fderiv (F ω) x v` has `L^q` norm at most `C^{1/q} ‖v‖²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
private theorem norm_integral_pow_le_of_continuous {f : ℝ → G} (hf : Continuous f) (q : ℕ) :
    ‖∫ r in (0 : ℝ)..1, f r‖ ^ q ≤ ∫ r in (0 : ℝ)..1, ‖f r‖ ^ q := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) q).map_integral_le (continuous_pow q).continuousOn
    isClosed_Ici (ae_of_all _ fun r => norm_nonneg (f r))
    (hf.norm.intervalIntegrable 0 1).1 ((hf.norm.pow q).intervalIntegrable 0 1).1

omit [CompleteSpace G] in
/-- Jensen along `[0, 1]` followed by Fubini. -/
private theorem lintegral_norm_integral_pow_le [SFinite P] {Φ : Ω → ℝ → G}
    (hΦ : StronglyMeasurable (Function.uncurry Φ)) (hc : ∀ ω, Continuous (Φ ω)) (q : ℕ) {A : ℝ}
    (hA : ∀ r ∈ Ioc (0 : ℝ) 1, ∫⁻ ω, ENNReal.ofReal (‖Φ ω r‖ ^ q) ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal (‖∫ r in (0 : ℝ)..1, Φ ω r‖ ^ q) ∂P ≤ ENNReal.ofReal A := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hn : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (‖Φ p.1 p.2‖ ^ q)) :=
    (hΦ.norm.measurable.pow_const q).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ∫⁻ r, ENNReal.ofReal (‖Φ ω r‖ ^ q) ∂μ ∂P := by
      refine lintegral_mono fun ω => ?_
      refine (ENNReal.ofReal_le_ofReal (norm_integral_pow_le_of_continuous (hc ω) q)).trans ?_
      have hi : Continuous (fun r : ℝ => ‖Φ ω r‖ ^ q) := (hc ω).norm.pow q
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
        (hi.intervalIntegrable 0 1).1 (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)]
    _ = ∫⁻ r, ∫⁻ ω, ENNReal.ofReal (‖Φ ω r‖ ^ q) ∂P ∂μ :=
      lintegral_lintegral_swap hn.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal A ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
        with r hr using hA r hr
    _ = _ := by simp

variable {F : Ω → EuclideanSpace ℝ (Fin d) → G}

/-- If the `q`-th moments of `fderiv (F ω)` are at most `A` on the segment `[x, x + v]`, then the
`q`-th moment of `F ω (x + v) - F ω x` is at most `A ‖v‖^q`. -/
theorem lintegral_norm_sub_pow_le [SFinite P] (hf : ∀ ω, ContDiff ℝ 1 (F ω))
    (hm : StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (F p.1) p.2)
    (q : ℕ) {A : ℝ} (hA0 : 0 ≤ A) (x v : EuclideanSpace ℝ (Fin d))
    (hA : ∀ r ∈ Ioc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (F ω) (x + r • v)‖ ^ q) ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal (‖F ω (x + v) - F ω x‖ ^ q) ∂P ≤ ENNReal.ofReal (A * ‖v‖ ^ q) := by
  let Φ (ω : Ω) (r : ℝ) := fderiv ℝ (F ω) (x + r • v) v
  have hΦc (ω : Ω) : Continuous (Φ ω) :=
    (((hf ω).continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hΦm : StronglyMeasurable (Function.uncurry Φ) :=
    (ContinuousLinearMap.apply ℝ G v).continuous.comp_stronglyMeasurable
      (hm.comp_measurable (measurable_fst.prodMk
        (measurable_const.add (measurable_snd.smul_const v))))
  have hid (ω : Ω) : F ω (x + v) - F ω x = ∫ r in (0 : ℝ)..1, Φ ω r := by
    have hline (r : ℝ) : HasDerivAt (fun a : ℝ => x + a • v) v r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add x
    have hd (r : ℝ) : HasDerivAt (fun a : ℝ => F ω (x + a • v)) (Φ ω r) r :=
      ((hf ω).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hline r)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((hΦc ω).intervalIntegrable 0 1)).symm
  simp only [hid]
  refine (lintegral_norm_integral_pow_le hΦm hΦc q (A := A * ‖v‖ ^ q) fun r hr => ?_)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (F ω) (x + r • v)‖ ^ q) * ENNReal.ofReal (‖v‖ ^ q) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((fderiv ℝ (F ω) (x + r • v)).le_opNorm v) q)
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hA0]
      gcongr
      exact hA r hr

/-- The Taylor remainder: if `E ‖fderiv (F ω) y - fderiv (F ω) z‖^q ≤ C ‖y - z‖^q`, then
`E ‖F ω (x + v) - F ω x - fderiv (F ω) x v‖^q ≤ C ‖v‖^q ‖v‖^q`. -/
theorem lintegral_norm_remainder_pow_le [SFinite P] (hf : ∀ ω, ContDiff ℝ 1 (F ω))
    (hm : StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (F p.1) p.2)
    (q : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y z, ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (F ω) y - fderiv ℝ (F ω) z‖ ^ q) ∂P ≤
      ENNReal.ofReal (C * ‖y - z‖ ^ q)) (x v : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (‖F ω (x + v) - F ω x - fderiv ℝ (F ω) x v‖ ^ q) ∂P ≤
      ENNReal.ofReal (C * ‖v‖ ^ q * ‖v‖ ^ q) := by
  let F' (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) := F ω y - fderiv ℝ (F ω) x y
  have hd (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (F' ω) y = fderiv ℝ (F ω) y - fderiv ℝ (F ω) x :=
    (((hf ω).differentiable one_ne_zero y).hasFDerivAt.sub
      (fderiv ℝ (F ω) x).hasFDerivAt).fderiv
  have key := lintegral_norm_sub_pow_le (P := P) (F := F')
    (fun ω => (hf ω).sub (fderiv ℝ (F ω) x).contDiff)
    (by simp only [hd]; exact hm.sub (hm.comp_measurable
      (measurable_fst.prodMk (measurable_const (a := x))))) q (A := C * ‖v‖ ^ q)
    (by positivity) x v fun r hr => by
    simp only [hd]
    refine (hbound _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hr.1.le hr.2)) hC
  have e (ω : Ω) : F' ω (x + v) - F' ω x = F ω (x + v) - F ω x - fderiv ℝ (F ω) x v := by
    simp only [F', map_add]; abel
  simpa only [e] using key

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- From a bound on the lintegral of the `q`-th power to a bound on the `L^q` norm. -/
theorem eLpNorm_le_of_lintegral_pow_le {X : Ω → G} (hX : AEStronglyMeasurable X P) {q : ℕ}
    (hq : 0 < q) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂P ≤ ENNReal.ofReal A) :
    eLpNorm X q P ≤ ENNReal.ofReal (A ^ (q : ℝ)⁻¹) := by
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (Nat.cast_ne_zero.2 hq.ne') (ENNReal.natCast_ne_top q)
    hX, ENNReal.toReal_natCast, one_div]
  have en (z : G) : ‖z‖ₑ ^ (q : ℝ) = ENNReal.ofReal (‖z‖ ^ q) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le, Real.rpow_natCast]
  simp only [en]
  rw [← ENNReal.ofReal_rpow_of_nonneg hA (inv_nonneg.2 hr.le)]
  exact ENNReal.rpow_le_rpow h (inv_nonneg.2 hr.le)

/-- The `L^q` norm form of the Taylor remainder bound: the remainder is at most `C^{1/q} ‖v‖²`. -/
theorem eLpNorm_remainder_le [SFinite P] (hf : ∀ ω, ContDiff ℝ 1 (F ω))
    (hm : StronglyMeasurable fun p : Ω × EuclideanSpace ℝ (Fin d) => fderiv ℝ (F p.1) p.2)
    {q : ℕ} (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y z, ∫⁻ ω, ENNReal.ofReal (‖fderiv ℝ (F ω) y - fderiv ℝ (F ω) z‖ ^ q) ∂P ≤
      ENNReal.ofReal (C * ‖y - z‖ ^ q)) (x v : EuclideanSpace ℝ (Fin d))
    (hR : AEStronglyMeasurable (fun ω => F ω (x + v) - F ω x - fderiv ℝ (F ω) x v) P) :
    eLpNorm (fun ω => F ω (x + v) - F ω x - fderiv ℝ (F ω) x v) q P ≤
      ENNReal.ofReal (C ^ (q : ℝ)⁻¹ * ‖v‖ ^ 2) := by
  refine (eLpNorm_le_of_lintegral_pow_le hR hq (by positivity)
    (lintegral_norm_remainder_pow_le hf hm q hC hbound x v)).trans (le_of_eq ?_)
  have ha : (‖v‖ ^ q) ^ (q : ℝ)⁻¹ = ‖v‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ (by positivity),
      Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg hC (by positivity)) (by positivity),
    Real.mul_rpow hC (by positivity), ha]
  congr 1
  ring

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- From an `L^q` norm bound to a bound on the lintegral of the `q`-th power. -/
theorem lintegral_pow_le_of_eLpNorm_le {X : Ω → G} (hX : AEStronglyMeasurable X P) {q : ℕ}
    (hq : 0 < q) {c : ℝ}
    (h : eLpNorm X q P ≤ ENNReal.ofReal c) :
    ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂P ≤ ENNReal.ofReal (c ^ q) := by
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have en (z : G) : ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ (q : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le, Real.rpow_natCast]
  simp only [en]
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hr]
  rw [eLpNorm_eq_eLpNorm' (Nat.cast_ne_zero.2 hq.ne') (ENNReal.natCast_ne_top q) hX,
    ENNReal.toReal_natCast] at h
  refine (ENNReal.rpow_le_rpow h hr.le).trans ?_
  rcases le_or_gt 0 c with hc | hc
  · rw [ENNReal.ofReal_rpow_of_nonneg hc hr.le, Real.rpow_natCast]
  · rw [ENNReal.ofReal_of_nonpos hc.le, ENNReal.zero_rpow_of_pos hr]; exact bot_le

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- A bound on the lintegral of the `q`-th power is a moment bound. -/
theorem integrable_integral_pow_le_of_lintegral_le {X : Ω → G} (hX : AEStronglyMeasurable X P)
    {q : ℕ} {A : ℝ} (hA : 0 ≤ A) (h : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂P ≤ ENNReal.ofReal A) :
    Integrable (fun ω => ‖X ω‖ ^ q) P ∧ ∫ ω, ‖X ω‖ ^ q ∂P ≤ A := by
  have h0 : 0 ≤ᵐ[P] fun ω => ‖X ω‖ ^ q := ae_of_all _ fun _ => by positivity
  have hi : Integrable (fun ω => ‖X ω‖ ^ q) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hX.norm.pow q) h0).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 (hX.norm.pow q)]
  exact ENNReal.toReal_le_of_le_ofReal hA h

end MatrixChaos
