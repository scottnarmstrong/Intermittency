module

public import MatrixChaos.Comparisons.CRVTwoPoint.Sphere
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Laplace asymptotics on the sphere

`crvPhi d a = ∫ exp (-a (1 - w₁²)) dσ(w)` satisfies `a^{(d-1)/2} crvPhi d a → κ ∈ (0, ∞)`. The
proof writes `σ` as the radial projection of the uniform measure on the unit ball and scales the
last `d - 1` coordinates by `a^{-1/2}`. -/

public section

open MeasureTheory Matrix ProbabilityTheory Filter Topology

namespace MatrixChaos.Comparisons

/-- The Laplace integral `φ(a) = ∫ exp (-a (1 - w₁²)) dσ(w)` on the sphere. -/
@[expose] noncomputable def crvPhi (d : ℕ) (a : ℝ) : ℝ :=
  ∫ w, Real.exp (-(a * (1 - (w ⬝ᵥ crvE d) ^ 2))) ∂crvSphere d

/-- `φ` can be computed with any unit vector in place of the first coordinate vector. -/
theorem crvPhi_eq {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) (a : ℝ) :
    crvPhi d a = ∫ w, Real.exp (-(a * (1 - (w ⬝ᵥ p) ^ 2))) ∂crvSphere d :=
  integral_crvSphere_dot (crvE_dot_self hd) hp fun x => Real.exp (-(a * (1 - x ^ 2)))

theorem integrable_crvPhi {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) (a : ℝ) :
    Integrable (fun w => Real.exp (-(a * (1 - (w ⬝ᵥ p) ^ 2)))) (crvSphere d) := by
  have hm : Continuous fun w : Fin d → ℝ => Real.exp (-(a * (1 - (w ⬝ᵥ p) ^ 2))) := by
    unfold dotProduct; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp |a|) ?_
  filter_upwards [ae_crvSphere hd] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h1 := crvDot_sq_le hw hp
  have h2 := sq_nonneg (w ⬝ᵥ p)
  calc -(a * (1 - (w ⬝ᵥ p) ^ 2)) ≤ |a * (1 - (w ⬝ᵥ p) ^ 2)| := neg_le_abs _
    _ = |a| * (1 - (w ⬝ᵥ p) ^ 2) := by rw [abs_mul, abs_of_nonneg (a := 1 - _) (by linarith)]
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a| := mul_one _

theorem crvPhi_antitone {d : ℕ} (hd : 0 < d) : Antitone (crvPhi d) := by
  intro a b hab
  refine integral_mono_ae (integrable_crvPhi hd (crvE_dot_self hd) b)
    (integrable_crvPhi hd (crvE_dot_self hd) a) ?_
  filter_upwards [ae_crvSphere hd] with w hw
  have h1 := crvDot_sq_le hw (crvE_dot_self hd)
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab (by linarith)))

theorem crvPhi_pos {d : ℕ} (hd : 0 < d) (a : ℝ) : 0 < crvPhi d a := by
  exact integral_exp_pos (integrable_crvPhi hd (crvE_dot_self hd) a)

/-- The integrand after scaling, in the coordinates `(t, z) ∈ ℝ × ℝⁿ`. -/
private noncomputable def lapF (n : ℕ) (r a : ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 + r * (p.2 ⬝ᵥ p.2) < 1}.indicator
    (fun p => Real.exp (-(a * (1 - p.1 ^ 2 / (p.1 ^ 2 + r * (p.2 ⬝ᵥ p.2)))))) p

private theorem measurable_dot (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => p.2 ⬝ᵥ p.2 :=
  continuous_crvDot.measurable.comp measurable_snd

private theorem measurable_lapF (n : ℕ) (r a : ℝ) : Measurable (lapF n r a) := by
  have h := measurable_dot n
  refine Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)

private theorem dot_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The dominating function. -/
private noncomputable def lapB (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun _ => 1) p.1 * Real.exp (-(p.2 ⬝ᵥ p.2))

private theorem integrable_lapB (n : ℕ) : Integrable (lapB n) := by
  have h1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have h : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-1 * x i ^ 2)) :=
    Integrable.fintype_prod fun i => integrable_exp_neg_mul_sq one_pos
  have h2 : Integrable (fun y : Fin n → ℝ => Real.exp (-(y ⬝ᵥ y))) := by
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_sum, dotProduct, ← Finset.sum_neg_distrib, neg_mul, one_mul, sq]
  exact h1.mul_prod h2

private theorem lap_exponent {t q a : ℝ} (ht : t ≠ 0) (hq : 0 ≤ q) (ha : 0 < a) :
    a * (1 - t ^ 2 / (t ^ 2 + a⁻¹ * q)) = q / (t ^ 2 + a⁻¹ * q) := by
  have : 0 < t ^ 2 + a⁻¹ * q := by positivity
  field_simp
  ring

private theorem lapF_le {n : ℕ} {a : ℝ} (ha : 0 < a) {p : ℝ × (Fin n → ℝ)} (hp : p.1 ≠ 0) :
    ‖lapF n a⁻¹ a p‖ ≤ lapB n p := by
  have hq := dot_nonneg p.2
  have hB : 0 ≤ lapB n p :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  unfold lapF
  by_cases h : p ∈ {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 + a⁻¹ * (p.2 ⬝ᵥ p.2) < 1}
  · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (Real.exp_pos _).le, lap_exponent hp hq ha]
    have h' : p.1 ^ 2 + a⁻¹ * (p.2 ⬝ᵥ p.2) < 1 := h
    have h0 : 0 ≤ a⁻¹ * (p.2 ⬝ᵥ p.2) := by positivity
    have ht : p.1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
      rw [← sq]; linarith))
    rw [lapB, Set.indicator_of_mem ht, one_mul, Real.exp_le_exp, neg_le_neg_iff,
      le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hq h'.le
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact hB

/-- The Laplace integral in the coordinates `(t, z)`. -/
private theorem crvPhi_eq_scaled (n : ℕ) {a : ℝ} (ha : 0 < a) :
    a ^ ((n : ℝ) / 2) * crvPhi (n + 1) a =
      (volume (crvBall (n + 1))).toReal⁻¹ * ∫ p, lapF n a⁻¹ a p := by
  have hne : ∀ᵐ p : ℝ × (Fin n → ℝ), p.1 ≠ 0 := by
    have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_fst.ae this
  have hint1 : Integrable (lapF n 1 a) := by
    have h : volume {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 + 1 * (p.2 ⬝ᵥ p.2) < 1} ≠ ⊤ := by
      have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage
        (s := {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 + 1 * (p.2 ⬝ᵥ p.2) < 1})
        (measurableSet_lt (by have := measurable_dot n; fun_prop)
          measurable_const).nullMeasurableSet
      rw [← e]
      convert volume_crvBall_ne_top (d := n + 1) using 3
      ext x
      simp [crvBall, dotProduct, Fin.sum_univ_succ, Fin.tail, sq]
    have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 + 1 * (p.2 ⬝ᵥ p.2) < 1} :=
      measurableSet_lt (by have := measurable_dot n; fun_prop) measurable_const
    refine (((integrable_indicator_iff hm).2 (integrableOn_const h (C := (1 : ℝ)))).mono'
      (measurable_lapF n 1 a).aestronglyMeasurable (Eventually.of_forall fun p => ?_))
    unfold lapF
    rw [norm_indicator_eq_indicator_norm]
    refine Set.indicator_le_indicator ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    have hq := dot_nonneg p.2
    exact mul_nonneg ha.le (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity)))
  have hint2 : Integrable (lapF n a⁻¹ a) := (integrable_lapB n).mono'
    (measurable_lapF n _ a).aestronglyMeasurable (hne.mono fun p hp => lapF_le ha hp)
  have h1 : crvPhi (n + 1) a = (volume (crvBall (n + 1))).toReal⁻¹ * ∫ p, lapF n 1 a p := by
    have hc : Continuous fun w : Fin (n + 1) → ℝ =>
        Real.exp (-(a * (1 - (w ⬝ᵥ crvE (n + 1)) ^ 2))) := by
      unfold dotProduct; fun_prop
    have hN : Measurable fun x : Fin (n + 1) → ℝ => (√(x ⬝ᵥ x))⁻¹ • x :=
      continuous_crvDot.measurable.sqrt.inv.smul measurable_id
    rw [crvPhi, crvSphere, integral_map hN.aemeasurable hc.aestronglyMeasurable, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← integral_indicator isOpen_crvBall.measurableSet,
      ← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).integral_comp']
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : x ⬝ᵥ x = x 0 ^ 2 + 1 * ((fun i : Fin n => x i.succ) ⬝ᵥ fun i => x i.succ) := by
      simp [dotProduct, Fin.sum_univ_succ, sq]
    have hx0 : x ⬝ᵥ crvE (n + 1) = x 0 := by simp [crvE, dotProduct]
    change _ = lapF n 1 a (x 0, fun i => x i.succ)
    simp only [lapF, Set.indicator_apply, crvBall, Set.mem_ofPred_eq, ← hx, smul_dotProduct, hx0,
      smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (dot_nonneg x)]
    simp only [div_eq_inv_mul]
  have h2 : ∫ p, lapF n 1 a p = a ^ (-((n : ℝ) / 2)) * ∫ p, lapF n a⁻¹ a p := by
    rw [Measure.volume_eq_prod, integral_prod _ hint1, integral_prod _ hint2,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hs := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun y => lapF n 1 a (t, y)) (√a)⁻¹ (hR := by positivity)
    have hr : ((√a)⁻¹ ^ n)⁻¹ = a ^ ((n : ℝ) / 2) := by
      rw [inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      congr 1; ring
    rw [Module.finrank_fin_fun, hr, smul_eq_mul] at hs
    simp only []
    have hsc : (fun y => lapF n 1 a (t, (√a)⁻¹ • y)) = fun y => lapF n a⁻¹ a (t, y) := by
      funext y
      have : 1 * (((√a)⁻¹ • y) ⬝ᵥ ((√a)⁻¹ • y)) = a⁻¹ * (y ⬝ᵥ y) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, one_mul, ← mul_assoc,
          ← mul_inv, Real.mul_self_sqrt ha.le]
      simp only [lapF, Set.indicator_apply, Set.mem_ofPred_eq, this]
    rw [hsc] at hs
    rw [hs, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [h1, h2]
  have : a ^ ((n : ℝ) / 2) * a ^ (-((n : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  linear_combination ((volume (crvBall (n + 1))).toReal⁻¹ * ∫ p, lapF n a⁻¹ a p) * this

/-- **Laplace asymptotics**: `a^{(d-1)/2} φ(a)` has a limit in `(0, ∞)` as `a → ∞`. -/
theorem exists_tendsto_crvPhi {d : ℕ} (hd : 0 < d) : ∃ κ : ℝ, 0 < κ ∧
    Tendsto (fun a : ℝ => a ^ (((d : ℝ) - 1) / 2) * crvPhi d a) atTop (𝓝 κ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let G (p : ℝ × (Fin n → ℝ)) : ℝ :=
    {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 < 1}.indicator
      (fun p => Real.exp (-((p.2 ⬝ᵥ p.2) / p.1 ^ 2))) p
  have hG1 {p : ℝ × (Fin n → ℝ)} (h : p.1 ^ 2 < 1) :
      G p = Real.exp (-((p.2 ⬝ᵥ p.2) / p.1 ^ 2)) :=
    Set.indicator_of_mem (s := {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 < 1}) h _
  have hG0 {p : ℝ × (Fin n → ℝ)} (h : ¬p.1 ^ 2 < 1) : G p = 0 :=
    Set.indicator_of_notMem (s := {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 < 1}) h _
  have hne : ∀ᵐ p : ℝ × (Fin n → ℝ), p.1 ≠ 0 ∧ p.1 ^ 2 ≠ 1 := by
    have : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ^ 2 ≠ 1 := by
      have h (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]
      filter_upwards [h 0, h 1, h (-1)] with t h0 h1 h2
      exact ⟨h0, fun h => (sq_eq_one_iff.1 h).elim h1 h2⟩
    exact Measure.quasiMeasurePreserving_fst.ae this
  have hlim : Tendsto (fun a : ℝ => ∫ p, lapF n a⁻¹ a p) atTop (𝓝 (∫ p, G p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (lapB n)
      (Eventually.of_forall fun a => (measurable_lapF n _ a).aestronglyMeasurable) ?_
      (integrable_lapB n) ?_
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact hne.mono fun p hp => lapF_le ha hp.1
    · filter_upwards [hne] with p hp
      have ht : 0 < p.1 ^ 2 := by have := hp.1; positivity
      have hd : Tendsto (fun a : ℝ => p.1 ^ 2 + a⁻¹ * (p.2 ⬝ᵥ p.2)) atTop (𝓝 (p.1 ^ 2)) := by
        simpa using (tendsto_inv_atTop_zero.mul_const (p.2 ⬝ᵥ p.2)).const_add (p.1 ^ 2)
      by_cases h1 : p.1 ^ 2 < 1
      · rw [hG1 h1]
        refine ((Real.continuous_exp.tendsto _).comp
          ((tendsto_const_nhds.div hd ht.ne').neg)).congr' ?_
        filter_upwards [hd.eventually (gt_mem_nhds h1), eventually_gt_atTop 0] with a h2 ha
        rw [lapF, Set.indicator_of_mem (by exact h2), lap_exponent hp.1 (dot_nonneg _) ha]
        rfl
      · rw [hG0 h1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with a ha
        have hq := dot_nonneg p.2
        have : 0 ≤ a⁻¹ * (p.2 ⬝ᵥ p.2) := by positivity
        rw [lapF, Set.indicator_of_notMem]
        change ¬(p.1 ^ 2 + a⁻¹ * (p.2 ⬝ᵥ p.2) < 1)
        linarith
  have hGnn : ∀ p, 0 ≤ G p := fun p => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) p
  have hGi : Integrable G := by
    have hm : Measurable G := by
      have h := measurable_dot n
      exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)
    refine (integrable_lapB n).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hne] with p hp
    rw [Real.norm_of_nonneg (hGnn p)]
    by_cases h1 : p.1 ^ 2 < 1
    · have ht : p.1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
        rw [← sq]; exact h1.le))
      have hp0 := hp.1
      rw [hG1 h1, lapB, Set.indicator_of_mem ht, one_mul, Real.exp_le_exp, neg_le_neg_iff,
        le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (dot_nonneg _) h1.le
    · rw [hG0 h1]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  have hGpos : 0 < ∫ p, G p := by
    rw [integral_pos_iff_support_of_nonneg hGnn hGi]
    have ho : IsOpen {p : ℝ × (Fin n → ℝ) | p.1 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (ho.measure_pos volume ⟨0, by simp⟩).trans_le (measure_mono fun p hp => ?_)
    rw [Function.mem_support, hG1 hp]
    exact (Real.exp_pos _).ne'
  have hv : 0 < (volume (crvBall (n + 1))).toReal⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos volume_crvBall_ne_zero volume_crvBall_ne_top)
  refine ⟨_, mul_pos hv hGpos, (hlim.const_mul _).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [← crvPhi_eq_scaled n ha]
  simp

/-- Lower bound for the Laplace integral: `φ(a) ≥ c (1 + a)^{-(d-1)/2}` for `a ≥ 0`. -/
theorem exists_le_crvPhi {d : ℕ} (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧
    ∀ a : ℝ, 0 ≤ a → c ≤ (1 + a) ^ (((d : ℝ) - 1) / 2) * crvPhi d a := by
  obtain ⟨κ, hκ, hlim⟩ := exists_tendsto_crvPhi hd
  have hρ : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := mod_cast hd
    linarith
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((hlim.eventually (lt_mem_nhds (half_lt_self hκ))).and (eventually_ge_atTop 0))
  have hA0 := (hA A le_rfl).2
  refine ⟨min (κ / 2) (crvPhi d A), lt_min (by positivity) (crvPhi_pos hd A), fun a ha => ?_⟩
  rcases le_total A a with h | h
  · refine (min_le_left _ _).trans ((hA a h).1.le.trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha (by linarith) hρ) (crvPhi_pos hd a).le
  · refine (min_le_right _ _).trans ((crvPhi_antitone hd h).trans ?_)
    exact le_mul_of_one_le_left (crvPhi_pos hd a).le (Real.one_le_rpow (by linarith) hρ)

end MatrixChaos.Comparisons
