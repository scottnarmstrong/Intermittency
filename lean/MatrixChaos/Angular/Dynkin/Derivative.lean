module

public import MatrixChaos.Angular.Dynkin.Markov
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Angular.Dynkin.Continuity
import MatrixChaos.Angular.Dynkin.SmallTime
import MatrixChaos.Angular.Semigroup.Restart
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time differentiation of the angular transition semigroup -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Set Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularDynkin_weight (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t S : ℝ≥0) (ht : t ≤ S) (y : Fin d → ℝ) (q : ℝ) (hq : 0 < q) :
    Integrable (fun ω => euclidNorm ((brownianSL hG t ω)ᵀ *ᵥ y) ^ q) P ∧
      (∫ ω, euclidNorm ((brownianSL hG t ω)ᵀ *ᵥ y) ^ q ∂P) ≤
        Real.exp (|chatAExp d q| * S) * euclidNorm y ^ q := by
  by_cases hy : y = 0
  · subst y
    simp [mulVec_zero, euclidNorm, dotProduct, Real.zero_rpow hq.ne']
  have hm : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => euclidNorm (A *ᵥ y) ^ q) := by
    unfold euclidNorm dotProduct
    fun_prop
  have hlaw : IdentDistrib (fun ω => euclidNorm ((brownianSL hG t ω)ᵀ *ᵥ y) ^ q)
      (fun ω => euclidNorm (brownianSL hG t ω *ᵥ y) ^ q) P P :=
    (identDistrib_transpose_brownianSL hd hG t).comp hm
  obtain ⟨hi, he⟩ := integral_euclidNorm_mulVec_brownianSL_rpow hd hG t hy q
  exact ⟨hlaw.symm.integrable_snd hi, by
    rw [hlaw.integral_eq, he]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg _))⟩

/-- The first-order time increment has an error `o(s)` uniformly for bounded times and
bounded starting columns. -/
theorem angularTransition_timeIncrement (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (S : ℝ≥0) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t s : ℝ≥0), t ≤ S → s ≤ 1 →
      ∀ y : Fin d → ℝ, euclidNorm y ≤ R →
        |angularTransition hG (t + s) g y - angularTransition hG t g y -
            (s : ℝ) * angularTransition hG t (angularGenerator g) y| ≤
          ε * s + K * (s : ℝ) ^ ((3 : ℝ) / 2) := by
  let B₂ := Real.exp (|chatAExp d 2| * S) * R ^ 2
  let B₃ := Real.exp (|chatAExp d 3| * S) * R ^ 3
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hB₃ : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  let e := ε / (1 + B₂)
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨K, hK, hstep⟩ := angularTransition_smallTime hd hG hg hc he
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous (f := g) hc hg.continuous
  obtain ⟨hLc, hLk⟩ := continuous_hasCompactSupport_angularGenerator (g := g) hg hc
  have hex : ∃ L : ℝ, ∀ z, ‖angularGenerator g z‖ ≤ L :=
    HasCompactSupport.exists_bound_of_continuous (f := angularGenerator g) hLk hLc
  obtain ⟨L, hL⟩ := hex
  refine ⟨K * (B₂ + B₃), by positivity, ?_⟩
  intro t s ht hs y hy
  let z := fun ω => (brownianSL hG t ω)ᵀ *ᵥ y
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hz : Measurable z :=
    (continuous_id.matrix_transpose.matrix_mulVec continuous_const).measurable.comp
      (brownianSL hG t).measurable
  have hi (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) {c : ℝ} (hb : ∀ x, ‖f x‖ ≤ c) :
      Integrable (fun ω => f (z ω)) P :=
    (integrable_const c).mono' (hf.comp hz).aestronglyMeasurable (ae_of_all _ fun ω => hb _)
  have hT (x : Fin d → ℝ) : ‖angularTransition hG s g x‖ ≤ C := by
    simpa only [angularTransition, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => g ((brownianSL hG s ω)ᵀ *ᵥ x))
        (ae_of_all _ fun ω => hC ((brownianSL hG s ω)ᵀ *ᵥ x)))
  have h₀ := hi _ (measurable_angularTransition hG s hg.continuous.measurable) hT
  have h₁ := hi g hg.continuous.measurable hC
  have h₂ := (hi _ hLc.measurable hL).const_mul (s : ℝ)
  rw [angularTransition_add hd hG s t y hg.continuous.measurable hC]
  change |(∫ ω, angularTransition hG s g (z ω) ∂P) -
    (∫ ω, g (z ω) ∂P) - (s : ℝ) * (∫ ω, angularGenerator g (z ω) ∂P)| ≤ _
  have hsub : Integrable (fun ω => angularTransition hG s g (z ω) - g (z ω)) P :=
    h₀.sub h₁
  rw [← integral_const_mul, ← integral_sub h₀ h₁, ← integral_sub hsub h₂, ← Real.norm_eq_abs]
  obtain ⟨hi₂, hE₂⟩ := angularDynkin_weight hd hG t S ht y 2 (by norm_num)
  obtain ⟨hi₃, hE₃⟩ := angularDynkin_weight hd hG t S ht y 3 (by norm_num)
  have hp3 (r : ℝ) : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 3
  simp only [Real.rpow_two, hp3] at hi₂ hi₃ hE₂ hE₃
  have hE₂' : (∫ ω, euclidNorm (z ω) ^ 2 ∂P) ≤ B₂ := by
    refine hE₂.trans ?_
    have hnonneg : 0 ≤ euclidNorm y := Real.sqrt_nonneg _
    dsimp only [B₂]
    gcongr
  have hE₃' : (∫ ω, euclidNorm (z ω) ^ 3 ∂P) ≤ B₃ := by
    refine hE₃.trans ?_
    have hnonneg : 0 ≤ euclidNorm y := Real.sqrt_nonneg _
    dsimp only [B₃]
    gcongr
  have hcomp (ω : Ω) : ‖angularTransition hG s g (z ω) - g (z ω) -
      (s : ℝ) * angularGenerator g (z ω)‖ ≤
      e * s * euclidNorm (z ω) ^ 2 +
        K * (s : ℝ) ^ ((3 : ℝ) / 2) * (euclidNorm (z ω) ^ 2 + euclidNorm (z ω) ^ 3) := by
    rw [Real.norm_eq_abs]
    exact hstep s hs (z ω)
  let a := K * (s : ℝ) ^ ((3 : ℝ) / 2)
  have hsum : Integrable (fun ω => euclidNorm (z ω) ^ 2 + euclidNorm (z ω) ^ 3) P :=
    hi₂.add hi₃
  have hbound := (hi₂.const_mul (e * (s : ℝ))).add (hsum.const_mul a)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono ((h₀.sub h₁).sub h₂).norm hbound hcomp).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hi₂.const_mul (e * (s : ℝ))) (hsum.const_mul a),
    integral_const_mul, integral_const_mul, integral_add hi₂ hi₃]
  have heB : e * B₂ ≤ ε := by
    have h := div_mul_cancel₀ ε (show 1 + B₂ ≠ 0 by positivity)
    change e * (1 + B₂) = ε at h
    linarith only [h, he.le]
  calc
    _ ≤ e * (s : ℝ) * B₂ + a * (B₂ + B₃) := by
      have ha : 0 ≤ a := mul_nonneg hK (Real.rpow_nonneg s.coe_nonneg _)
      gcongr
    _ = (e * B₂) * (s : ℝ) + (K * (B₂ + B₃)) * (s : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp only [a]; ring
    _ ≤ _ := by gcongr

private theorem angularDynkin_hasDeriv_right (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (y : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ => angularTransition hG r.toNNReal g y)
      (angularTransition hG t.toNNReal (angularGenerator g) y) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici t \ {t} = Ioi t by ext; simp [lt_iff_le_and_ne']]
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨K, hK, hstep⟩ := angularTransition_timeIncrement hd hG hg hc t.toNNReal
    (R := euclidNorm y) (Real.sqrt_nonneg _) (half_pos hε)
  have hc' : Continuous (fun x : ℝ => K * Real.sqrt (x - t)) := by fun_prop
  obtain ⟨δ, hδ, hmod⟩ := Metric.continuousAt_iff.mp hc'.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx hxδ => ?_⟩
  have hx' : t < x := hx
  let s : ℝ≥0 := (x - t).toNNReal
  have hs : (s : ℝ) = x - t := Real.coe_toNNReal _ (sub_nonneg.mpr hx'.le)
  have hpos : 0 < (s : ℝ) := by rw [hs]; exact sub_pos.mpr hx'
  have hdist : dist x t = (s : ℝ) := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx'), hs]
  have hs1 : s ≤ 1 := by exact_mod_cast ((hdist ▸ (lt_min_iff.mp hxδ).2).le)
  have heq : t.toNNReal + s = x.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ ht, hs, Real.coe_toNNReal _ (ht.trans hx'.le)]
    ring
  have hb := hstep t.toNNReal s le_rfl hs1 y le_rfl
  rw [heq] at hb
  have hpow : (s : ℝ) ^ ((3 : ℝ) / 2) = (s : ℝ) * Real.sqrt s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have herr := hmod (lt_min_iff.mp hxδ).1
  simp only [sub_self, Real.sqrt_zero, mul_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)), ← hs] at herr
  rw [Real.dist_eq, slope_def_field, ← hs]
  have hrew : (angularTransition hG x.toNNReal g y - angularTransition hG t.toNNReal g y) / (s : ℝ) -
      angularTransition hG t.toNNReal (angularGenerator g) y =
      (angularTransition hG x.toNNReal g y - angularTransition hG t.toNNReal g y -
        (s : ℝ) * angularTransition hG t.toNNReal (angularGenerator g) y) / (s : ℝ) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).2
  refine hb.trans_lt ?_
  rw [hpow]
  calc
    ε / 2 * (s : ℝ) + K * ((s : ℝ) * Real.sqrt s) =
        (ε / 2 + K * Real.sqrt s) * s := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [herr]) hpos

private theorem angularDynkin_cont_time (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    (y : Fin d → ℝ) :
    Continuous (fun r : ℝ => angularTransition hG r.toNNReal g y) := by
  let arg (r : ℝ) : ℝ≥0 × (Fin d → ℝ) := (r.toNNReal, y)
  have harg : Continuous arg := continuous_real_toNNReal.prodMk continuous_const
  have hj : Continuous (fun p : ℝ≥0 × (Fin d → ℝ) => angularTransition hG p.1 g p.2) :=
    continuous_angularTransition hG hg hC
  have hh : Continuous ((fun p : ℝ≥0 × (Fin d → ℝ) => angularTransition hG p.1 g p.2) ∘ arg) :=
    Continuous.comp hj harg
  exact hh

/-- Integrated semigroup equation for compactly supported twice continuously differentiable tests. -/
theorem angularTransition_eq_add_integral (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (y : Fin d → ℝ) (t : ℝ≥0) :
    angularTransition hG t g y =
      g y + ∫ r in (0 : ℝ)..(t : ℝ), angularTransition hG r.toNNReal (angularGenerator g) y := by
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous (f := g) hc hg.continuous
  obtain ⟨hLc, hLk⟩ := continuous_hasCompactSupport_angularGenerator (g := g) hg hc
  have hex : ∃ L : ℝ, ∀ z, ‖angularGenerator g z‖ ≤ L :=
    HasCompactSupport.exists_bound_of_continuous (f := angularGenerator g) hLk hLc
  obtain ⟨L, hL⟩ := hex
  let f (r : ℝ) := angularTransition hG r.toNNReal g y
  let k (r : ℝ) := angularTransition hG r.toNNReal (angularGenerator g) y
  have hfc : Continuous f := angularDynkin_cont_time hG hg.continuous hC y
  have hkc : Continuous k := angularDynkin_cont_time hG hLc hL y
  have hder (r : ℝ) : HasDerivAt (fun x => g y + ∫ u in (0 : ℝ)..x, k u) (k r) r :=
    (intervalIntegral.integral_hasDerivAt_right (f := k) (hkc.intervalIntegrable _ _)
      hkc.aestronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt).const_add _
  have hf0 : f 0 = g y := by
    obtain ⟨K, -, h⟩ := angularTransition_smallTime hd hG hg hc zero_lt_one
    have h' := h 0 zero_le_one y
    simpa [f, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), abs_nonpos_iff, sub_eq_zero] using h'
  have heq := eq_of_has_deriv_right_eq
    (fun r (hr : r ∈ Ico (0 : ℝ) (t : ℝ)) => angularDynkin_hasDeriv_right hd hG hg hc y hr.1)
    (fun r _ => (hder r).hasDerivWithinAt) hfc.continuousOn
    (fun r _ => (hder r).continuousAt.continuousWithinAt)
    (show f 0 = g y + ∫ u in (0 : ℝ)..0, k u by simpa using hf0)
    (t : ℝ) (right_mem_Icc.mpr t.coe_nonneg)
  simpa only [f, k, Real.toNNReal_coe] using heq


end MatrixChaos
