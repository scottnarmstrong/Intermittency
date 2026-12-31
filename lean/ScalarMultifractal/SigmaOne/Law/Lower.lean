module

public import ScalarMultifractal.Frozen.Defs.qrDrift
public import ScalarMultifractal.SigmaOne.Law.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.SigmaOne.Law.Growth
import ScalarMultifractal.SigmaOne.Law.Moments
import ScalarMultifractal.SigmaOne.Law.Tilting
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The lower bound for the largest singular value (Lemma 9.4)

Source: `sections/09-thin.tex:49, 56`. For `z` with `∑ z_i = 0`, `m = max_i z_i` and
`𝒥(z) = |z - ℓ|² / (2k)`, `P[|Z_t - (2m - 1)| < w] ≥ e^{-(𝒥(z) + η) t}` for large `t`. The tilt is
`φ · λ(t)`, `φ = (z - ℓ)/k`. Three events are negligible for the tilted law: `σ₁(F_t)` too large
(`exists_sum_lintegral_tiltEntry_le` and Chebyshev's inequality at a small power `r`), `λ_j(t)` too
small at an index `j` with `z_j = m`, and `φ · λ(t)` too large. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos Filter Topology
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A negligible half space: Chebyshev's inequality with another tilt `θ`. -/
private theorem setLIntegral_halfspace_le (hd : 2 ≤ d) {H V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : IsSlBrownian P H (1 / 2) (1 / 2))
    (hVm : ∀ t, Measurable (V t)) (hV : ∀ t, V t =ᵐ[P] leftBrownian hH 1 t)
    (hdet : ∀ t ω, (V t ω).det ≠ 0) {φ θ : Fin d → ℝ} {b c : ℝ}
    (hc : logDiagExponent hd θ - b ≤ c) (t : ℝ≥0) {S : Set Ω} (hS : MeasurableSet S)
    (h : ∀ ω ∈ S, φ ⬝ᵥ qrLog (V t ω) (hdet t ω) + b * t ≤ θ ⬝ᵥ qrLog (V t ω) (hdet t ω)) :
    ∫⁻ ω in S, ENNReal.ofReal (Real.exp (φ ⬝ᵥ qrLog (V t ω) (hdet t ω))) ∂P ≤
      ENNReal.ofReal (Real.exp (c * t)) := by
  refine (setLIntegral_exp_le hS h).trans ?_
  rw [lintegral_exp_dotProduct_qrLog hd hH hVm hV hdet t θ, ← ENNReal.ofReal_mul
    (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith [mul_le_mul_of_nonneg_right hc t.coe_nonneg]

/-- The lower bound of Lemma 9.4 (a) at a point `z` of the hyperplane `∑ z_i = 0`. -/
theorem eventually_le_measure_normRate [NeZero d] (hd : 2 ≤ d)
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {z : Fin d → ℝ} (hz : ∑ i, z i = 0) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal (Real.exp (-(((∑ i, (z i - ScalarMultifractal.qrDrift d hd i) ^ 2) /
        (2 * ((d : ℝ) / (((d : ℝ) - 1) * (d + 2)))) + η) * t))) ≤
      P {ω | |normRate t (brownianSL hG t ω) -
        (2 * Finset.univ.sup' Finset.univ_nonempty z - 1)| < w} := by
  obtain ⟨V, hVm, hV, hdet, hFV⟩ := exists_transpose_version hd hG
  have hdet0 (t : ℝ≥0) (ω : Ω) : (V t ω).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hH := hG.transpose hd
  have hk := Rate.rateVar_pos hd
  set k := (d : ℝ) / (((d : ℝ) - 1) * (d + 2)) with hkdef
  set M := Finset.univ.sup' Finset.univ_nonempty z with hM
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  let l := ScalarMultifractal.qrDrift d hd
  let φ : Fin d → ℝ := fun i => (z i - l i) / k
  have hφz (i : Fin d) : l i + k * φ i = z i := by
    simp only [φ]
    field_simp
    ring
  have hφ0 : ∑ i, φ i = 0 := by
    simp only [φ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hz, Rate.sum_qrDrift hd, sub_zero, zero_div]
  set N := φ ⬝ᵥ φ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hJ : (∑ i, (z i - l i) ^ 2) / (2 * k) = k / 2 * N := by
    have h : ∑ i, (z i - l i) ^ 2 = k ^ 2 * N := by
      simp only [hN, dotProduct, Finset.mul_sum, φ]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [h]
    field_simp
  have hpz : φ ⬝ᵥ z = φ ⬝ᵥ l + k * N := by
    simp only [hN, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hφz i]; ring
  have hc (s : ℝ) : logDiagExponent hd (s • φ) = s * (φ ⬝ᵥ l) + k / 2 * (s ^ 2 * N) := by
    have h0 : ∑ i, (s • φ) i = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hφ0, mul_zero]
    simp only [logDiagExponent, h0, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    ring
  have hc1 : logDiagExponent hd φ = φ ⬝ᵥ l + k / 2 * N := by
    have := hc 1
    rwa [one_smul, one_mul, one_pow, one_mul] at this
  set κ := logDiagExponent hd φ with hκ
  let Λ (t : ℝ≥0) (ω : Ω) : ℝ := φ ⬝ᵥ qrLog (V t ω) (hdet0 t ω)
  have hLm (t : ℝ≥0) : Measurable fun ω => qrLog (V t ω) (hdet0 t ω) :=
    measurable_qrLog (hVm t) _
  have hΛm (t : ℝ≥0) : Measurable (Λ t) :=
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp (hLm t)).const_mul _
  have hnm (t : ℝ≥0) : Measurable fun ω => matrixOpNorm (V t ω) :=
    Energy.continuous_energyPair_matrixOpNorm.measurable.comp (hVm t)
  let S₁ (t : ℝ≥0) : Set Ω := {ω | Real.exp ((M + w / 2) * t) ≤ matrixOpNorm (V t ω)}
  let S₂ (t : ℝ≥0) : Set Ω := {ω | qrLog (V t ω) (hdet0 t ω) j ≤ (M - w / 2) * t}
  let S₃ (t : ℝ≥0) : Set Ω := {ω | (φ ⬝ᵥ z + η / 2) * t ≤ Λ t ω}
  have hS₁ (t : ℝ≥0) : MeasurableSet (S₁ t) := measurableSet_le measurable_const (hnm t)
  have hS₂ (t : ℝ≥0) : MeasurableSet (S₂ t) :=
    measurableSet_le ((measurable_pi_apply j).comp (hLm t)) measurable_const
  have hS₃ (t : ℝ≥0) : MeasurableSet (S₃ t) := measurableSet_le measurable_const (hΛm t)
  -- the largest singular value
  obtain ⟨r, hr, hr1, hrw⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ k * r ≤ w / 4 := by
    refine ⟨min 1 (w / 4 / k), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have := (le_div_iff₀ hk).1 (min_le_right 1 (w / 4 / k))
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_sum_lintegral_tiltEntry_le hd hH hVm hV hdet0 hφ0 hr hr1
    (m := M) fun q => (hφz q).trans_le (Finset.le_sup' z (Finset.mem_univ q))
  have hb₁ (t : ℝ≥0) : ∫⁻ ω in S₁ t, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal (C * Real.exp ((κ - r * w / 4) * t)) := by
    have hpt : ∀ ω ∈ S₁ t, ENNReal.ofReal (Real.exp (Λ t ω)) ≤
        ENNReal.ofReal (Real.exp (-(r * ((M + w / 2) * t)))) *
          ∑ p, ∑ q, tiltEntry φ r p q (V t ω) := by
      intro ω hω
      refine le_trans ?_ (mul_le_mul_right (exp_mul_matrixOpNorm_rpow_le φ hr hr1 (hdet0 t ω)) _)
      have h1 : Real.exp (r * ((M + w / 2) * t)) ≤ matrixOpNorm (V t ω) ^ r := by
        rw [mul_comm r, Real.exp_mul]
        exact Real.rpow_le_rpow (Real.exp_pos _).le hω hr.le
      rw [ENNReal.ofReal_rpow_of_nonneg ((Real.exp_pos _).le.trans hω) hr.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.exp (Λ t ω) = Real.exp (-(r * ((M + w / 2) * t))) *
            (Real.exp (Λ t ω) * Real.exp (r * ((M + w / 2) * t))) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
        _ ≤ _ := by gcongr
    refine (setLIntegral_mono' (hS₁ t) hpt).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    have hte (p q : Fin d) : Measurable fun ω => tiltEntry φ r p q (V t ω) :=
      (measurable_tiltEntry φ r p q).comp (hVm t)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun p _ =>
      Finset.measurable_fun_sum _ fun q _ => hte p q,
      Finset.sum_congr rfl fun p _ => lintegral_finsetSum _ fun q _ => hte p q]
    refine (mul_le_mul_right (hC t) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    have h1 : k * r ^ 2 ≤ r * w / 4 := by
      have := mul_le_mul_of_nonneg_left hrw hr.le
      linarith
    linarith [mul_le_mul_of_nonneg_right h1 t.coe_nonneg]
  -- the index of the maximum
  have hb₂ (t : ℝ≥0) : ∫⁻ ω in S₂ t, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal (Real.exp ((κ - w ^ 2 / (8 * k)) * t)) := by
    refine setLIntegral_halfspace_le hd hH hVm hV hdet0 (θ := φ + Pi.single j (-(w / (2 * k))))
      (b := -(w / (2 * k)) * (M - w / 2)) ?_ t (hS₂ t) fun ω hω => ?_
    · have h := logDiagExponent_add_single_le hd hφ0 (-(w / (2 * k))) j
      rw [← hkdef, show ScalarMultifractal.qrDrift d hd j + k * φ j = M
        from (hφz j).trans hj.symm] at h
      refine (sub_le_sub_right h _).trans_eq ?_
      field_simp
      ring
    · have h := mul_le_mul_of_nonneg_left (show _ ≤ _ from hω) (show 0 ≤ w / (2 * k) by positivity)
      rw [add_dotProduct, single_dotProduct]
      linarith
  -- the tilt itself
  set δ := η / (2 * (k * N + 1)) with hδdef
  have hkN : 0 ≤ k * N := by positivity
  have hδ : 0 < δ := by positivity
  have hb₃ (t : ℝ≥0) : ∫⁻ ω in S₃ t, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal (Real.exp ((κ - δ * η / 4) * t)) := by
    refine setLIntegral_halfspace_le hd hH hVm hV hdet0 (θ := (1 + δ) • φ)
      (b := δ * (φ ⬝ᵥ z + η / 2)) ?_ t (hS₃ t) fun ω hω => ?_
    · have h1 : δ * (k * N) ≤ η / 2 := by
        have h2 : δ * (2 * (k * N + 1)) = η := div_mul_cancel₀ _ (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      rw [hc, hc1, hpz]
      linarith
    · have h := mul_le_mul_of_nonneg_left (show _ ≤ _ from hω) hδ.le
      rw [add_smul, one_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linarith
  obtain ⟨δ', hδ', h₁, h₂, h₃⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ r * w / 4 ∧ δ' ≤ w ^ 2 / (8 * k) ∧
      δ' ≤ δ * η / 4 :=
    ⟨min (r * w / 4) (min (w ^ 2 / (8 * k)) (δ * η / 4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hbad (t : ℝ≥0) : ∫⁻ ω in ((S₁ t ∪ S₂ t ∪ S₃ t)ᶜ)ᶜ, ENNReal.ofReal (Real.exp (Λ t ω)) ∂P ≤
      ENNReal.ofReal ((C + 1 + 1) * Real.exp ((κ - δ') * t)) := by
    have hexp {x : ℝ} (hx : δ' ≤ x) : Real.exp ((κ - x) * t) ≤ Real.exp ((κ - δ') * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) t.coe_nonneg)
    rw [compl_compl]
    refine (lintegral_union_le _ _ _).trans ((add_le_add ((lintegral_union_le _ _ _).trans
      (add_le_add (hb₁ t) (hb₂ t))) (hb₃ t)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_mul, add_mul, one_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hexp h₁) hC0) (hexp h₂)) (hexp h₃)
  have hmain := eventually_le_measure_of_tilt (P := P) (Λ := Λ)
    (E := fun t => (S₁ t ∪ S₂ t ∪ S₃ t)ᶜ)
    (κ := κ) (a := φ ⬝ᵥ z + η / 2) (C := C + 1 + 1) (by positivity) hδ' (half_pos hη)
    (fun t => (((hS₁ t).union (hS₂ t)).union (hS₃ t)).compl)
    (fun t => lintegral_exp_dotProduct_qrLog hd hH hVm hV hdet0 t φ)
    (fun t ω hω => (not_le.1 fun h => hω (Or.inr h)).le) (Eventually.of_forall hbad)
  filter_upwards [hmain, eventually_gt_atTop 0] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have hexp : (∑ i, (z i - ScalarMultifractal.qrDrift d hd i) ^ 2) / (2 * k) + η =
      φ ⬝ᵥ z + η / 2 - κ + η / 2 := by
    rw [hJ, hc1, hpz]
    ring
  rw [hexp]
  refine ht.trans (measure_mono_ae ?_)
  filter_upwards [hFV t] with ω hω hE
  have h1 : matrixOpNorm (V t ω) < Real.exp ((M + w / 2) * t) :=
    not_le.1 fun h => hE (Or.inl (Or.inl h))
  have h2 : (M - w / 2) * t < qrLog (V t ω) (hdet0 t ω) j :=
    not_le.1 fun h => hE (Or.inl (Or.inr h))
  obtain ⟨h0, h3⟩ := sup_qrLog_le_log_matrixOpNorm (hdet0 t ω)
  have h4 := (h2.trans_le (Finset.le_sup' (qrLog (V t ω) (hdet0 t ω))
    (Finset.mem_univ j))).trans_le h3
  have h5 := (Real.log_lt_iff_lt_exp h0).2 h1
  change |normRate t (brownianSL hG t ω) - (2 * M - 1)| < w
  rw [hω, normRate_transpose_eq ht0 h0, abs_lt]
  have h6 := (lt_div_iff₀ ht0').2 h4
  have h7 := (div_lt_iff₀ ht0').2 h5
  rw [mul_div_assoc]
  constructor <;> linarith

end ScalarMultifractal.SigmaOne.Law
