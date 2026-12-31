module

public import MatrixChaos.Comparisons.CRVTwoPoint.Laplace
public import MatrixChaos.Comparisons.CRVTwoPoint.Spectral
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Triadic.Mart.Exponential
import Mathlib.MeasureTheory.Integral.Prod

/-! # The normalized matrix exponential

`crvJ M = ∫ exp (w · M w) dσ(w)` and `crvH M = exp(M) / crvJ M` for the uniform measure `σ` on the
sphere. For symmetric `M`, `|crvH M| ≤ C (1 + |M|)^{(d-1)/2}`, and `s^{-(d-1)/2} crvH (M_s)`
converges to a positive multiple of `u uᵀ` when `M_s / s → a u uᵀ` modulo multiples of `Id`. -/

public section

open MeasureTheory Matrix Filter Topology

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- `J(M) = ∫ exp (w · M w) dσ(w)`. -/
@[expose] noncomputable def crvJ (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ w, Real.exp (w ⬝ᵥ M *ᵥ w) ∂crvSphere d

/-- `H(M) = exp(M) / J(M)`. -/
@[expose] noncomputable def crvH (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (crvJ M)⁻¹ • NormedSpace.exp M

/-- The quadratic form is bounded by the Frobenius norm. -/
theorem abs_crvQuad_le (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    |w ⬝ᵥ M *ᵥ w| ≤ frobNorm M * (w ⬝ᵥ w) := by
  have e (x : Fin d → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
  have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine abs_le_of_sq_le_sq (b := frobNorm M * (w ⬝ᵥ w)) ?_ (mul_nonneg (frobNorm_nonneg M) h0)
  have h1 : (w ⬝ᵥ M *ᵥ w) ^ 2 ≤ (w ⬝ᵥ w) * ∑ i, (M *ᵥ w) i ^ 2 := by
    rw [← e w]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (M *ᵥ w)
  have h2 : ∑ i, (M *ᵥ w) i ^ 2 ≤ frobNorm M ^ 2 * (w ⬝ᵥ w) := by
    rw [frobNorm_sq_eq_sum_entries, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← e w]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) w
  calc _ ≤ _ := h1
    _ ≤ (w ⬝ᵥ w) * (frobNorm M ^ 2 * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

theorem continuous_crvQuad :
    Continuous fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
  Continuous.dotProduct continuous_snd (continuous_fst.matrix_mulVec continuous_snd)

theorem integrable_crvJ (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun w => Real.exp (w ⬝ᵥ M *ᵥ w)) (crvSphere d) := by
  refine Integrable.of_bound (Real.continuous_exp.comp
    (continuous_crvQuad.comp (Continuous.prodMk_right M))).aestronglyMeasurable
    (Real.exp (frobNorm M)) ?_
  filter_upwards [ae_crvSphere hd] with w hw
  have h := (le_abs_self _).trans (abs_crvQuad_le M w)
  rw [hw, mul_one] at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 h

theorem crvJ_pos (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) : 0 < crvJ M := by
  exact integral_exp_pos (integrable_crvJ hd M)

theorem measurable_crvH : Measurable (crvH (d := d)) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hJ : Measurable (crvJ (d := d)) := by
    have h : StronglyMeasurable (Function.uncurry fun (M : Matrix (Fin d) (Fin d) ℝ)
        (w : Fin d → ℝ) => Real.exp (w ⬝ᵥ M *ᵥ w)) :=
      (Real.continuous_exp.comp continuous_crvQuad).stronglyMeasurable
    exact h.integral_prod_right.measurable
  exact hJ.inv.smul Triadic.continuous_matrixExp.measurable

private theorem eigen_abs_le {b : Fin d → Fin d → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) (i j k : Fin d) : |b i j * b i k| ≤ 1 := by
  have h (j : Fin d) : |b i j| ≤ 1 := by
    have h1 := crvDot_sq_le (w := b i) (p := Pi.single j 1) (by simp [hb]) (by simp)
    exact abs_le_one_iff_mul_self_le_one.2 (by simpa [sq] using h1)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h j)).trans (h k)

/-- **Polynomial bound** for the entries of `H`. -/
theorem exists_abs_crvH_le (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ M : Matrix (Fin d) (Fin d) ℝ,
    Mᵀ = M → ∀ j k, |crvH M j k| ≤ C * (1 + frobNorm M) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c, hc, hφ⟩ := exists_le_crvPhi hd
  have hρ : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := mod_cast hd
    linarith
  have hd' : (0 : ℝ) < d := mod_cast hd
  refine ⟨d * (2 ^ (((d : ℝ) - 1) / 2) / c), by positivity, fun M hM j k => ?_⟩
  obtain ⟨b, l, i₀, hb, hMb, hl, -, hexp⟩ := exists_crvEigen hd hM
  have hD := frobNorm_nonneg M
  have hp : b i₀ ⬝ᵥ b i₀ = 1 := by simp [hb]
  have hJ : Real.exp (l i₀) * crvPhi d (2 * frobNorm M) ≤ crvJ M := by
    rw [crvPhi_eq hd hp, ← integral_const_mul]
    refine integral_mono_ae ((integrable_crvPhi hd hp _).const_mul _) (integrable_crvJ hd M) ?_
    filter_upwards [ae_crvSphere hd] with w hw
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [crvQuad_ge hM (abs_crvQuad_le M) hp (hMb i₀) hw]
  have hE : |NormedSpace.exp M j k| ≤ d * Real.exp (l i₀) := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (l i₀)) fun i _ => ?_).trans_eq (by simp)
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (eigen_abs_le hb i j k)).trans
      (Real.exp_le_exp.2 (hl i))
  have hφ0 := crvPhi_pos hd (2 * frobNorm M)
  have hφ1 : (crvPhi d (2 * frobNorm M))⁻¹ ≤
      2 ^ (((d : ℝ) - 1) / 2) / c * (1 + frobNorm M) ^ (((d : ℝ) - 1) / 2) := by
    have h1 := hφ (2 * frobNorm M) (by positivity)
    have h2 : (1 + 2 * frobNorm M) ^ (((d : ℝ) - 1) / 2) ≤
        2 ^ (((d : ℝ) - 1) / 2) * (1 + frobNorm M) ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.mul_rpow two_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hρ
    rw [inv_le_iff_one_le_mul₀ hφ0, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hc]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hφ0.le)
  rw [crvH, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (crvJ_pos hd M)]
  calc (crvJ M)⁻¹ * |NormedSpace.exp M j k|
      ≤ (Real.exp (l i₀) * crvPhi d (2 * frobNorm M))⁻¹ * (d * Real.exp (l i₀)) :=
        mul_le_mul (inv_anti₀ (mul_pos (Real.exp_pos _) hφ0) hJ) hE (abs_nonneg _)
          (inv_nonneg.2 (mul_pos (Real.exp_pos _) hφ0).le)
    _ = d * (crvPhi d (2 * frobNorm M))⁻¹ := by
        have := (Real.exp_pos (l i₀)).ne'
        field_simp
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hφ1 hd'.le

/-- The trace of `H(M)` is at least one. -/
theorem one_le_trace_crvH (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) :
    1 ≤ (crvH M).trace := by
  obtain ⟨b, l, i₀, hb, hMb, hl, hMe, hexp⟩ := exists_crvEigen hd hM
  have htr : (NormedSpace.exp M).trace = ∑ i, Real.exp (l i) := by
    simp only [Matrix.trace, diag_apply, hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hb i i
    rw [ite_eq_left rfl] at h
    rw [← Finset.mul_sum]
    exact (congrArg _ h).trans (mul_one _)
  have hJ : crvJ M ≤ Real.exp (l i₀) := by
    have hone : ∫ _ : Fin d → ℝ, Real.exp (l i₀) ∂crvSphere d = Real.exp (l i₀) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hone]
    refine integral_mono_ae (integrable_crvJ hd M) (integrable_const _) ?_
    filter_upwards [ae_crvSphere hd] with w hw
    rw [Real.exp_le_exp]
    simpa only [hw, mul_one] using hMe w
  rw [crvH, trace_smul, smul_eq_mul, htr, ← div_eq_inv_mul, one_le_div (crvJ_pos hd M)]
  exact hJ.trans (Finset.single_le_sum (f := fun i => Real.exp (l i))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀))

/-- Two-sided bounds for `J(M)` and for the entries of `exp(M)` when `M` is close to
`A u uᵀ + t Id`: they are governed by one number `m`, the largest eigenvalue of `M`. -/
private theorem crvH_near (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M)
    {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) {A t η : ℝ} (hA : 0 < A)
    (hE : ∀ w : Fin d → ℝ, |w ⬝ᵥ M *ᵥ w - A * (w ⬝ᵥ u) ^ 2 - t * (w ⬝ᵥ w)| ≤ η * (w ⬝ᵥ w)) :
    ∃ m : ℝ, crvPhi d (A + 4 * η) ≤ Real.exp (-m) * crvJ M ∧
      Real.exp (-m) * crvJ M ≤ crvPhi d (A - 4 * η) ∧
      ∀ j k, |Real.exp (-m) * NormedSpace.exp M j k - u j * u k| ≤
        √(4 * (η / A)) + d * Real.exp (-(A - 4 * η)) := by
  obtain ⟨b, l, i₀, hb, hMb, -, hMe, hexp⟩ := exists_crvEigen hd hM
  have hp : b i₀ ⬝ᵥ b i₀ = 1 := by simp [hb]
  have hmax : u ⬝ᵥ M *ᵥ u ≤ l i₀ := by simpa only [hu, mul_one] using hMe u
  have hnear {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :=
    abs_le.1 (crvQuad_near hM hu hA hE hp (hMb i₀) hmax hw)
  refine ⟨l i₀, ?_, ?_, fun j k => ?_⟩
  · rw [crvPhi_eq hd hp, crvJ, ← integral_const_mul]
    refine integral_mono_ae (integrable_crvPhi hd hp _) ((integrable_crvJ hd M).const_mul _) ?_
    filter_upwards [ae_crvSphere hd] with w hw
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(hnear hw).2]
  · rw [crvPhi_eq hd hp, crvJ, ← integral_const_mul]
    refine integral_mono_ae ((integrable_crvJ hd M).const_mul _) (integrable_crvPhi hd hp _) ?_
    filter_upwards [ae_crvSphere hd] with w hw
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(hnear hw).1]
  · have h1 : |b i₀ j * b i₀ k - u j * u k| ≤ √(4 * (η / A)) := by
      refine Real.abs_le_sqrt ?_
      have h2 : ∑ j, ∑ k, (b i₀ j * b i₀ k - u j * u k) ^ 2 = 2 * (1 - (b i₀ ⬝ᵥ u) ^ 2) := by
        have e (j k : Fin d) : (b i₀ j * b i₀ k - u j * u k) ^ 2 =
            (b i₀ j * b i₀ j) * (b i₀ k * b i₀ k) - 2 * ((b i₀ j * u j) * (b i₀ k * u k)) +
              (u j * u j) * (u k * u k) := by ring
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        change (b i₀ ⬝ᵥ b i₀) * (b i₀ ⬝ᵥ b i₀) - 2 * ((b i₀ ⬝ᵥ u) * (b i₀ ⬝ᵥ u)) +
          (u ⬝ᵥ u) * (u ⬝ᵥ u) = _
        rw [hp, hu]
        ring
      have h3 : (b i₀ j * b i₀ k - u j * u k) ^ 2 ≤ 2 * (1 - (b i₀ ⬝ᵥ u) ^ 2) := by
        rw [← h2]
        exact (Finset.single_le_sum (f := fun k => (b i₀ j * b i₀ k - u j * u k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun j => ∑ k, (b i₀ j * b i₀ k - u j * u k) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have h4 := (crvQuad_top hu hA hE hp (hMb i₀) hmax).1
      have h5 : 1 - (b i₀ ⬝ᵥ u) ^ 2 ≤ 2 * η / A := (le_div_iff₀' hA).2 h4
      calc _ ≤ _ := h3
        _ ≤ 2 * (2 * η / A) := by linarith
        _ = _ := by ring
    have h2 : |Real.exp (-l i₀) * NormedSpace.exp M j k - b i₀ j * b i₀ k| ≤
        d * Real.exp (-(A - 4 * η)) := by
      have h3 : Real.exp (-l i₀) * NormedSpace.exp M j k - b i₀ j * b i₀ k =
          ∑ i ∈ Finset.univ.erase i₀, Real.exp (l i - l i₀) * (b i j * b i k) := by
        rw [hexp, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [h3]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (Real.exp (-(A - 4 * η))) fun i hi => ?_).trans ?_)
      · rw [abs_mul, Real.abs_exp]
        refine (mul_le_of_le_one_right (Real.exp_pos _).le (eigen_abs_le hb i j k)).trans
          (Real.exp_le_exp.2 ?_)
        have h4 : b i ⬝ᵥ b i = 1 := by simp [hb]
        have h5 : b i ⬝ᵥ b i₀ = 0 := by simp [hb, Finset.ne_of_mem_erase hi]
        have h6 := (hnear h4).1
        rw [hMb, dotProduct_smul, h4, h5, smul_eq_mul] at h6
        linarith
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    calc _ = |(Real.exp (-l i₀) * NormedSpace.exp M j k - b i₀ j * b i₀ k) +
          (b i₀ j * b i₀ k - u j * u k)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

/-- **Limit of `H`**: there is `κ' > 0`, depending only on `d` and `a`, with
`s^{-(d-1)/2} H(M_s) → κ' u uᵀ` whenever `M_s = s a u uᵀ + t_s Id + o(s)`, for unit vectors `u`. -/
theorem exists_tendsto_crvH (hd : 0 < d) {a : ℝ} (ha : 0 < a) : ∃ κ' : ℝ, 0 < κ' ∧
    ∀ (M : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (t η : ℝ → ℝ), u ⬝ᵥ u = 1 →
      (∀ᶠ s in atTop, (M s)ᵀ = M s ∧ ∀ w : Fin d → ℝ,
        |w ⬝ᵥ M s *ᵥ w - s * a * (w ⬝ᵥ u) ^ 2 - t s * (w ⬝ᵥ w)| ≤ η s * (w ⬝ᵥ w)) →
      Tendsto (fun s => η s / s) atTop (𝓝 0) →
      ∀ j k, Tendsto (fun s => (s ^ (((d : ℝ) - 1) / 2))⁻¹ * crvH (M s) j k) atTop
        (𝓝 (κ' * (u j * u k))) := by
  obtain ⟨κ, hκ, hlim⟩ := exists_tendsto_crvPhi hd
  set ρ : ℝ := ((d : ℝ) - 1) / 2 with hρ
  have haρ := Real.rpow_pos_of_pos ha (-ρ)
  refine ⟨(κ * a ^ (-ρ))⁻¹, by positivity, fun M u t η hu hM hη j k => ?_⟩
  have hex (s : ℝ) : ∃ m : ℝ, (0 < s ∧ (M s)ᵀ = M s ∧ ∀ w : Fin d → ℝ,
        |w ⬝ᵥ M s *ᵥ w - s * a * (w ⬝ᵥ u) ^ 2 - t s * (w ⬝ᵥ w)| ≤ η s * (w ⬝ᵥ w)) →
      crvPhi d (s * a + 4 * η s) ≤ Real.exp (-m) * crvJ (M s) ∧
      Real.exp (-m) * crvJ (M s) ≤ crvPhi d (s * a - 4 * η s) ∧
      |Real.exp (-m) * NormedSpace.exp (M s) j k - u j * u k| ≤
        √(4 * (η s / (s * a))) + d * Real.exp (-(s * a - 4 * η s)) := by
    by_cases h : 0 < s ∧ (M s)ᵀ = M s ∧ ∀ w : Fin d → ℝ,
        |w ⬝ᵥ M s *ᵥ w - s * a * (w ⬝ᵥ u) ^ 2 - t s * (w ⬝ᵥ w)| ≤ η s * (w ⬝ᵥ w)
    · obtain ⟨m, h1, h2, h3⟩ := crvH_near hd h.2.1 hu (mul_pos h.1 ha) h.2.2
      exact ⟨m, fun _ => ⟨h1, h2, h3 j k⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hex
  have hev := (eventually_gt_atTop (0 : ℝ)).and hM
  -- the arguments of `φ`
  have hφ (c : ℝ) : Tendsto (fun s => s ^ ρ * crvPhi d (s * a + c * η s)) atTop
      (𝓝 (κ * a ^ (-ρ))) ∧ Tendsto (fun s => s * a + c * η s) atTop atTop := by
    have h1 : Tendsto (fun s => a + c * (η s / s)) atTop (𝓝 a) := by
      simpa using (hη.const_mul c).const_add a
    have h2 : Tendsto (fun s : ℝ => s * (a + c * (η s / s))) atTop atTop :=
      tendsto_id.atTop_mul_pos ha h1
    have h3 : ∀ᶠ s : ℝ in atTop, s * (a + c * (η s / s)) = s * a + c * η s := by
      filter_upwards [eventually_ne_atTop 0] with s hs
      field_simp
    refine ⟨?_, h2.congr' h3⟩
    have h4 := (hlim.comp h2).mul (h1.rpow_const (p := -ρ) (Or.inl ha.ne'))
    refine h4.congr' ?_
    filter_upwards [h3, eventually_gt_atTop 0, h1.eventually (lt_mem_nhds ha)] with s hs hs0 hs1
    have h5 : (a + c * (η s / s)) ^ ρ * (a + c * (η s / s)) ^ (-ρ) = 1 := by
      rw [← Real.rpow_add hs1, add_neg_cancel, Real.rpow_zero]
    simp only [Function.comp_apply]
    rw [Real.mul_rpow hs0.le hs1.le, ← hs]
    linear_combination (s ^ ρ * crvPhi d (s * (a + c * (η s / s)))) * h5
  have hJ : Tendsto (fun s => s ^ ρ * (Real.exp (-m s) * crvJ (M s))) atTop
      (𝓝 (κ * a ^ (-ρ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hφ 4).1 (hφ (-4)).1 ?_ ?_
    · filter_upwards [hev] with s hs
      exact mul_le_mul_of_nonneg_left (hm s hs).1 (Real.rpow_nonneg hs.1.le _)
    · filter_upwards [hev] with s hs
      refine mul_le_mul_of_nonneg_left ((hm s hs).2.1.trans_eq ?_) (Real.rpow_nonneg hs.1.le _)
      rw [neg_mul, sub_eq_add_neg]
  have hE : Tendsto (fun s => Real.exp (-m s) * NormedSpace.exp (M s) j k) atTop
      (𝓝 (u j * u k)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun s =>
      norm_nonneg _) (hev.mono fun s hs => (hm s hs).2.2) ?_)
    have h1 : Tendsto (fun s => √(4 * (η s / (s * a)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s => 4 * (η s / (s * a))) atTop (𝓝 0) := by
        have h3 := (hη.div_const a).const_mul 4
        simp only [zero_div, mul_zero, div_div] at h3
        exact h3
      simpa using h2.sqrt
    have h2 : Tendsto (fun s => d * Real.exp (-(s * a - 4 * η s))) atTop (𝓝 0) := by
      have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hφ (-4)).2).const_mul (d : ℝ)
      rw [mul_zero] at h3
      refine h3.congr fun s => ?_
      simp only [Function.comp_apply, neg_mul, sub_eq_add_neg]
    simpa using h1.add h2
  have h := (hJ.inv₀ (by positivity)).mul hE
  refine h.congr fun s => ?_
  rw [crvH, Matrix.smul_apply, smul_eq_mul, mul_inv, mul_inv]
  have := (Real.exp_pos (-m s)).ne'
  field_simp

end MatrixChaos.Comparisons
