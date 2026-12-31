module

public import MatrixChaos.Composition.BackInv.Telescope
public import MatrixChaos.Composition.Backward.SplitMoments
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.BackInv.Step.Fixed2

/-! # The partial backward composition `Z_{j+1}`

`Z_{j+1} = Ψ̃_{j+1} ∘ ⋯ ∘ Ψ̃_{N-1}` is the backward Euler composition of the subinterval
`[t_{j+1}, t]` of the `N`-grid (the same grid). Hence it is `𝓕_{t_{j+1}, t}`-measurable and has the
uniform position moments of the backward schemes.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s t : ℝ≥0}

private theorem grid_shift (hst : s ≤ t) {N j : ℕ} (hjN : j < N) (x : ℝ≥0) :
    s + (j + x) * (t - s) / N =
      (s + j * (t - s) / N) + x * (t - (s + j * (t - s) / N)) / ((N - j : ℕ) : ℝ≥0) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk : ((N - j : ℕ) : ℝ) = N - j := by rw [Nat.cast_sub hjN.le]
  have hj : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
  have hle : s + j * (t - s) / N ≤ t := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hst]
    rw [← sub_nonneg]
    have : (t : ℝ) - (s + j * (t - s) / N) = (t - s) * ((N - j) / N) := by field_simp; ring
    rw [this]
    exact mul_nonneg (sub_nonneg.2 hst) (div_nonneg (sub_nonneg.2 hj) (Nat.cast_nonneg _))
  apply NNReal.eq
  have hkpos : (0 : ℝ) < N - j := sub_pos.2 (by exact_mod_cast hjN)
  have hkc : (((N - j : ℕ) : ℝ≥0) : ℝ) = N - j := by rw [NNReal.coe_natCast, hk]
  have hc : (((t - (s + j * (t - s) / N)) : ℝ≥0) : ℝ) = t - (s + j * (t - s) / N) := by
    rw [NNReal.coe_sub hle]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_sub hst]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hst, hc, hkc]
  field_simp
  ring

omit [MeasurableSpace Ω] in
/-- The partial backward composition from index `j` to the end is the backward Euler composition
of the subinterval `[t_j, t]` of the `N`-grid. -/
theorem eulerBwdFrom_eq_compEulerBack (hst : s ≤ t) {N j : ℕ} (hjN : j < N) (ω : Ω) :
    eulerBwdFrom W g s t N ω j (N - j) =
      compEulerBack W g (s + j * (t - s) / N) t (N - j) ω := by
  rw [compEulerBack_eq_eulerBwdFrom]
  have hstep (i : ℕ) : eulerBwdStep W g s t N (j + i) ω =
      eulerBwdStep W g (s + j * (t - s) / N) t (N - j) i ω := by
    have h1 := grid_shift hst hjN (i : ℝ≥0)
    have h2 := grid_shift hst hjN ((i : ℝ≥0) + 1)
    rw [← add_assoc] at h2
    funext y
    simp only [eulerBwdStep, Nat.cast_add]
    rw [h1, h2]
  have key : ∀ m i : ℕ, eulerBwdFrom W g s t N ω (j + i) m =
      eulerBwdFrom W g (s + j * (t - s) / N) t (N - j) ω i m := by
    intro m
    induction m with
    | zero => intro i; rfl
    | succ m ih =>
      intro i
      simp only [eulerBwdFrom]
      have := ih (i + 1)
      rw [← add_assoc] at this
      rw [this, hstep i]
  simpa using key (N - j) 0

omit [MeasurableSpace Ω] in
private theorem eulerBwdFrom_succ_eq (hst : s ≤ t) {N j : ℕ} (hjN : j < N) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) (hk : N - (j + 1) ≠ 0) :
    eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y =
      compEulerBack W g (s + (j + 1) * (t - s) / N) t (N - (j + 1)) ω y := by
  have := congrFun (eulerBwdFrom_eq_compEulerBack (W := W) (g := g) hst (N := N) (j := j + 1)
    (by omega) ω) y
  push_cast at this
  exact this

/-- `Z_{j+1}` is measurable for the noise on `[t_{j+1}, t]`. -/
theorem measurable_eulerBwdFrom_succ (hW : IsCompNoise P W Q) (hst : s ≤ t) {N j : ℕ} (hjN : j < N)
    (y : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W (s + (j + 1) * (t - s) / N) t]
      (fun ω => eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y) := by
  by_cases hk : N - (j + 1) = 0
  · simp only [hk, eulerBwdFrom, id_eq]
    exact measurable_const
  · simp only [eulerBwdFrom_succ_eq hst hjN _ y hk]
    exact (backFlow_measurable_euler hW (euler_step_times hst (Nat.zero_lt_of_lt hjN) hjN).2.1
      (N := N - (j + 1)) (by omega) y).1

/-- **Position moments of the backward Euler schemes** on `[s', t]`, `s' ≤ t`, uniform in `s'`
and in the grid. -/
theorem exists_lintegral_compEulerBack_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g) (t : ℝ≥0)
    {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s' : ℝ≥0}, s' ≤ t → ∀ N : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖compEulerBack W g s' t N ω y‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ q)) := by
  obtain ⟨C, -, hC⟩ := backFlow_euler_moments hd hQ hW hg t hq
  refine ⟨2 ^ (q - 1) * (1 + C * (t : ℝ) ^ ((q : ℝ) / 2)), by positivity, fun {s'} hle N y => ?_⟩
  have hyq : ∫⁻ _ : Ω, ‖y‖ₑ ^ q ∂P = ENNReal.ofReal (‖y‖ ^ q) := by
    simp [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg y)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : compEulerBack W g s' t 0 = fun _ y => y := rfl
    simp only [h0, hyq]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ C * (t : ℝ) ^ ((q : ℝ) / 2) := by positivity
    have h2 : (1 : ℝ) ≤ 2 ^ (q - 1) := one_le_pow₀ (by norm_num)
    have hA : 1 ≤ 2 ^ (q - 1) * (1 + C * (t : ℝ) ^ ((q : ℝ) / 2)) := by nlinarith
    calc ‖y‖ ^ q ≤ 1 * (1 + ‖y‖ ^ q) := by linarith
      _ ≤ _ := by gcongr
  · have h1 := (hC hle le_rfl hN y y).1
    have hed : edist s' t ^ ((q : ℝ) / 2) ≤ ENNReal.ofReal ((t : ℝ) ^ ((q : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      gcongr
      rw [edist_dist, NNReal.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hle)), neg_sub]
      have : (0 : ℝ) ≤ s' := NNReal.coe_nonneg _
      linarith
    have hsum := backFlow_lintegral_add_pow_le (P := P) (f := fun _ : Ω => y)
      (k := fun ω => compEulerBack W g s' t N ω y - y) (by omega : 1 ≤ q) (by fun_prop)
    simp only [add_sub_cancel] at hsum
    refine hsum.trans ?_
    rw [hyq]
    have hb : ∫⁻ ω, ‖compEulerBack W g s' t N ω y - y‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (C * (t : ℝ) ^ ((q : ℝ) / 2)) :=
      calc _ ≤ _ := h1
        _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((t : ℝ) ^ ((q : ℝ) / 2)) := mul_le_mul_right hed _
        _ = _ := by rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    calc _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (ENNReal.ofReal (‖y‖ ^ q) +
          ENNReal.ofReal (C * (t : ℝ) ^ ((q : ℝ) / 2))) := by gcongr
      _ = ENNReal.ofReal (2 ^ (q - 1) * (‖y‖ ^ q + C * (t : ℝ) ^ ((q : ℝ) / 2))) := by
          rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ (q - 1)) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num)]
          simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (0 : ℝ) ≤ C * (t : ℝ) ^ ((q : ℝ) / 2) := by positivity
          have : (0 : ℝ) ≤ ‖y‖ ^ q := by positivity
          have h2 : (0 : ℝ) ≤ 2 ^ (q - 1) := by positivity
          nlinarith [mul_nonneg h2 ‹0 ≤ C * (t : ℝ) ^ ((q : ℝ) / 2)›,
            mul_nonneg h2 (mul_nonneg ‹0 ≤ C * (t : ℝ) ^ ((q : ℝ) / 2)› ‹0 ≤ ‖y‖ ^ q›)]

/-- **Position moments of `Z_{j+1}`**, uniform in the grid. -/
theorem exists_lintegral_eulerBwdFrom_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s ≤ t)
    {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N j : ℕ}, 0 < N → j < N → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y‖ₑ ^ q ∂P ≤
        ENNReal.ofReal (C * (1 + ‖y‖ ^ q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_compEulerBack_le hd hQ hW hg t hq
  refine ⟨C, hC0, fun {N j} hN hjN y => ?_⟩
  by_cases hk : N - (j + 1) = 0
  · have h0 := hC (s' := t) le_rfl 0 y
    simpa only [hk, eulerBwdFrom, id_eq, show compEulerBack W g t t 0 = fun _ y => y from rfl]
      using h0
  · simp only [eulerBwdFrom_succ_eq hst hjN _ y hk]
    exact hC (euler_step_times hst hN hjN).2.1 _ y

end MatrixChaos
