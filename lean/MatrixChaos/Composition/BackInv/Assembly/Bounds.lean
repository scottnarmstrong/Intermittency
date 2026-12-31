module

public import MatrixChaos.Composition.BackInv.Assembly.Cond
public import MatrixChaos.Composition.BackInv.Assembly.Step
import MatrixChaos.Composition.Backward.Freezing

/-! # Per-step bounds for the telescoping sum

For `j < N` write `Z = Z_{j+1}(y)`, `Φ = Φ_{j+1}`, `e = e_j(Z)`, `𝒢 = 𝓕_{t_{j+1}, t}`,
`m = E[e | 𝒢]`, `D = DΦ(Z)`, `ξ = e - m`, `δ = (t - s)/N`. Then
`Φ(Z + e) - Φ(Z) = R + D ξ + D m` with `R` the Taylor remainder, and, uniformly in `N`, `j`, `y`,
`E‖R‖ ≲ δ²`, `E‖D m‖ ≲ δ^{3/2}`, `E‖D ξ‖² ≲ δ²` (each times `1 + ‖y‖^q`, `q = 4(d+3)`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ}
  {s t : ℝ≥0}

/-- `Z_{j+1}(y)`. -/
noncomputable abbrev bkZ (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N j : ℕ) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y

/-- The one-step error `e_j(Z_{j+1}(y))`. -/
noncomputable abbrev bkE (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N j : ℕ) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  backInvStep W g s t N j ω (bkZ W g s t N j y ω)

/-- The derivative `DΦ_{j+1}(Z_{j+1}(y))`. -/
noncomputable abbrev bkD (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N j : ℕ) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))) (bkZ W g s t N j y ω)

/-- The Taylor remainder `Φ(Z + e) - Φ(Z) - DΦ(Z) e`. -/
noncomputable abbrev bkR (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N j : ℕ) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))
      (bkZ W g s t N j y ω + bkE W g s t N j y ω) -
    eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1)) (bkZ W g s t N j y ω) -
    bkD W g s t N j y ω (bkE W g s t N j y ω)

private theorem lintegral_enorm_pow_le_of_cond [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) {X : Ω → EuclideanSpace ℝ (Fin d)} {p : ℕ} {c : ℝ}
    (hi : Integrable (fun ω => ‖X ω‖ ^ p) P)
    (hc : P[fun ω => ‖X ω‖ ^ p | 𝒢] ≤ᵐ[P] fun _ => c) :
    ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal c := by
  have h := integral_le_of_condExp_le h𝒢 hc
  calc ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ p) ∂P :=
        lintegral_congr fun ω => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ p ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

private theorem arith_R {CT c K0 Y a δ : ℝ} (hCT : 0 ≤ CT) (hc : 0 ≤ c) (hY : 0 ≤ Y) (ha1 : 1 ≤ a) :
    CT * (1 + (K0 * a + Y)) * (c * δ ^ 2) ≤ CT * c * (1 + (K0 + Y)) * a * δ ^ 2 := by
  have h : 1 + (K0 * a + Y) ≤ (1 + (K0 + Y)) * a := by nlinarith
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hCT hc)
  nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_right this (sq_nonneg δ)]

private theorem lintegral_clm_apply_sub_le [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {D : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {e m : Ω → EuclideanSpace ℝ (Fin d)} (hD : StronglyMeasurable[𝒢] D) {cD c2 c3 : ℝ}
    (hc2 : 0 ≤ c2)
    (hDl : ∫⁻ ω, ‖D ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal cD)
    (hei : Integrable (fun ω => ‖e ω‖ ^ 2) P) (hec : P[fun ω => ‖e ω‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ => c2)
    (hm : ∀ᵐ ω ∂P, ‖m ω‖ ≤ c3) :
    ∫⁻ ω, ‖D ω (e ω - m ω)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (2 * (c2 + c3 ^ 2) * cD) := by
  set H : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (‖D ω‖ ^ 2) with hH
  have hD1 : Measurable[𝒢] fun ω => ‖D ω‖ := hD.norm.measurable
  have hD2 : Measurable[𝒢] fun ω => ‖D ω‖ ^ 2 := hD1.pow_const 2
  have hHm : Measurable[𝒢] H := ENNReal.measurable_ofReal.comp hD2
  have hHl : ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal cD := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hDl
    show ENNReal.ofReal (‖D ω‖ ^ 2) = ‖D ω‖ₑ ^ 2
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpt : ∀ᵐ ω ∂P, ‖D ω (e ω - m ω)‖ₑ ^ 2 ≤
      2 * (H ω * ENNReal.ofReal (‖e ω‖ ^ 2)) + 2 * (H ω * ENNReal.ofReal (c3 ^ 2)) := by
    filter_upwards [hm] with ω hω
    have h1 : ‖D ω (e ω - m ω)‖ ≤ ‖D ω‖ * (‖e ω‖ + c3) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by gcongr)) (norm_nonneg _))
    have h2 : ‖D ω (e ω - m ω)‖ ^ 2 ≤ 2 * (‖D ω‖ ^ 2 * ‖e ω‖ ^ 2) + 2 * (‖D ω‖ ^ 2 * c3 ^ 2) := by
      calc _ ≤ (‖D ω‖ * (‖e ω‖ + c3)) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖e ω‖ - c3), sq_nonneg ‖D ω‖,
            mul_nonneg (sq_nonneg ‖D ω‖) (sq_nonneg (‖e ω‖ - c3))]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp [hH]
  have hmeas : AEMeasurable (fun ω => H ω * ENNReal.ofReal (‖e ω‖ ^ 2)) P :=
    (hHm.mono h𝒢 le_rfl).aemeasurable.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      hei.aestronglyMeasurable.aemeasurable)
  calc ∫⁻ ω, ‖D ω (e ω - m ω)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (2 * (H ω * ENNReal.ofReal (‖e ω‖ ^ 2)) + 2 * (H ω * ENNReal.ofReal (c3 ^ 2))) ∂P :=
        lintegral_mono_ae hpt
    _ = 2 * ∫⁻ ω, H ω * ENNReal.ofReal (‖e ω‖ ^ 2) ∂P + 2 * ((∫⁻ ω, H ω ∂P) * ENNReal.ofReal (c3 ^ 2)) := by
        rw [lintegral_add_left' (hmeas.const_mul 2), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal c2 * ∫⁻ ω, H ω ∂P) + 2 * ((∫⁻ ω, H ω ∂P) * ENNReal.ofReal (c3 ^ 2)) := by
        gcongr
        exact lintegral_mul_ofReal_le_of_condExp_le h𝒢 hHm (fun ω => by positivity) hei hec
    _ ≤ ENNReal.ofReal (2 * (c2 + c3 ^ 2) * cD) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add hc2 (by positivity)]
        have : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by simp
        rw [this, mul_comm (∫⁻ ω, H ω ∂P)]
        calc _ ≤ 2 * (ENNReal.ofReal c2 * ENNReal.ofReal cD) +
              2 * (ENNReal.ofReal (c3 ^ 2) * ENNReal.ofReal cD) := by gcongr
          _ = _ := by ring

private theorem arith_xi {C2 C3 CD K0 T δ a : ℝ} (hC2 : 0 ≤ C2) (hCD : 0 ≤ CD) (hK0 : 0 ≤ K0)
    (hδ : 0 ≤ δ) (hδT : δ ≤ T) (ha1 : 1 ≤ a) :
    2 * (C2 * δ ^ 2 + C3 ^ 2 * δ ^ 3) * (CD * (1 + K0 * a)) ≤
      2 * (C2 + C3 ^ 2 * T) * CD * (1 + K0) * a * δ ^ 2 := by
  have h1 : 2 * (C2 * δ ^ 2 + C3 ^ 2 * δ ^ 3) ≤ 2 * (C2 + C3 ^ 2 * T) * δ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg C3) (mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδT))]
  have h2 : CD * (1 + K0 * a) ≤ CD * (1 + K0) * a := by nlinarith [mul_nonneg hCD hK0]
  have hT : 0 ≤ T := hδ.trans hδT
  calc _ ≤ (2 * (C2 + C3 ^ 2 * T) * δ ^ 2) * (CD * (1 + K0) * a) :=
        mul_le_mul h1 h2 (by have : 0 ≤ a := by linarith
                             positivity) (by positivity)
    _ = _ := by ring

/-- **Per-step bounds**, uniform in `N`, `j` and `y`. -/
theorem exists_step_bounds [IsProbabilityMeasure P] (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (y : EuclideanSpace ℝ (Fin d)), 0 < N → j < N →
      StronglyMeasurable[compSigma P W (s + (j + 1) * (t - s) / N) t] (bkD W g s t N j y) ∧
      StronglyMeasurable[compSigma P W (s + j * (t - s) / N) t]
        (fun ω => bkE W g s t N j y ω -
          (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω) ∧
      Integrable (bkE W g s t N j y) P ∧
      P[fun ω => bkE W g s t N j y ω -
          (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω |
        compSigma P W (s + (j + 1) * (t - s) / N) t] =ᵐ[P] 0 ∧
      (Integrable (fun ω => ‖bkR W g s t N j y ω‖) P ∧
        ∫ ω, ‖bkR W g s t N j y ω‖ ∂P ≤
          C * (1 + ‖y‖ ^ (4 * (d + 3))) * (((t - s : ℝ≥0) : ℝ) / N) ^ 2) ∧
      (Integrable (fun ω => ‖bkD W g s t N j y ω
          ((P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)‖) P ∧
        ∫ ω, ‖bkD W g s t N j y ω
          ((P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)‖ ∂P ≤
          C * (1 + ‖y‖ ^ (4 * (d + 3))) * (((t - s : ℝ≥0) : ℝ) / N) ^ ((3 : ℝ) / 2)) ∧
      (MemLp (fun ω => bkD W g s t N j y ω (bkE W g s t N j y ω -
          (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)) 2 P ∧
        ∫ ω, ‖bkD W g s t N j y ω (bkE W g s t N j y ω -
          (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)‖ ^ 2 ∂P ≤
          C * (1 + ‖y‖ ^ (4 * (d + 3))) * (((t - s : ℝ≥0) : ℝ) / N) ^ 2) := by
  obtain ⟨B, hB⟩ := backInv_exists_sqrt_bound hg 0 t
  have hB' : ∀ u, u ≤ t → Real.sqrt (g u) ≤ B := fun u hu =>
    (le_abs_self _).trans (hB u ⟨zero_le, hu⟩)
  obtain ⟨K0, hK0, hZ⟩ := exists_lintegral_eulerBwdFrom_le hd hQ hW hg hst.le
    (q := 4 * (d + 3)) (by omega)
  obtain ⟨Cq, hCq0, hCq⟩ := hW.exists_condExp_norm_backInvStep_rpow_le hd hQ hg hst.le
    (p := 4 * (d + 3)) (by omega)
  obtain ⟨C4, hC40, hC4⟩ := hW.exists_condExp_norm_backInvStep_rpow_le hd hQ hg hst.le (p := 4)
    (by omega)
  obtain ⟨C2, hC20, hC2⟩ := hW.exists_condExp_norm_backInvStep_rpow_le hd hQ hg hst.le (p := 2)
    (by omega)
  obtain ⟨C3, hC30, hC3⟩ := hW.exists_norm_condExp_backInvStep_le hd hQ hg hst.le
  obtain ⟨CD, hCD0, hCD⟩ := hW.lintegral_sup_fderiv_eulerFwdFrom_randomBall_le hd hQ t B 2
  obtain ⟨CT, hCT0, hCT⟩ := hW.integral_norm_eulerFwdFrom_taylor_remainder_le hd hQ t B
  set T : ℝ := ((t - s : ℝ≥0) : ℝ) with hT
  set q := 4 * (d + 3) with hq
  have hc4 : ((C4 + 1) ^ ((1 : ℝ) / 4)) ^ 4 = C4 + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨CT * (C4 + 1) ^ ((1 : ℝ) / 2) * (1 + (K0 + Cq * T ^ q)) + C3 * (1 + CD * (1 + K0)) +
    2 * (C2 + C3 ^ 2 * T) * CD * (1 + K0), by positivity, ?_⟩
  intro N j y hN hj
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hTpos : 0 < T := by simpa [hT] using tsub_pos_of_lt hst
  set δ : ℝ := T / N with hδdef
  have hδpos : 0 < δ := div_pos hTpos hNpos
  have hδT : δ ≤ T := div_le_self hTpos.le (by exact_mod_cast hN)
  obtain ⟨hab, hbt, -⟩ := euler_step_times hst.le hN hj
  set a : ℝ := 1 + ‖y‖ ^ q with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [pow_nonneg (norm_nonneg y) q]
  have h𝒢 : compSigma P W (s + (j + 1) * (t - s) / N) t ≤ mΩ := backFlow_compSigma_le hW _ _
  have hZm := measurable_eulerBwdFrom_succ (g := g) hW hst.le hj y
  have hZm' : Measurable (bkZ W g s t N j y) := hZm.mono h𝒢 le_rfl
  have hEm : Measurable[compSigma P W (s + j * (t - s) / N) t] (bkE W g s t N j y) :=
    measurable_backInvStep_comp hW hab hbt (hZm.mono (compSigma_anti_left hab) le_rfl)
  have hEm' : Measurable (bkE W g s t N j y) :=
    hEm.mono (backFlow_compSigma_le hW _ _) le_rfl
  obtain ⟨hEq_i, hEq_c⟩ := hCq _ N j hN hj le_rfl hZm
  obtain ⟨hE4_i, hE4_c⟩ := hC4 _ N j hN hj le_rfl hZm
  obtain ⟨hE2_i, hE2_c⟩ := hC2 _ N j hN hj le_rfl hZm
  obtain ⟨hE1_i, hE1_c⟩ := hC3 _ N j hN hj le_rfl hZm
  have hEq_l := lintegral_enorm_pow_le_of_cond h𝒢 hEq_i hEq_c
  have hE4_l := lintegral_enorm_pow_le_of_cond h𝒢 hE4_i hE4_c
  -- the Taylor remainder
  have hK : 0 ≤ K0 * a + Cq * T ^ q := by positivity
  have hε : 0 < (C4 + 1) ^ ((1 : ℝ) / 4) * δ := by positivity
  have hKZ : ∫⁻ ω, ‖bkZ W g s t N j y ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (K0 * a + Cq * T ^ q) :=
    (hZ hN hj y).trans (ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hTpos.le q]))
  have hKe : ∫⁻ ω, ‖bkE W g s t N j y ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (K0 * a + Cq * T ^ q) :=
    hEq_l.trans (ENNReal.ofReal_le_ofReal (by
      have : δ ^ q ≤ T ^ q := pow_le_pow_left₀ hδpos.le hδT q
      nlinarith [mul_nonneg hCq0 (sub_nonneg.2 this), mul_nonneg hK0 (sub_nonneg.2 ha1)]))
  have hKε : ∫⁻ ω, ‖bkE W g s t N j y ω‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (((C4 + 1) ^ ((1 : ℝ) / 4) * δ) ^ 4) :=
    hE4_l.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_pow, hc4]; nlinarith [pow_nonneg hδpos.le 4]))
  obtain ⟨hR_i, hR_b⟩ := hCT g hB' s t hst.le le_rfl N (j + 1) (N - (j + 1)) (by omega)
    (bkZ W g s t N j y) (bkE W g s t N j y) hZm' hEm' hK hε hKZ hKe hKε
  -- the derivative `D`
  have hDs := stronglyMeasurable_fderiv_eulerFwdFrom (g := g) hd hQ hW hst.le hj hZm
  have hDs' : StronglyMeasurable (bkD W g s t N j y) := hDs.mono h𝒢
  have hexp : 4 * (2 + d + 1) = q := by rw [hq]; ring
  have hKR : ∫⁻ ω, ‖‖bkZ W g s t N j y ω‖‖ₑ ^ (4 * (2 + d + 1)) ∂P ≤ ENNReal.ofReal (K0 * a) := by
    simpa only [enorm_norm, hexp] using hZ hN hj y
  obtain ⟨H, -, hH, hHint⟩ := hCD g hB' s t hst.le le_rfl N (j + 1) (N - (j + 1)) (by omega)
    (fun ω => ‖bkZ W g s t N j y ω‖) hZm'.norm (by positivity) hKR
  have hD2l : ∫⁻ ω, ‖bkD W g s t N j y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (CD * (1 + K0 * a)) := by
    refine (lintegral_mono fun ω => ?_).trans hHint
    exact le_trans (le_iSup (fun z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      ‖bkZ W g s t N j y ω‖ =>
        ‖fderiv ℝ (eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))) z‖ₑ ^ 2)
      ⟨bkZ W g s t N j y ω, by simp⟩) (hH ω)
  obtain ⟨hD2_i, hD2_b⟩ := integrable_norm_pow_of_lintegral_le hDs'.aestronglyMeasurable
    (by positivity) hD2l
  -- the conditional mean `m`
  have hms : StronglyMeasurable[compSigma P W (s + (j + 1) * (t - s) / N) t]
      (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) :=
    stronglyMeasurable_condExp
  have hms' := hms.mono h𝒢
  have hmint : Integrable (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) P :=
    integrable_condExp
  have hδ32 : (δ ^ ((3 : ℝ) / 2)) ^ 2 = δ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; norm_num
  have ha0 : 0 ≤ a := by linarith
  have hcD : CD * (1 + K0 * a) ≤ CD * (1 + K0) * a := by nlinarith [mul_nonneg hCD0 hK0]
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  have hδ32' : 0 ≤ δ ^ ((3 : ℝ) / 2) := by positivity
  have hbd : ∀ᵐ ω ∂P, ‖bkD W g s t N j y ω
      ((P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)‖ ≤
      C3 * δ ^ ((3 : ℝ) / 2) * (1 + ‖bkD W g s t N j y ω‖ ^ 2) := by
    filter_upwards [hE1_c] with ω hω
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ ‖bkD W g s t N j y ω‖ * (C3 * δ ^ ((3 : ℝ) / 2)) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖bkD W g s t N j y ω‖ - 1),
          mul_nonneg hC30 hδ32']
  have hDmm : StronglyMeasurable fun ω => bkD W g s t N j y ω
      ((P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hDs'.prodMk hms')
  have hmaj : Integrable (fun ω => C3 * δ ^ ((3 : ℝ) / 2) * (1 + ‖bkD W g s t N j y ω‖ ^ 2)) P :=
    ((integrable_const _).add hD2_i).const_mul _
  have hDm_i : Integrable (fun ω => ‖bkD W g s t N j y ω
      ((P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω)‖) P :=
    hmaj.mono' hDmm.norm.aestronglyMeasurable (hbd.mono fun ω h => by rwa [norm_norm])

  refine ⟨hDs, (hEm.stronglyMeasurable.sub (hms.mono (compSigma_anti_left hab))), hE1_i, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := condExp_sub hE1_i hmint (compSigma P W (s + (j + 1) * (t - s) / N) t)
    have h2 := condExp_of_stronglyMeasurable h𝒢 hms hmint
    exact h1.trans (by rw [h2]; exact Filter.EventuallyEq.of_eq (sub_self _))
  · exact hR_i
  · have hc2 : ((C4 + 1) ^ ((1 : ℝ) / 4)) ^ 2 = (C4 + 1) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hCB : 0 ≤ C3 * (1 + CD * (1 + K0)) := by positivity
    have hCC : 0 ≤ 2 * (C2 + C3 ^ 2 * T) * CD * (1 + K0) := by positivity
    refine hR_b.trans ?_
    rw [mul_pow, hc2]
    refine (arith_R hCT0 (by positivity) (by positivity) ha1).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha0) hδ2
    linarith [hCB, hCC]
  · exact hDm_i
  · have hCB : 0 ≤ C3 * (1 + CD * (1 + K0)) := by positivity
    have hCA : 0 ≤ CT * (C4 + 1) ^ ((1 : ℝ) / 2) * (1 + (K0 + Cq * T ^ q)) := by positivity
    have hCC : 0 ≤ 2 * (C2 + C3 ^ 2 * T) * CD * (1 + K0) := by positivity
    have hI : ∫ ω, (1 + ‖bkD W g s t N j y ω‖ ^ 2) ∂P ≤ (1 + CD * (1 + K0)) * a := by
      rw [integral_add (integrable_const _) hD2_i]
      simp only [integral_const, probReal_univ, one_smul]
      linarith [hD2_b, hcD, ha1]
    refine (integral_mono_ae hDm_i hmaj hbd).trans ?_
    rw [integral_const_mul]
    calc _ ≤ C3 * δ ^ ((3 : ℝ) / 2) * ((1 + CD * (1 + K0)) * a) := by gcongr
      _ = (C3 * (1 + CD * (1 + K0))) * a * δ ^ ((3 : ℝ) / 2) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha0) hδ32'
        linarith [hCA, hCC]
  · have hDξm : StronglyMeasurable fun ω => bkD W g s t N j y ω (bkE W g s t N j y ω -
        (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω) :=
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hDs'.prodMk (hEm'.stronglyMeasurable.sub hms'))
    have hl := lintegral_clm_apply_sub_le h𝒢 hDs (cD := CD * (1 + K0 * a))
      (c2 := C2 * δ ^ 2) (c3 := C3 * δ ^ ((3 : ℝ) / 2)) (by positivity) hD2l hE2_i hE2_c hE1_c
    exact (memLp_two_iff_integrable_sq_norm hDξm.aestronglyMeasurable).2
      (integrable_norm_pow_of_lintegral_le hDξm.aestronglyMeasurable (by positivity) hl).1
  · have hDξm : StronglyMeasurable fun ω => bkD W g s t N j y ω (bkE W g s t N j y ω -
        (P[bkE W g s t N j y | compSigma P W (s + (j + 1) * (t - s) / N) t]) ω) :=
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hDs'.prodMk (hEm'.stronglyMeasurable.sub hms'))
    have hl := lintegral_clm_apply_sub_le h𝒢 hDs (cD := CD * (1 + K0 * a))
      (c2 := C2 * δ ^ 2) (c3 := C3 * δ ^ ((3 : ℝ) / 2)) (by positivity) hD2l hE2_i hE2_c hE1_c
    refine (integrable_norm_pow_of_lintegral_le hDξm.aestronglyMeasurable (by positivity) hl).2.trans ?_
    rw [mul_pow, hδ32]
    refine (arith_xi hC20 hCD0 hK0 hδpos.le hδT ha1).trans ?_
    have hCA : 0 ≤ CT * (C4 + 1) ^ ((1 : ℝ) / 2) * (1 + (K0 + Cq * T ^ q)) := by positivity
    have hCB : 0 ≤ C3 * (1 + CD * (1 + K0)) := by positivity
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha0) hδ2
    linarith [hCA, hCB]
