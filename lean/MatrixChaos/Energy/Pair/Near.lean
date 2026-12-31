module

public import MatrixChaos.Energy.Pair.Moment
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.matrixOpNorm
import MatrixChaos.Frozen.lintegral_iSup_opNorm_sepChaos_le
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.XVersion.Version
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Lower bound before the separation scale

The fourth moments of nearby matrices and their difference control the second
moment of the difference of the directional energies.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The operator norm is continuous in the matrix entries. -/
theorem continuous_energyPair_matrixOpNorm : Continuous (matrixOpNorm (d := d)) :=
  let L : (Fin d → Fin d → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  (L.continuous.comp continuous_id).norm

/-- The operator norm controls the Euclidean length of a matrix-vector product. -/
theorem euclidNorm_mulVec_le_matrixOpNorm (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    euclidNorm (A *ᵥ v) ≤ matrixOpNorm A * euclidNorm v := by
  have hn (w : EuclideanSpace ℝ (Fin d)) : euclidNorm w.ofLp = ‖w‖ := by
    simp only [euclidNorm, dotProduct, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, ← sq]
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  simpa only [← hn, ofLp_toEuclideanCLM, w, WithLp.ofLp_toLp, matrixOpNorm] using (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm w

private theorem abs_pair_length_sq_sub_le (A B : Matrix (Fin d) (Fin d) ℝ)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    |euclidNorm (A *ᵥ e) ^ 2 - euclidNorm (B *ᵥ e) ^ 2| ≤
      matrixOpNorm (A - B) * (matrixOpNorm A + matrixOpNorm B) := by
  have hn (w : Fin d → ℝ) : euclidNorm w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
    simp only [euclidNorm, dotProduct, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, ← sq]
  have hunit : euclidNorm e = 1 := by rw [euclidNorm, he, Real.sqrt_one]
  have hnorm (M : Matrix (Fin d) (Fin d) ℝ) : euclidNorm (M *ᵥ e) ≤ matrixOpNorm M := by
    simpa only [hunit, mul_one] using euclidNorm_mulVec_le_matrixOpNorm M e
  have hdiff : |euclidNorm (A *ᵥ e) - euclidNorm (B *ᵥ e)| ≤ matrixOpNorm (A - B) := by
    calc
      _ ≤ euclidNorm ((A - B) *ᵥ e) := by
        simp only [hn, sub_mulVec, WithLp.toLp_sub]
        exact abs_norm_sub_norm_le _ _
      _ ≤ _ := hnorm _
  have hs : 0 ≤ euclidNorm (A *ᵥ e) + euclidNorm (B *ᵥ e) := by unfold euclidNorm; positivity
  calc
    _ = |euclidNorm (A *ᵥ e) - euclidNorm (B *ᵥ e)| *
        (euclidNorm (A *ᵥ e) + euclidNorm (B *ᵥ e)) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hs, mul_comm]
    _ ≤ _ := mul_le_mul hdiff (add_le_add (hnorm A) (hnorm B)) hs (norm_nonneg _)

omit [IsProbabilityMeasure P] in
private theorem fourth_moment_of_lintegral_le {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ ω, 0 ≤ f ω) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ (4 : ℕ)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω => f ω ^ (4 : ℕ)) P ∧ ∫ ω, f ω ^ (4 : ℕ) ∂P ≤ C := by
  have hnn : 0 ≤ᵐ[P] fun ω => f ω ^ (4 : ℕ) :=
    Filter.Eventually.of_forall fun ω => pow_nonneg (hf₀ ω) _
  have hm : AEStronglyMeasurable (fun ω => f ω ^ (4 : ℕ)) P := (hf.pow_const 4).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- At scale `n`, the pair expectation is at least half the common second
moment when the separation is within the given small fraction of `exp(-n)`. -/
theorem exists_integral_energyDensity_pair_ge_half (hd : 2 ≤ d) {σS2 σΩ2 : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (n : ℕ) (e : Fin d → ℝ), e ⬝ᵥ e = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ < r * Real.exp (-(n : ℝ)) →
        Real.exp (energyExponent d σS2 β * n) / 2 ≤
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P := by
  obtain ⟨C₀, hC₀⟩ := lintegral_iSup_opNorm_sepChaos_le hd hS hΩ hβ k₀ (q := 4) (by norm_num)
  let C := max 1 C₀
  let r := 1 / (4 * C)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  refine ⟨r, hr, hr₁, ?_⟩
  intro φ hk Ω mΩ P inst X hX n e he x y hxy
  let hk₀ := SatisfiesK2.satisfiesK1 hd hk
  have hk₀1 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  obtain ⟨E, hE, hcont⟩ := Separable.exists_isJointVersion_continuous hk hX β
  let A (z : EuclideanSpace ℝ (Fin d)) : Ω → Matrix (Fin d) (Fin d) ℝ := sepChaos hX β n z
  let a (ω : Ω) := matrixOpNorm (A x ω)
  let b (ω : Ω) := matrixOpNorm (A y ω)
  let δ (ω : Ω) := matrixOpNorm (A y ω - A x ω)
  let W := Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 4 * n)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hop := continuous_energyPair_matrixOpNorm (d := d)
  have ha : Measurable a := hop.measurable.comp (sepChaos hX β n x).measurable
  have hb : Measurable b := hop.measurable.comp (sepChaos hX β n y).measurable
  have hsub : Measurable (fun ω => A y ω - A x ω) := by
    change Measurable (fun (ω : Ω) (i j : Fin d) => A y ω i j - A x ω i j)
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (sepChaos hX β n y).measurable)).sub ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (sepChaos hX β n x).measurable))
  have hδ : Measurable δ := hop.measurable.comp hsub
  have hmemx : x ∈ Metric.ball x (r * Real.exp (-(n : ℝ))) :=
    Metric.mem_ball_self (mul_pos hr (Real.exp_pos _))
  have hmemy : y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))) := by
    rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  obtain ⟨hSup, hOsc⟩ := hC₀ φ hk P X hX E hE hcont n x r hr hr₁
  have hpt (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Metric.ball x (r * Real.exp (-(n : ℝ)))) :
      ∫⁻ ω, ENNReal.ofReal (matrixOpNorm (A z ω) ^ (4 : ℕ)) ∂P ≤ ENNReal.ofReal (C * W) := by
    refine (lintegral_mono_ae ?_).trans (hSup.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hE.2 n z] with ω h
      rw [← Real.rpow_natCast, Nat.cast_ofNat]
      change E n ω z = A z ω at h
      rw [← h]
      exact le_iSup_of_le z (le_iSup (fun _ : z ∈ Metric.ball x (r * Real.exp (-(n : ℝ))) =>
        ENNReal.ofReal (matrixOpNorm (E n ω z) ^ (4 : ℝ))) hz)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hδ₄ : ∫⁻ ω, ENNReal.ofReal (δ ω ^ (4 : ℕ)) ∂P ≤ ENNReal.ofReal (C * r ^ 4 * W) := by
    refine (lintegral_mono_ae ?_).trans (hOsc.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hE.2 n x, hE.2 n y] with ω hx hy
      change ENNReal.ofReal (matrixOpNorm (A y ω - A x ω) ^ (4 : ℕ)) ≤ _
      change E n ω x = A x ω at hx
      change E n ω y = A y ω at hy
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← hx, ← hy]
      exact le_iSup_of_le y (le_iSup (fun _ : y ∈ Metric.ball x (r * Real.exp (-(n : ℝ))) =>
        ENNReal.ofReal (matrixOpNorm (E n ω y - E n ω x) ^ (4 : ℝ))) hmemy)
    · change C₀ * r ^ (4 : ℝ) * W ≤ C * r ^ (4 : ℕ) * W
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (pow_nonneg hr.le 4)) (Real.exp_nonneg _)
  obtain ⟨hia, hIa⟩ := fourth_moment_of_lintegral_le ha (fun ω => (show 0 ≤ a ω from norm_nonneg _))
    (mul_nonneg hCp.le (Real.exp_nonneg _)) (hpt x hmemx)
  obtain ⟨hib, hIb⟩ := fourth_moment_of_lintegral_le hb (fun ω => (show 0 ≤ b ω from norm_nonneg _))
    (mul_nonneg hCp.le (Real.exp_nonneg _)) (hpt y hmemy)
  obtain ⟨hiδ, hIδ⟩ := fourth_moment_of_lintegral_le hδ (fun ω => (show 0 ≤ δ ω from norm_nonneg _))
    (mul_nonneg (mul_nonneg hCp.le (by positivity)) (Real.exp_nonneg _)) hδ₄
  let F (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω z *ᵥ e)
  let c := tensorC σS2 σΩ2 * β ^ 2 * (n : ℝ)
  let H (ω : Ω) := Real.exp (-c) ^ 2 *
    (2 * (δ ω ^ 4 / r ^ 2) + r ^ 2 * (a ω ^ 4 + b ω ^ 4))
  have hH : Integrable H P :=
    ((((hiδ.div_const (r ^ 2)).const_mul 2)).add ((hia.add hib).const_mul (r ^ 2))).const_mul _
  have hle (ω : Ω) : (F x ω - F y ω) ^ 2 ≤ H ω := by
    have hab := abs_pair_length_sq_sub_le (A y ω) (A x ω) he
    rw [abs_sub_comm] at hab
    have hp : |F x ω - F y ω| ≤ Real.exp (-c) * (δ ω * (a ω + b ω)) := by
      simp only [F, energyDensity_quadratic_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      simpa only [δ, a, b, add_comm] using hab
    calc
      _ ≤ (Real.exp (-c) * (δ ω * (a ω + b ω))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hp _
      _ ≤ H ω := by
        have hh (u : ℝ) : 2 * (δ ω ^ 2 * u ^ 2) ≤ δ ω ^ 4 / r ^ 2 + r ^ 2 * u ^ 4 := by
          have hsq := sq_nonneg (δ ω ^ 2 / r - r * u ^ 2)
          field_simp at hsq ⊢
          nlinarith only [hsq]
        dsimp only [H]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [hh (a ω), hh (b ω), sq_nonneg (δ ω * (a ω - b ω))]
  have hf₂ (z : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => F z ω ^ 2) P ∧
      ∫ ω, F z ω ^ 2 ∂P = Real.exp (energyExponent d σS2 β * n) := by
    have h := integrable_pow_energyDensity_sepChaos hd hS hΩ hk₀ hk₀1 hX β n z he 2
    simpa only [F, Nat.cast_ofNat, NNReal.coe_natCast, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hprod : Integrable (fun ω => F x ω * F y ω) P :=
    (integral_energyDensity_pair_le_moment hd hS hΩ hk₀ hk₀1 hX β n x y he).1
  have hdif : Integrable (fun ω => (F x ω - F y ω) ^ 2) P := by
    have hi := ((hf₂ x).1.add (hf₂ y).1).sub (hprod.const_mul 2)
    convert hi using 1
    ext ω
    dsimp
    ring
  have hbound := integral_mono hdif hH hle
  have hsum : Integrable (fun ω => a ω ^ 4 + b ω ^ 4) P := hia.add hib
  have hdiv : Integrable (fun ω => δ ω ^ 4 / r ^ 2) P := hiδ.div_const _
  have hH' : ∫ ω, H ω ∂P ≤ 4 * C * r ^ 2 * Real.exp (energyExponent d σS2 β * n) := by
    dsimp only [H]
    rw [integral_const_mul, integral_add (hdiv.const_mul 2) (hsum.const_mul _),
      integral_const_mul, integral_div, integral_const_mul, integral_add hia hib]
    calc
      _ ≤ Real.exp (-c) ^ 2 * (2 * ((C * r ^ 4 * W) / r ^ 2) + r ^ 2 * (C * W + C * W)) := by
        gcongr
      _ = _ := by
        have hexp : Real.exp (-c) ^ 2 * W = Real.exp (energyExponent d σS2 β * n) := by
          dsimp only [W]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          unfold c energyExponent tensorAExp tensorA
          push_cast
          ring
        rw [← hexp]
        field_simp
        ring
  have hrbound : 4 * C * r ^ 2 ≤ 1 := by
    calc
      4 * C * r ^ 2 = r := by dsimp only [r]; field_simp
      _ ≤ 1 := hr₁
  have hid : (∫ ω, (F x ω - F y ω) ^ 2 ∂P) =
      2 * Real.exp (energyExponent d σS2 β * n) - 2 * ∫ ω, F x ω * F y ω ∂P := by
    calc
      _ = ∫ ω, (F x ω ^ 2 + F y ω ^ 2) - 2 * (F x ω * F y ω) ∂P := by
        congr 1
        ext ω
        ring
      _ = _ := by
        have hs : Integrable (fun ω => F x ω ^ 2 + F y ω ^ 2) P := (hf₂ x).1.add (hf₂ y).1
        rw [integral_sub hs (hprod.const_mul _),
          integral_add (hf₂ x).1 (hf₂ y).1, integral_const_mul, (hf₂ x).2, (hf₂ y).2]
        ring
  have hfin := hbound.trans (hH'.trans ((mul_le_mul_of_nonneg_right hrbound (Real.exp_nonneg _)).trans_eq
    (one_mul _)))
  rw [hid] at hfin
  change _ ≤ ∫ ω, F x ω * F y ω ∂P
  linarith only [hfin]

end MatrixChaos.Energy
