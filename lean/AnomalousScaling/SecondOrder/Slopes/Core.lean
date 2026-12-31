module

public import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.FirstOrder.OneShell12.CentredTerms

/-!
# The variable `Z` of the coarse slope

The probabilistic part of AZ Lemma `l.so.slopes` (`sections/11-second-order.tex:73-91`). A
variable `Σ ≤ X₀ + Σ_a G_a Y_a + Y₂`, in which `X₀` and the `G_a` are independent of the
conditioning, has conditional moments of order `4q` of size `√(qγ) Z`, where
`Z = 1 + Σ_a E[Y_a^{8p}]^{1/(8p)} + γ^{-1/2} E[Y₂^{8p}]^{1/(8p)}` (conditional expectations); and
the weighted moments of order `8p` of `Y_a`, `Y₂` bound that of order `2p` of `Z`.
-/

public section

open MeasureTheory ProbabilityTheory
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {Ω ι : Type*} [Fintype ι] {G mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

/-- `Z = 1 + Σ_a E[Y_a^{8p} | G]^{1/(8p)} + γ^{-1/2} E[Y₂^{8p} | G]^{1/(8p)}` (`11:75`). -/
@[expose] noncomputable def soZ (G : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (γ p : ℝ)
    (Y : ι → Ω → ℝ≥0∞) (Y₂ : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  1 + ∑ a, @foCondNorm Ω mΩ G μ (8 * p) (Y a) ω +
    ENNReal.ofReal (Real.sqrt γ)⁻¹ * @foCondNorm Ω mΩ G μ (8 * p) Y₂ ω

theorem so_measurable_soZ (γ p : ℝ) (Y : ι → Ω → ℝ≥0∞) (Y₂ : Ω → ℝ≥0∞) :
    Measurable[G] (soZ (mΩ := mΩ) G μ γ p Y Y₂) :=
  (measurable_const.add (Finset.measurable_fun_sum _ fun a _ ↦
      measurable_foCondNorm (mΩ := mΩ) G μ (8 * p) (Y a))).add
    (measurable_const.mul (measurable_foCondNorm (mΩ := mΩ) G μ (8 * p) Y₂))

theorem so_one_le_soZ (γ p : ℝ) (Y : ι → Ω → ℝ≥0∞) (Y₂ : Ω → ℝ≥0∞) (ω : Ω) :
    1 ≤ soZ (mΩ := mΩ) G μ γ p Y Y₂ ω :=
  le_add_right (le_add_right le_rfl)

variable [IsProbabilityMeasure μ]

/-- A positive weight with a finite weighted moment of `Y` makes its conditional norm finite. -/
theorem so_condNorm_lt_top (hG : G ≤ mΩ) {R Y : Ω → ℝ≥0∞} (hR : Measurable[G] R)
    (hR0 : ∀ᵐ ω ∂μ, 0 < R ω) (hY : AEMeasurable Y μ) {t : ℝ} (ht : 0 < t)
    (h : ∫⁻ ω, R ω * Y ω ^ t ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂μ, @foCondNorm Ω mΩ G μ t Y ω < ⊤ := by
  rw [← so_lintegral_mul_condLExp hG hR (hY.pow_const t)] at h
  have hm : Measurable[mΩ] fun ω ↦ R ω * μ⁻[fun x ↦ Y x ^ t | G] ω :=
    (hR.mono hG le_rfl).mul ((measurable_condLExp _ _ _).mono hG le_rfl)
  filter_upwards [ae_lt_top hm h, hR0] with ω h1 h2
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ht.le) fun htop ↦ ?_
  rw [htop, ENNReal.mul_top h2.ne'] at h1
  exact h1.false

/-- **(e.so.cond)** (`11:55-57`, proof `11:77-81`), for a variable `S` bounded by
`X₀ + Σ_a G_a Y_a + Y₂`. -/
theorem so_cond_le (hG : G ≤ mΩ) {γ p A : ℝ} (hγ : 0 < γ) (hA : 1 ≤ A)
    {S X₀ Y₂ : Ω → ℝ≥0∞} {W Y : ι → Ω → ℝ≥0∞}
    (hX : Measurable X₀) (hXi : Indep G (MeasurableSpace.comap X₀ inferInstance) μ)
    (hW : ∀ a, Measurable (W a))
    (hWi : ∀ a, Indep G (MeasurableSpace.comap (W a) inferInstance) μ)
    (hY : ∀ a, Measurable (Y a)) (hY₂ : Measurable Y₂)
    (hXn : ∀ q : ℝ, 1 ≤ q → q ≤ p →
      eLpNorm X₀ (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (4 * q * γ)))
    (hWn : ∀ a, ∀ q : ℝ, 1 ≤ q → q ≤ p →
      eLpNorm (W a) (ENNReal.ofReal (8 * q)) μ ≤ ENNReal.ofReal (A * Real.sqrt (8 * q * γ)))
    (hS : S ≤ᵐ[μ] fun ω ↦ X₀ ω + ∑ a, W a ω * Y a ω + Y₂ ω)
    {q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∀ᵐ ω ∂μ, @foCondNorm Ω mΩ G μ (4 * q) S ω ≤
      ENNReal.ofReal (3 * A * Real.sqrt (q * γ)) * soZ (mΩ := mΩ) G μ γ p Y Y₂ ω := by
  have h4 : 1 ≤ 4 * q := by linarith only [hq]
  have h40 : 0 < 4 * q := by linarith only [hq]
  have h80 : 0 < 8 * q := by linarith only [hq]
  have hsum : Measurable fun ω ↦ ∑ a, W a ω * Y a ω :=
    Finset.measurable_fun_sum _ fun a _ ↦ (hW a).mul (hY a)
  have hmono := foCondNorm_mono (mΩ := mΩ) (μ := μ) (G := G) h40.le hS
  have hadd₁ := foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG h4 (hX.add hsum) hY₂
  have hadd₂ := foCondNorm_add_le (mΩ := mΩ) (μ := μ) hG h4 hX hsum
  have hfin := foCondNorm_sum_le (mΩ := mΩ) (μ := μ) hG h4 Finset.univ
    (X := fun a ω ↦ W a ω * Y a ω) fun a _ ↦ (hW a).mul (hY a)
  have hprod := ae_all_iff.2 fun a ↦ so_condNorm_mul_le (μ := μ) hG (hW a).aemeasurable
    (hY a).aemeasurable h40
  have hWc := ae_all_iff.2 fun a ↦ so_condNorm_indep (μ := μ) hG (hW a) (hWi a) h80
  have hYc := ae_all_iff.2 fun a ↦ so_condNorm_mono_exponent (μ := μ) hG h80
    (show 8 * q ≤ 8 * p by linarith only [hqp]) (hY a).aemeasurable
  have hY₂c := so_condNorm_mono_exponent (μ := μ) hG h40
    (show 4 * q ≤ 8 * p by linarith only [hq, hqp]) hY₂.aemeasurable
  filter_upwards [hmono, hadd₁, hadd₂, hfin, hprod, hWc, hYc, hY₂c,
    so_condNorm_indep (μ := μ) hG hX hXi h40] with ω h1 h2 h3 h4' h5 h6 h7 h8 h9
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  set s := Real.sqrt (q * γ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hX' : @foCondNorm Ω mΩ G μ (4 * q) X₀ ω ≤ ENNReal.ofReal (3 * A * s) := by
    rw [h9]
    refine (hXn q hq hqp).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : Real.sqrt (4 * q * γ) = 2 * s := by
      rw [show 4 * q * γ = 2 ^ 2 * (q * γ) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [he]
    nlinarith only [mul_nonneg hA0 hs0]
  have hW' : ∀ a, @foCondNorm Ω mΩ G μ (4 * q) (fun x ↦ W a x * Y a x) ω ≤
      ENNReal.ofReal (3 * A * s) * @foCondNorm Ω mΩ G μ (8 * p) (Y a) ω := fun a ↦ by
    refine (h5 a).trans ?_
    rw [show 2 * (4 * q) = 8 * q by ring]
    refine mul_le_mul' ?_ (h7 a)
    rw [h6 a]
    refine (hWn a q hq hqp).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : Real.sqrt (8 * q * γ) ≤ 3 * s := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hs, Real.sq_sqrt (by positivity)]
      nlinarith only [mul_pos (zero_lt_one.trans_le hq) hγ]
    exact (mul_le_mul_of_nonneg_left he hA0).trans_eq (by ring)
  have hY₂' : @foCondNorm Ω mΩ G μ (4 * q) Y₂ ω ≤ ENNReal.ofReal (3 * A * s) *
      (ENNReal.ofReal (Real.sqrt γ)⁻¹ * @foCondNorm Ω mΩ G μ (8 * p) Y₂ ω) := by
    refine h8.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    have h1s : 1 ≤ s * (Real.sqrt γ)⁻¹ := by
      rw [hs, Real.sqrt_mul (by positivity), mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hγ).ne', mul_one]
      exact Real.one_le_sqrt.2 hq
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hA]) h1s
  refine h1.trans (h2.trans ?_)
  rw [soZ, mul_add, mul_add, mul_one, Finset.mul_sum]
  refine add_le_add (h3.trans (add_le_add hX' (h4'.trans ?_))) hY₂'
  exact Finset.sum_le_sum fun a _ ↦ hW' a

/-- The weighted norm of order `2p` of a conditional norm of order `8p` (`11:83-87`). -/
private theorem so_eLpNorm_condNorm_le (hG : G ≤ mΩ) {p : ℝ} (hp : 1 ≤ p) {Q Y : Ω → ℝ≥0∞}
    (hQ : Measurable[G] Q) (hY : Measurable Y) {c b : ℝ≥0∞} (hc : 1 ≤ c)
    (h : ∫⁻ ω, Q ω * Y ω ^ (8 * p) ∂μ ≤ (c * b ^ 8) ^ p * ∫⁻ ω, Q ω ∂μ) :
    eLpNorm (@foCondNorm Ω mΩ G μ (8 * p) Y) (ENNReal.ofReal (2 * p)) (μ.withDensity Q) ≤
      c * b * (∫⁻ ω, Q ω ∂μ) ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQm : Measurable Q := hQ.mono hG le_rfl
  set E := μ⁻[fun x ↦ Y x ^ (8 * p) | G] with hEdef
  have hE : Measurable E := (measurable_condLExp _ _ _).mono hG le_rfl
  have hw : Measurable (@foCondNorm Ω mΩ G μ (8 * p) Y) :=
    (measurable_foCondNorm (mΩ := mΩ) G μ _ Y).mono hG le_rfl
  have hpow : ∀ ω, Q ω * @foCondNorm Ω mΩ G μ (8 * p) Y ω ^ (2 * p) =
      (Q ω * E ω) ^ (1 / 4 : ℝ) * Q ω ^ (3 / 4 : ℝ) := fun ω ↦ by
    have he : 1 / (8 * p) * (2 * p) = 1 / 4 := by
      field_simp
      ring
    have hq : Q ω ^ (1 / 4 : ℝ) * Q ω ^ (3 / 4 : ℝ) = Q ω := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    rw [foCondNorm, ← hEdef, ← ENNReal.rpow_mul, he,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_right_comm, hq]
  have htower : ∫⁻ ω, Q ω * E ω ∂μ = ∫⁻ ω, Q ω * Y ω ^ (8 * p) ∂μ :=
    so_lintegral_mul_condLExp hG hQ (hY.pow_const _).aemeasurable
  set N := ∫⁻ ω, Q ω ∂μ with hN
  have hint : ∫⁻ ω, @foCondNorm Ω mΩ G μ (8 * p) Y ω ^ (2 * p) ∂μ.withDensity Q ≤
      ((c * b ^ 8) ^ p) ^ (1 / 4 : ℝ) * N := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hQm (hw.pow_const _)]
    simp only [Pi.mul_apply, hpow]
    refine (ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun ω ↦ Q ω * E ω) (g := Q)
      (hQm.mul hE).aemeasurable hQm.aemeasurable (by norm_num) (by norm_num)
      (by norm_num)).trans ?_
    rw [htower, ← hN]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow h (by norm_num)) le_rfl).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  rw [so_eLpNorm_ofReal hw.aemeasurable (by positivity)]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine mul_le_mul' ?_ le_rfl
  have he : p * (1 / 4) * (1 / (2 * p)) = 1 / 8 := by
    field_simp
    ring
  have h8 : (b ^ 8) ^ (1 / 8 : ℝ) = b := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← mul_assoc, he,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h8]
  refine mul_le_mul' ?_ le_rfl
  exact (ENNReal.rpow_le_rpow_of_exponent_le hc (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq
    (ENNReal.rpow_one c)

/-- **(e.so.weight)** (`11:58-61`, proof `11:87-91`): weighted moments of order `8p` of the
`Y_a`, `Y₂` bound the weighted moment of order `2p` of `Z`. -/
theorem so_weight_le (hG : G ≤ mΩ) {γ p : ℝ} (hp : 1 ≤ p) {Q Y₂ : Ω → ℝ≥0∞}
    {Y : ι → Ω → ℝ≥0∞} (hQ : Measurable[G] Q) (hY : ∀ a, Measurable (Y a)) (hY₂ : Measurable Y₂)
    {c b₂ : ℝ≥0∞} {b : ι → ℝ≥0∞} (hc : 1 ≤ c)
    (h : ∀ a, ∫⁻ ω, Q ω * Y a ω ^ (8 * p) ∂μ ≤ (c * b a ^ 8) ^ p * ∫⁻ ω, Q ω ∂μ)
    (h₂ : ∫⁻ ω, Q ω * Y₂ ω ^ (8 * p) ∂μ ≤ (c * b₂ ^ 8) ^ p * ∫⁻ ω, Q ω ∂μ) :
    ∫⁻ ω, Q ω * soZ (mΩ := mΩ) G μ γ p Y Y₂ ω ^ (2 * p) ∂μ ≤
      (1 + c * ∑ a, b a + ENNReal.ofReal (Real.sqrt γ)⁻¹ * (c * b₂)) ^ (2 * p) *
        ∫⁻ ω, Q ω ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := by positivity
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hQm : Measurable Q := hQ.mono hG le_rfl
  have hZ : Measurable (soZ (mΩ := mΩ) G μ γ p Y Y₂) :=
    (so_measurable_soZ (mΩ := mΩ) γ p Y Y₂).mono hG le_rfl
  set N := ∫⁻ ω, Q ω ∂μ with hN
  set ν := μ.withDensity Q with hν
  set w := fun a ↦ @foCondNorm Ω mΩ G μ (8 * p) (Y a) with hwdef
  set w₂ := @foCondNorm Ω mΩ G μ (8 * p) Y₂ with hw₂def
  have hw : ∀ a, Measurable (w a) := fun a ↦
    (measurable_foCondNorm (mΩ := mΩ) G μ _ (Y a)).mono hG le_rfl
  have hw₂ : Measurable w₂ := (measurable_foCondNorm (mΩ := mΩ) G μ _ Y₂).mono hG le_rfl
  have hsum : Measurable fun ω ↦ ∑ a, w a ω := Finset.measurable_fun_sum _ fun a _ ↦ hw a
  have hone : eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal (2 * p)) ν =
      N ^ (1 / (2 * p)) := by
    rw [so_eLpNorm_ofReal aemeasurable_const h2p]
    simp only [ENNReal.one_rpow, lintegral_one, hν, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← hN]
  have hnorm : eLpNorm (soZ (mΩ := mΩ) G μ γ p Y Y₂) (ENNReal.ofReal (2 * p)) ν ≤
      (1 + c * ∑ a, b a + ENNReal.ofReal (Real.sqrt γ)⁻¹ * (c * b₂)) * N ^ (1 / (2 * p)) := by
    have hsplit : soZ (mΩ := mΩ) G μ γ p Y Y₂ =
        ((fun _ ↦ 1) + fun ω ↦ ∑ a, w a ω) +
          fun ω ↦ ENNReal.ofReal (Real.sqrt γ)⁻¹ * w₂ ω := rfl
    rw [hsplit, add_mul, add_mul, one_mul]
    refine (eLpNorm_add_le h1p).trans
      (add_le_add ((eLpNorm_add_le h1p).trans (add_le_add hone.le ?_)) ?_)
    · have hfun : (fun ω ↦ ∑ a, w a ω) = ∑ a, w a := funext fun ω ↦ (Finset.sum_apply ..).symm
      rw [hfun, Finset.mul_sum, Finset.sum_mul]
      exact (eLpNorm_sum_le h1p).trans (Finset.sum_le_sum fun a _ ↦
        so_eLpNorm_condNorm_le hG hp hQ (hY a) hc (h a))
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal (Real.sqrt γ)⁻¹)
        (g := w₂) _ (measurable_const.mul hw₂).aestronglyMeasurable
        (.of_forall fun _ ↦ le_rfl)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (so_eLpNorm_condNorm_le hG hp hQ hY₂ hc h₂)
  have hint : ∫⁻ ω, Q ω * soZ (mΩ := mΩ) G μ γ p Y Y₂ ω ^ (2 * p) ∂μ =
      eLpNorm (soZ (mΩ := mΩ) G μ γ p Y Y₂) (ENNReal.ofReal (2 * p)) ν ^ (2 * p) := by
    rw [so_eLpNorm_ofReal hZ.aemeasurable h2p, ← ENNReal.rpow_mul,
      one_div_mul_cancel h2p.ne', ENNReal.rpow_one, hν,
      lintegral_withDensity_eq_lintegral_mul μ hQm (hZ.pow_const _)]
    rfl
  rw [hint]
  refine (ENNReal.rpow_le_rpow hnorm h2p.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h2p.le, ← ENNReal.rpow_mul, one_div_mul_cancel h2p.ne',
    ENNReal.rpow_one]

end AnomalousScaling.SecondOrder
