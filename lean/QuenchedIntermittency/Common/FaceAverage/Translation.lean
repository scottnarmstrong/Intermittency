module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interior translations controlled by the fractional seminorm

Average the squared triangle inequality over a ball shared by the two points.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.FaceAverage

variable {d : ℕ} [NeZero d]

private theorem single_vecNormSq (a b : ℝ) :
    vecNormSq (Pi.single (0 : Fin d) a - Pi.single (0 : Fin d) b) = (a - b) ^ 2 := by
  classical
  rw [← Pi.single_sub]
  simp [vecNormSq, vecDot, Pi.single_apply, pow_two]

private theorem kernel_bound (f : Vec d → ℝ) {a z : Vec d} {r p : ℝ}
    (hp : 0 ≤ p) (hz : ‖a - z‖ ≤ 2 * r) :
    ENNReal.ofReal ((f a - f z) ^ 2) ≤ ENNReal.ofReal ((2 * d * r) ^ p) *
      (ENNReal.ofReal (vecNormSq
        (Pi.single (0 : Fin d) (f a) - Pi.single (0 : Fin d) (f z))) *
        ENNReal.ofReal (vecNorm (a - z)) ^ (-p)) := by
  rw [single_vecNormSq]
  rcases eq_or_ne a z with rfl | haz
  · simp
  have hn : 0 < vecNorm (a - z) :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr haz)).trans_le (norm_le_vecNorm _)
  have hc : vecNorm (a - z) ≤ 2 * d * r := by
    calc
      _ ≤ ∑ j : Fin d, |(a - z) j| := AnomalousScaling.TwoLevel.chain_vecNorm_le_sum _
      _ ≤ ∑ _j : Fin d, 2 * r := Finset.sum_le_sum fun j _ ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (a - z) j).trans hz
      _ = _ := by simp; ring
  rw [mul_left_comm, ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_nonneg hn.le hp]
  refine le_mul_of_one_le_right' ?_
  calc
    1 = ENNReal.ofReal (vecNorm (a - z) ^ p) *
        (ENNReal.ofReal (vecNorm (a - z) ^ p))⁻¹ :=
      (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn _)).ne'
        ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hn.le hc hp)) le_rfl

private noncomputable def translationKernel (f : Vec d → ℝ) (p : ℝ) (a z : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((f a - f z) ^ 2) * ENNReal.ofReal (vecNorm (a - z)) ^ (-p)

omit [NeZero d] in
private theorem translationKernel_measurable (f : Vec d → ℝ) (hf : Measurable f) (p : ℝ) :
    Measurable (fun az : Vec d × Vec d ↦ translationKernel f p az.1 az.2) := by
  unfold translationKernel
  exact (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const _).ennreal_ofReal.mul
    ((AnomalousScaling.Root.rootNear_continuous_vecNorm.comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.pow_const _)

private theorem translation_triangle (f : Vec d → ℝ) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) {h : Vec d} (hh : ‖h‖ ≤ r)
    {x z : Vec d} (hz : z ∈ Metric.ball x r) :
    ENNReal.ofReal ((f (x + h) - f x) ^ 2) ≤ (2 * ENNReal.ofReal ((2 * d * r) ^ p)) *
      (translationKernel f p x z + translationKernel f p (x + h) z) := by
  let c := ENNReal.ofReal ((2 * d * r) ^ p)
  let K := translationKernel f p
  change _ ≤ (2 * c) * (K x z + K (x + h) z)
  have hz' : ‖x - z‖ ≤ r := by
    have hz' := Metric.mem_ball.mp hz
    rw [dist_comm, dist_eq_norm] at hz'
    exact hz'.le
  have hshift : ‖x + h - z‖ ≤ 2 * r := by
    rw [show x + h - z = (x - z) + h by abel]
    exact (norm_add_le _ _).trans (by linarith only [hz', hh])
  have hb₁ := kernel_bound f hp (show ‖x - z‖ ≤ 2 * r by linarith only [hz', hr])
  have hb₂ := kernel_bound f hp hshift
  simp only [single_vecNormSq] at hb₁ hb₂
  calc
    _ ≤ ENNReal.ofReal (2 * ((f x - f z) ^ 2 + (f (x + h) - f z) ^ 2)) :=
      ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (f x + f (x + h) - 2 * f z)])
    _ = 2 * (ENNReal.ofReal ((f x - f z) ^ 2) +
        ENNReal.ofReal ((f (x + h) - f z) ^ 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      norm_num
    _ ≤ _ := by
      rw [mul_assoc, mul_add c]
      exact mul_le_mul' le_rfl (add_le_add hb₁ hb₂)

private theorem translation_point (f : Vec d → ℝ) (hf : Measurable f) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) {h : Vec d} (hh : ‖h‖ ≤ r)
    {U : Set (Vec d)} {x : Vec d} (hbuffer : Metric.ball x (2 * r) ⊆ U) :
    ENNReal.ofReal (2 * r) ^ d * ENNReal.ofReal ((f (x + h) - f x) ^ 2) ≤
      (2 * ENNReal.ofReal ((2 * d * r) ^ p)) *
        ((∫⁻ z in U, translationKernel f p x z) +
          (∫⁻ z in U, translationKernel f p (x + h) z)) := by
  let c := ENNReal.ofReal ((2 * d * r) ^ p)
  let K := translationKernel f p
  have hc : 2 * c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  change _ ≤ (2 * c) * _
  let B := Metric.ball x r
  have hB : B ⊆ U := (Metric.ball_subset_ball (by linarith only [hr])).trans hbuffer
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hvol : volume B = ENNReal.ofReal (2 * r) ^ d := by
    rw [Real.volume_pi_ball x hr, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hKx : Measurable (K x) := by
    change Measurable (fun z : Vec d ↦ ENNReal.ofReal ((f x - f z) ^ 2) *
      ENNReal.ofReal (vecNorm (x - z)) ^ (-p))
    exact ((measurable_const.sub hf).pow_const _).ennreal_ofReal.mul
      ((AnomalousScaling.Root.rootNear_continuous_vecNorm.comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal.pow_const _)
  have hrestrict : (volume : Measure (Vec d)).restrict B ≤ volume.restrict U :=
    Measure.restrict_mono hB le_rfl
  have hI (a : Vec d) : (∫⁻ z in B, K a z) ≤ ∫⁻ z in U, K a z :=
    lintegral_mono' hrestrict (fun _ ↦ le_rfl)
  have hbound :
      (∫⁻ _z in B, ENNReal.ofReal ((f (x + h) - f x) ^ 2)) ≤
        ∫⁻ z in B, (2 * c) * (K x z + K (x + h) z) :=
    setLIntegral_mono' hBm fun _ hz ↦ translation_triangle f hp hr hh hz
  rw [setLIntegral_const, hvol, mul_comm _ (ENNReal.ofReal (2 * r) ^ d),
    lintegral_const_mul' _ _ hc, lintegral_add_left hKx] at hbound
  exact hbound.trans (mul_le_mul' le_rfl (add_le_add (hI x) (hI (x + h))))

/-- A fixed interior translation is bounded in squared (L^2) by the Gagliardo integral.
The ball condition keeps both the averaging ball and its translated endpoint inside the domain. -/
theorem qigrowD_translation_sq {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    {U A : Set (Vec d)} (hA : MeasurableSet A)
    {h : Vec d} (hh : ‖h‖ ≤ r)
    (hbuffer : ∀ x ∈ A, Metric.ball x (2 * r) ⊆ U)
    (f : Vec d → ℝ) (hf : Measurable f) :
    ENNReal.ofReal (2 * r) ^ d * (∫⁻ x in A, ENNReal.ofReal ((f (x + h) - f x) ^ 2)) ≤
      (4 * ENNReal.ofReal ((2 * d * r) ^ ((d : ℝ) + 2 * s))) *
        (∫⁻ x in U, ∫⁻ z in U,
          ENNReal.ofReal (vecNormSq
            (Pi.single (0 : Fin d) (f x) - Pi.single (0 : Fin d) (f z))) *
            ENNReal.ofReal (vecNorm (x - z)) ^ (-((d : ℝ) + 2 * s))) := by
  let p : ℝ := d + 2 * s
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let c := ENNReal.ofReal ((2 * d * r) ^ p)
  let J (a : Vec d) := ∫⁻ z in U, translationKernel f p a z
  have hc : 2 * c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hJ : Measurable J := (translationKernel_measurable f hf p).lintegral_prod_right'
  let e : Vec d ≃ᵐ Vec d := MeasurableEquiv.addRight h
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume h
  have hsub : A ⊆ e ⁻¹' U := by
    intro x hx
    apply hbuffer x hx
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + h - x‖ < 2 * r
    rw [add_sub_cancel_left]
    linarith only [hh, hr]
  have hshift : (∫⁻ x in A, J (x + h)) ≤ ∫⁻ x in U, J x := by
    refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_eq ?_
    exact ((he.restrict_preimage_emb e.measurableEmbedding U).lintegral_map_equiv J e).symm
  have hsub' : A ⊆ U := fun x hx ↦ hbuffer x hx (Metric.mem_ball_self (by positivity))
  have hbase : (∫⁻ x in A, J x) ≤ ∫⁻ x in U, J x :=
    lintegral_mono' (Measure.restrict_mono hsub' le_rfl) le_rfl
  simp only [single_vecNormSq]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine (setLIntegral_mono' hA (fun x hx ↦ translation_point f hf hp hr hh (hbuffer x hx))).trans ?_
  rw [lintegral_const_mul' _ _ hc, lintegral_add_left hJ]
  refine (mul_le_mul_right (add_le_add hbase hshift) _).trans_eq ?_
  change (2 * c) * (_ + _) = (4 * c) * _
  rw [← two_mul, ← mul_assoc, mul_right_comm (2 : ℝ≥0∞)]
  rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  rfl

end QuenchedIntermittency.FaceAverage
