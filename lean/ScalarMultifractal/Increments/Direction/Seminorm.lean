module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import LagrangianIntermittency.Floor.Range.Cell
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.MeanInequalities
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular
import QuenchedIntermittency.Window.Lower.Main.Average

/-! # A dominant direction of an averaged directional moment

`sections/11-increments.tex:22-28` (proof of Lemma 11.1). For finitely many random vectors `W_i` the root `𝒩(ζ)` of
order `p` of the mean of the average of `|W_i · ζ|^p` is a seminorm. It is large at one of the coordinate vectors (the
paper averages over the sphere instead), and the Hahn–Banach theorem gives the direction. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace ScalarMultifractal

variable {Ω I : Type*} [Fintype I] {d : ℕ}

/-- The average over a finite family of the powers `|W_i · ζ|^p`. -/
private noncomputable def dirPower (W : I → Ω → Vec d) (p : ℝ) (ζ : Vec d) (ω : Ω) : ℝ :=
  (∑ i, |vecDot (W i ω) ζ| ^ p) / Fintype.card I

private theorem dirPower_nonneg (W : I → Ω → Vec d) (p : ℝ) (ζ : Vec d) (ω : Ω) : 0 ≤ dirPower W p ζ ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)

private theorem measurable_dirPower [MeasurableSpace Ω] {W : I → Ω → Vec d} (hW : ∀ i, Measurable (W i)) (p : ℝ)
    (ζ : Vec d) : Measurable (dirPower W p ζ) := by
  have h (i : I) : Measurable fun ω ↦ vecDot (W i ω) ζ :=
    Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp (hW i)).mul_const _
  unfold dirPower
  exact (Finset.measurable_sum _ fun i _ ↦ (h i).norm.pow_const p).div_const _

private theorem dirPower_smul (W : I → Ω → Vec d) (p c : ℝ) (ζ : Vec d) (ω : Ω) :
    dirPower W p (c • ζ) ω = |c| ^ p * dirPower W p ζ ω := by
  simp only [dirPower, vecDot_smul_right, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ← Finset.mul_sum, mul_div_assoc]

/-- Minkowski's inequality for the two averages. -/
private theorem root_integral_dirPower_add_le [MeasurableSpace Ω] {μ : Measure Ω} {W : I → Ω → Vec d}
    (hW : ∀ i, Measurable (W i))
    {p : ℝ} (hp : 1 ≤ p) (hi : ∀ ζ, Integrable (dirPower W p ζ) μ) (ζ ξ : Vec d) :
    (∫ ω, dirPower W p (ζ + ξ) ω ∂μ) ^ (1 / p) ≤
      (∫ ω, dirPower W p ζ ω ∂μ) ^ (1 / p) + (∫ ω, dirPower W p ξ ω ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv : 0 ≤ 1 / p := by positivity
  have hr {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]
  let g (ζ : Vec d) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (dirPower W p ζ ω) ^ (1 / p)
  have hg (ζ : Vec d) : ∫⁻ ω, g ζ ω ^ p ∂μ = ENNReal.ofReal (∫ ω, dirPower W p ζ ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi ζ) (.of_forall fun ω ↦ dirPower_nonneg W p ζ ω)]
    simp only [g, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hgm (ζ : Vec d) : AEMeasurable (g ζ) μ :=
    ((measurable_dirPower hW p ζ).ennreal_ofReal.pow_const _).aemeasurable
  have hadd (ω : Ω) : g (ζ + ξ) ω ≤ (g ζ + g ξ) ω := by
    have h := QuenchedIntermittency.Window.qiwinlowB_average_rpow_le hp
      (fun i ↦ |vecDot (W i ω) (ζ + ξ)| ^ p) (fun i ↦ |vecDot (W i ω) ζ| ^ p) (fun i ↦ |vecDot (W i ω) ξ| ^ p)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity) fun i ↦ by
        rw [hr (abs_nonneg _), hr (abs_nonneg _), hr (abs_nonneg _), vecDot_add_right]
        exact abs_add_le _ _
    simp only [g, Pi.add_apply, ENNReal.ofReal_rpow_of_nonneg (dirPower_nonneg W p _ ω) hinv]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (dirPower_nonneg W p _ ω) _)
      (Real.rpow_nonneg (dirPower_nonneg W p _ ω) _)]
    exact ENNReal.ofReal_le_ofReal h
  have h := (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hadd ω) hp0.le) hinv).trans
    (ENNReal.lintegral_Lp_add_le (hgm ζ) (hgm ξ) hp)
  have h0 (ζ : Vec d) : 0 ≤ ∫ ω, dirPower W p ζ ω ∂μ := integral_nonneg fun ω ↦ dirPower_nonneg W p ζ ω
  rw [hg, hg, hg, ENNReal.ofReal_rpow_of_nonneg (h0 _) hinv, ENNReal.ofReal_rpow_of_nonneg (h0 _) hinv,
    ENNReal.ofReal_rpow_of_nonneg (h0 _) hinv, ← ENNReal.ofReal_add (Real.rpow_nonneg (h0 _) _)
      (Real.rpow_nonneg (h0 _) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg (h0 _) _) (Real.rpow_nonneg (h0 _) _))).1 h

/-- A seminorm which is at least `m > 0` at a coordinate vector is at least `m |f · ζ|` for a unit vector
`f`. -/
private theorem exists_unit_le_of_sublinear {N : Vec d → ℝ} (hsmul : ∀ (c : ℝ) ζ, N (c • ζ) = |c| * N ζ)
    (hadd : ∀ ζ ξ, N (ζ + ξ) ≤ N ζ + N ξ) {m : ℝ} (hm : 0 < m) {i : Fin d}
    (hi : m ≤ N (Pi.single i 1)) : ∃ f : Vec d, vecNorm f = 1 ∧ ∀ ζ, m * |vecDot f ζ| ≤ N ζ := by
  have hx : (Pi.single i (1 : ℝ) : Vec d) ≠ 0 := by simp
  obtain ⟨a, ha, haN⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton (Pi.single i 1 : Vec d) (N (Pi.single i 1)) hx) N
    (fun c hc ζ ↦ by rw [hsmul, abs_of_pos hc]) hadd (by
      rintro ⟨x, hxs⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxs
      refine (LinearPMap.mkSpanSingleton'_apply _ _ _ c hxs).trans_le ?_
      rw [smul_eq_mul, RingHom.id_apply, hsmul]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (hm.le.trans hi))
  have hai : a (Pi.single i 1) = N (Pi.single i 1) := by
    have h := ha ⟨Pi.single i 1, Submodule.mem_span_singleton_self _⟩
    exact h.trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ hx _)
  let v : Vec d := fun j ↦ a (Pi.single j 1)
  have hv (ζ : Vec d) : a ζ = vecDot v ζ := by
    conv_lhs => rw [← Finset.univ_sum_single ζ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Pi.single j (ζ j) : Vec d) = ζ j • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hvm : m ≤ vecNorm v := by
    refine (hi.trans (hai.symm.le.trans (le_abs_self _))).trans ?_
    exact QuenchedIntermittency.ShellQuadrupole.abs_apply_le_vecNorm v i
  have hv0 : 0 < vecNorm v := hm.trans_le hvm
  refine ⟨(vecNorm v)⁻¹ • v, ?_, fun ζ ↦ ?_⟩
  · rw [AnomalousScaling.TwoLevel.chain_vecNorm_smul, abs_of_pos (inv_pos.2 hv0), inv_mul_cancel₀ hv0.ne']
  · have habs : |vecDot v ζ| ≤ N ζ := by
      rw [← hv]
      refine abs_le'.2 ⟨haN ζ, ?_⟩
      have h := haN ((-1 : ℝ) • ζ)
      rwa [hsmul, map_smul, abs_neg, abs_one, one_mul, neg_one_smul] at h
    rw [vecDot_smul_left, abs_mul, abs_of_pos (inv_pos.2 hv0), ← mul_assoc]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans habs
    rw [← div_eq_mul_inv]
    exact (div_le_one hv0).2 hvm

/-- **A dominant direction.** If the mean of the average of `|W_i|^p` is finite and at least `s > 0`, there is a
unit vector `f` such that the root of the mean of the average of `|W_i · ζ|^p` is at least
`d^{-1/2} |f · ζ| s^{1/p}` for every `ζ`. -/
theorem exists_dominant_direction [MeasurableSpace Ω] {μ : Measure Ω} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {W : I → Ω → Vec d} (hW : ∀ i, Measurable (W i)) {s : ℝ} (hs0 : 0 < s)
    (hs : ENNReal.ofReal s ≤ ∫⁻ ω, ENNReal.ofReal ((∑ i, vecNorm (W i ω) ^ p) / Fintype.card I) ∂μ)
    (hfin : ∫⁻ ω, ENNReal.ofReal ((∑ i, vecNorm (W i ω) ^ p) / Fintype.card I) ∂μ ≠ ⊤) :
    ∃ f : Vec d, vecNorm f = 1 ∧ ∀ ζ : Vec d,
      Integrable (fun ω ↦ (∑ i, |vecDot (W i ω) ζ| ^ p) / Fintype.card I) μ ∧
      (Real.sqrt d)⁻¹ * s ^ (1 / p) * |vecDot f ζ| ≤
        (∫ ω, (∑ i, |vecDot (W i ω) ζ| ^ p) / Fintype.card I ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  let F (ω : Ω) : ℝ := (∑ i, vecNorm (W i ω) ^ p) / Fintype.card I
  have hF0 (ω : Ω) : 0 ≤ F ω :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hFm : Measurable F := (Finset.measurable_sum _ fun i _ ↦
    (Real.continuous_rpow_const hp0.le).measurable.comp
      (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable.comp (hW i))).div_const _
  have hFi : Integrable F μ := ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall hF0)).2 (lt_top_iff_ne_top.2 hfin)⟩
  have hsF : s ≤ ∫ ω, F ω ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (.of_forall hF0)] at hs
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hF0)).1 hs
  have hi (ζ : Vec d) : Integrable (dirPower W p ζ) μ := by
    refine (hFi.const_mul (vecNorm ζ ^ p)).mono' (measurable_dirPower hW p ζ).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (dirPower_nonneg W p ζ ω)]
    simp only [F, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
    rw [← Real.mul_rpow (vecNorm_nonneg _) (vecNorm_nonneg _), mul_comm (vecNorm ζ)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_vecDot_le_vecNorm_mul_vecNorm _ _) hp0.le
  let N (ζ : Vec d) : ℝ := (∫ ω, dirPower W p ζ ω ∂μ) ^ (1 / p)
  have hsmul (c : ℝ) (ζ : Vec d) : N (c • ζ) = |c| * N ζ := by
    simp only [N, dirPower_smul, integral_const_mul]
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun ω ↦ dirPower_nonneg W p ζ ω),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]
  -- one of the coordinate vectors
  have hsum : (d : ℝ) ^ (1 - p / 2) * ∫ ω, F ω ∂μ ≤ ∑ j : Fin d, ∫ ω, dirPower W p (Pi.single j 1) ω ∂μ := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun j _ ↦ hi _]
    refine integral_mono (hFi.const_mul _) (integrable_finsetSum _ fun j _ ↦ hi _) fun ω ↦ ?_
    simp only [F, dirPower, ← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := LagrangianIntermittency.lirange_vecNorm_rpow_le (W i ω) hp
    simp only [vecDot_comm (Pi.single _ _)] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hd0, show 1 - p / 2 + (p / 2 - 1) = 0 by ring, Real.rpow_zero, one_mul]
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (d : ℝ) ^ (-(p / 2)) * s ≤ ∫ ω, dirPower W p (Pi.single j 1) ω ∂μ := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    by_contra! hcon
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j (_ : j ∈ Finset.univ) ↦ hcon j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      show (d : ℝ) * (d : ℝ) ^ (-(p / 2)) = (d : ℝ) ^ (1 - p / 2) by
        rw [sub_eq_add_neg, Real.rpow_add hd0, Real.rpow_one]] at h
    exact absurd (hsum.trans_lt h) (not_lt.2 (mul_le_mul_of_nonneg_left hsF (by positivity)))
  have hm : (Real.sqrt d)⁻¹ * s ^ (1 / p) ≤ N (Pi.single j 1) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hj (by positivity))
    rw [Real.mul_rpow (by positivity) hs0.le, ← Real.rpow_mul hd0.le,
      show -(p / 2) * (1 / p) = -(1 / 2) by field_simp, Real.rpow_neg hd0.le, ← Real.sqrt_eq_rpow]
  obtain ⟨f, hf, hfN⟩ := exists_unit_le_of_sublinear hsmul
    (root_integral_dirPower_add_le hW (by linarith) hi) (by positivity) hm
  exact ⟨f, hf, fun ζ ↦ ⟨hi ζ, hfN ζ⟩⟩

end ScalarMultifractal
