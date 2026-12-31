module

public import IntermittentField.Ext.IncLower.Increment
public import QuenchedIntermittency.Ext.Inc.Direction
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Block.Remainders.Columns

/-!
# Directional lower increment comparison

Apply the *intermittent field* lower increment inequality to the signed projections of the coarse
face gradients, then average the resulting power inequality (sections/06-zero.tex:40).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace QuenchedIntermittency.Inc

private theorem qiinc_moment_le_of_root_le {p F I E : ℝ} (hp : 0 < p)
    (hF : 0 ≤ F) (hI : 0 ≤ I) (hE : 0 ≤ E)
    (h : ENNReal.ofReal (F ^ (1 / p)) ≤ ENNReal.ofReal (I ^ (1 / p)) + ENNReal.ofReal E) :
    F ≤ (2 : ℝ) ^ p * (I + E ^ p) := by
  have H := (ENNReal.rpow_le_rpow h hp.le).trans (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hF _) hp.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI _) hp.le,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.le,
    ENNReal.ofReal_rpow_of_nonneg hE hp.le,
    ← Real.rpow_mul hF, ← Real.rpow_mul hI, one_div_mul_cancel hp.ne',
    Real.rpow_one, Real.rpow_one, ← ENNReal.ofReal_add hI (Real.rpow_nonneg hE _),
    ← ENNReal.ofReal_mul (by positivity)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 H

/-- After averaging the directional comparison from Lemma 11.7 of *The intermittent field*, the
coarse face moment is bounded by the normalized increment moment and the remaining fine-scale error.
Both averages have constants independent of the radius, depth and solution. -/
theorem qiinc_averaged_lower_comparison (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ}, 2 ≤ p → ∃ c : ℝ, 0 < c ∧
      ∀ {u : Vec d → ℝ}, Continuous u →
      ∀ (n k : ℤ), 3 ≤ k → n + k ≤ -2 →
      ∀ {r : ℝ}, (3 : ℝ) ^ n ≤ r → r < (3 : ℝ) ^ (n + 1) →
      ∀ {E : ℝ}, 0 ≤ E →
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((k : ℝ) - 1) * (1 - 1 / p))) *
          (∑' s : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s : ℤ)) *
              (cellAvg (cellIndex d (n + 1 - s) (-2)) fun y ↦
                vecNorm (cubeFaceGrad (latticePt (n + 1 - s) y) (n + 1 - s) u) ^ p) ^
                (1 / p))) ≤ ENNReal.ofReal E →
      let S := cellIndex d (n + k) (-2)
      let w (y : S) := cubeFaceGrad (latticePt (n + k) y) (n + k) u
      let F := cellAvg S (fun y ↦ vecNorm (w y) ^ p)
      let I (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r • v) - u x| ^ p)
      (Integrable (fun v : USphere d ↦ I (WithLp.ofLp v.1)) (sphereProb d)) ∧
      c * F ≤ (2 : ℝ) ^ p *
        (r ^ (-p) * (∫ v : USphere d, I (WithLp.ofLp v.1) ∂sphereProb d) + E ^ p) ∧
      c * F ≤ (2 : ℝ) ^ p *
        (r ^ (-p) * ((d : ℝ)⁻¹ * ∑ a : Fin d, I (Pi.single a 1)) + E ^ p) := by
  obtain ⟨C, hC, hLower⟩ := faceGrad_le_increment_lib d hd
  refine ⟨C, hC, fun {p} hp ↦ ?_⟩
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  obtain ⟨cσ, hcσ, hσmom⟩ := qiinc_sphere_projectedCellAvg hd0 hp
  let cA : ℝ := ((d : ℝ) ^ (p / 2))⁻¹
  have hcA : 0 < cA := by positivity
  refine ⟨min cσ cA, lt_min hcσ hcA, fun {u} hu n k hk hnk {r} hr hr' {E} hE hT ↦ ?_⟩
  dsimp only
  let S := cellIndex d (n + k) (-2)
  let w (y : S) := cubeFaceGrad (latticePt (n + k) y) (n + k) u
  let F := cellAvg S (fun y ↦ vecNorm (w y) ^ p)
  let I (v : Vec d) := volumeAverage (cube 0 (-2)) (fun x ↦ |u (x + r • v) - u x| ^ p)
  let P (v : Vec d) := cellAvg S (fun y ↦ |vecDot v (w y)| ^ p)
  have hr0 := (zpow_pos (by norm_num : (0 : ℝ) < 3) n).trans_le hr
  have hS := finite_cellIndex d (n + k) (-2)
  have hF : 0 ≤ F := div_nonneg
    (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
  have hI (v : Vec d) : 0 ≤ I v := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hP (v : Vec d) : 0 ≤ P v := div_nonneg (finsum_nonneg fun _ ↦ by positivity) (by positivity)
  have hnorm (v : Vec d) :
      volumeAverage (cube 0 (-2)) (fun x ↦ |(u (x + r • v) - u x) / r| ^ p) = r ^ (-p) * I v := by
    simp only [I, volumeAverage, Real.rpow_neg hr0.le]
    simp_rw [abs_div, abs_of_pos hr0, Real.div_rpow (abs_nonneg _) hr0.le, div_eq_mul_inv]
    rw [integral_mul_const]
    ring
  have hpoint (v : Vec d) (hv : vecNorm v = 1) :
      P v ≤ (2 : ℝ) ^ p * (r ^ (-p) * I v + E ^ p) := by
    have H := hLower u hu.continuousOn n k hk hnk r hr hr' v hv p hp
    rw [hnorm] at H
    exact qiinc_moment_le_of_root_le hp0 (hP v) (mul_nonneg (by positivity) (hI v)) hE
      (H.trans (add_le_add_right hT _))
  have hi := qiinc_integrable_directionalIncrement hd0 hp0.le hu r
  change Integrable (fun v : USphere d ↦ I (WithLp.ofLp v.1)) (sphereProb d) at hi
  refine ⟨hi, ?_, ?_⟩
  · have := isProbabilityMeasure_sphereProb hd0
    obtain ⟨hiP, hIntegral⟩ := hσmom hS w
    have hm := integral_mono hiP (((hi.const_mul (r ^ (-p))).add
      (integrable_const (E ^ p))).const_mul ((2 : ℝ) ^ p))
      (fun v ↦ hpoint (WithLp.ofLp v.1) (mem_sphere_zero_iff_norm.1 v.property))
    change (∫ v : USphere d, P (WithLp.ofLp v.1) ∂sphereProb d) ≤ _ at hm
    rw [show (∫ v : USphere d, P (WithLp.ofLp v.1) ∂sphereProb d) = cσ * F from hIntegral,
      integral_const_mul] at hm
    simp only [Pi.add_apply] at hm
    rw [integral_add (f := fun v : USphere d ↦ r ^ (-p) * I (WithLp.ofLp v.1))
      (g := fun _ ↦ E ^ p) (hi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF).trans hm
  · have hA := qiinc_axes_projectedCellAvg hp hS w
    have hAF : cA * F ≤ (d : ℝ)⁻¹ * ∑ a : Fin d, P (Pi.single a 1) := by
      refine (mul_le_mul_of_nonneg_left hA hcA.le).trans_eq ?_
      change cA * ((d : ℝ) ^ (p / 2 - 1) * ∑ a : Fin d, P (Pi.single a 1)) = _
      dsimp only [cA]
      rw [← mul_assoc, ← Real.rpow_neg hdR.le, ← Real.rpow_add hdR,
        show -(p / 2) + (p / 2 - 1) = -1 by ring, Real.rpow_neg_one]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hF).trans (hAF.trans ?_)
    calc
      _ ≤ (d : ℝ)⁻¹ * ∑ a : Fin d, (2 : ℝ) ^ p *
          (r ^ (-p) * I (Pi.single a 1) + E ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hpoint _ (bkrem_vecNorm_single a))
          (inv_nonneg.2 hdR.le)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

end QuenchedIntermittency.Inc
