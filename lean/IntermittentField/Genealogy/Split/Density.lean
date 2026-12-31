module

public import IntermittentField.Genealogy.Config.Tiles
import IntermittentField.Genealogy.Config.Law
import IntermittentField.Genealogy.Descent.Strip
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # Density comparison `U` vs `U^♯` (Lemma 9.2, Step 5, 06:93-95)

A random point `U` whose law has density at most `K |□_{s-2}|⁻¹` (`hdens` form) is compared with `U^♯ = gnsplitU`,
uniform on the good set `𝖦` (the union of the core balls of the tiles of `□_{s-2}`): with
`ε_♯ = gnsplitEps d h = 1 - (1 - 2·3^{-h})^d`, the density of `U` is at most `K (1 - ε_♯)` times that of `U^♯` on `𝖦`
(`gnsplit_density_compare`), `P[U ∉ 𝖦] ≤ K ε_♯`, and so `∫ F dμ ≤ K (1 - ε_♯) ∫ F d(U^♯) + K ε_♯ sup
F` for every measurable `0 ≤ F ≤ C` (`gnsplit_integral_compare`). Also `ε_♯ → 0` as `h → ∞` (`gnsplitEps_tendsto`).
The paper's constant `K (1-ε_♯)` is at most `K`. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {lp h s : ℤ}

/-- `ε_♯ = 1 - (1 - 2·3^{-h})^d`, the relative volume of the part of a tile outside its core. -/
@[expose] noncomputable def gnsplitEps (d : ℕ) (h : ℤ) : ℝ := 1 - (1 - 2 * (3 : ℝ) ^ (-h)) ^ d

private theorem gn_q_pos (hh : 1 ≤ h) : 0 < 1 - 2 * (3 : ℝ) ^ (-h) ∧ 1 - 2 * (3 : ℝ) ^ (-h) ≤ 1 := by
  have h3 : (3 : ℝ) ^ (-h) ≤ 1 / 3 := by
    have := zpow_le_zpow_right₀ (a := (3 : ℝ)) (by norm_num) (show -h ≤ -1 by omega)
    simpa [zpow_neg_one] using this
  have : (0 : ℝ) < 3 ^ (-h) := zpow_pos (by norm_num) _
  constructor <;> linarith

/-- `0 ≤ ε_♯ < 1` for `h ≥ 1`. -/
theorem gnsplitEps_mem (hh : 1 ≤ h) : 0 ≤ gnsplitEps d h ∧ gnsplitEps d h < 1 := by
  obtain ⟨h1, h2⟩ := gn_q_pos hh
  unfold gnsplitEps
  exact ⟨by linarith [pow_le_one₀ h1.le h2 (n := d)], by linarith [pow_pos h1 d]⟩

/-- `ε_♯ → 0` as the block length `h → ∞`. -/
theorem gnsplitEps_tendsto {h : ℕ → ℤ} (hh : Tendsto (fun N ↦ (h N : ℝ)) atTop atTop) :
    Tendsto (fun N ↦ gnsplitEps d (h N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ (3 : ℝ) ^ (-h N)) atTop (𝓝 0) := by
    have := (tendsto_rpow_atBot_of_base_gt_one (3 : ℝ) (by norm_num)).comp (tendsto_neg_atTop_atBot.comp hh)
    refine this.congr fun N ↦ ?_
    simp only [Function.comp_apply, ← Real.rpow_intCast, Int.cast_neg]
  have h2 : Tendsto (fun N ↦ 1 - (1 - 2 * (3 : ℝ) ^ (-h N)) ^ d) atTop (𝓝 (1 - (1 - 2 * 0) ^ d)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub (h1.const_mul 2)).pow d)
  simpa [gnsplitEps] using h2

/-- **Density comparison, Step 5 of Lemma 9.2 (06:93-95).** If the law `μ` of `U` has density at most `K |□_{s-2}|⁻¹`
on `□_{s-2}`, then on the good set `𝖦` it is at most `K (1 - ε_♯)` times the law of `U^♯`, and the mass of `μ` outside
`𝖦` is at most `K ε_♯`. -/
theorem gnsplit_density_compare {μ : Measure (Vec d)} {K : ℝ} (hK : 0 ≤ K) (hh : 1 ≤ h) (hs : lp + h ≤ s - 2)
    (hdens : μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube 0 (s - 2))) :
    μ.restrict (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)) ≤
      ENNReal.ofReal (K * (1 - gnsplitEps d h)) • gnsplitU d lp h s ∧
    μ (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ))ᶜ ≤
      ENNReal.ofReal (K * gnsplitEps d h) := by
  obtain ⟨hU, hGm, hGc⟩ := gnsplitU_eq_restrict (d := d) (lp := lp) hs
  set G := ⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ) with hG
  obtain ⟨hq0, hq1⟩ := gn_q_pos hh
  set q : ℝ := (1 - 2 * (3 : ℝ) ^ (-h)) ^ d with hq
  have hqpos : 0 < q := pow_pos hq0 d
  have hε : 1 - gnsplitEps d h = q := by simp [gnsplitEps, hq]
  have hρ := gnsplitCore_pos (lp := lp) hh
  set W : ℝ := (3 : ℝ) ^ ((d : ℤ) * (s - 2)) with hW
  have hW0 : 0 < W := by positivity
  -- the constants
  set b : ℝ := ((3 : ℝ) ^ (lp + h)) ^ d with hb
  have hb0 : 0 < b := by positivity
  set A : ℝ := (3 : ℝ) ^ (d * (s - 2 - (lp + h)).toNat) with hA
  have hA0 : 0 < A := by positivity
  have hAb : A * b = W := by
    rw [hA, hb, hW, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]
    ring
  have ha : (2 * gnsplitCore lp h) ^ d = b * q := by
    rw [hb, hq, ← mul_pow]
    congr 1
    unfold gnsplitCore
    rw [zpow_neg, zpow_add₀ (by norm_num)]
    have : (0 : ℝ) < 3 ^ h := zpow_pos (by norm_num) _
    field_simp
  have hN : ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℕ) : ℝ≥0∞) = ENNReal.ofReal A := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow (by omega), hA, ENNReal.ofReal_pow (by norm_num)]
    simp
  have hvb : volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)) = ENNReal.ofReal (b * q) := by
    simp [Real.volume_pi_ball _ hρ, ha]
  have hc : ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
      (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹ = ENNReal.ofReal (W * q)⁻¹ := by
    rw [hN, hvb, ← ENNReal.ofReal_inv_of_pos hA0, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← hAb]
    congr 1
    field_simp
  rw [hc] at hU
  have hvolc : volume (cube (0 : Vec d) (s - 2)) = ENNReal.ofReal W := by
    rw [gndesc_strip_volume_cube, ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul, hW]
    congr 2
    ring
  have hWinv : K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2))) = K * W⁻¹ := by rw [zpow_neg]
  rw [hWinv] at hdens
  have hvG : volume G = ENNReal.ofReal (W * q) := by
    have h1 := (gnsplitU_isProbabilityMeasure (d := d) hh hs).measure_univ
    rw [hU, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul] at h1
    calc volume G = (ENNReal.ofReal (W * q)) * (ENNReal.ofReal (W * q)⁻¹ * volume G) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity)]; simp
      _ = _ := by rw [h1, mul_one]
  refine ⟨?_, ?_⟩
  · refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [hε, Measure.restrict_apply hS, Measure.smul_apply, hU, Measure.smul_apply, Measure.restrict_apply hS,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine (hdens _).trans ?_
    rw [Measure.smul_apply, Measure.restrict_apply (hS.inter hGm), smul_eq_mul]
    refine mul_le_mul' (le_of_eq ?_) (measure_mono Set.inter_subset_left)
    congr 1
    field_simp
  · have hGc' : MeasurableSet Gᶜ := hGm.compl
    refine (hdens _).trans ?_
    rw [Measure.smul_apply, Measure.restrict_apply hGc', smul_eq_mul]
    have : volume (Gᶜ ∩ cube (0 : Vec d) (s - 2)) = ENNReal.ofReal (W - W * q) := by
      rw [Set.inter_comm, ← Set.sdiff_eq, measure_sdiff hGc hGm.nullMeasurableSet (by rw [hvG]; simp), hvolc, hvG,
        ENNReal.ofReal_sub _ (by positivity)]
    rw [this, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congr_arg _ ?_)
    unfold gnsplitEps
    field_simp
    ring

/-- **Integral comparison.** For a measurable `F` with `0 ≤ F ≤ C`, `∫ F dμ ≤ K (1 - ε_♯) ∫ F d(U^♯) + K ε_♯ C`
(the last display of Lemma 9.2, with `F(u) = (π_u f - π f)²` and `C = 4 sup |f|²`). -/
theorem gnsplit_integral_compare {μ : Measure (Vec d)} {K : ℝ} (hK : 0 ≤ K) (hh : 1 ≤ h) (hs : lp + h ≤ s - 2)
    (hdens : μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) • volume.restrict (cube 0 (s - 2)))
    {F : Vec d → ℝ} (hF : Measurable F) {C : ℝ} (hF0 : ∀ u, 0 ≤ F u) (hFC : ∀ u, F u ≤ C) :
    ∫ u, F u ∂μ ≤ K * (1 - gnsplitEps d h) * ∫ u, F u ∂gnsplitU d lp h s + K * gnsplitEps d h * C := by
  obtain ⟨h1, h2⟩ := gnsplit_density_compare hK hh hs hdens
  obtain ⟨hU, hGm, -⟩ := gnsplitU_eq_restrict (d := d) (lp := lp) (h := h) hs
  set G := ⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ) with hG
  obtain ⟨he0, he1⟩ := gnsplitEps_mem (d := d) hh
  have hC : 0 ≤ C := (hF0 0).trans (hFC 0)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (hdens Set.univ) ?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      gndesc_strip_volume_cube]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hint : ∀ ν : Measure (Vec d), IsFiniteMeasure ν → Integrable F ν := fun ν _ ↦
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 u)]; exact hFC u)
  have := gnsplitU_isProbabilityMeasure (d := d) hh hs
  have := Measure.smul_finite (gnsplitU d lp h s) (ENNReal.ofReal_ne_top (r := K * (1 - gnsplitEps d h)))
  have hsplit := integral_add_compl hGm (hint μ hfin)
  have hA : ∫ u in G, F u ∂μ ≤ K * (1 - gnsplitEps d h) * ∫ u, F u ∂gnsplitU d lp h s := by
    have hle := integral_mono_measure h1 (Eventually.of_forall hF0) (hint _ inferInstance)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by nlinarith)] at hle
    exact hle
  have hB : ∫ u in Gᶜ, F u ∂μ ≤ K * gnsplitEps d h * C := by
    have : ∫ u in Gᶜ, F u ∂μ ≤ ∫ u in Gᶜ, C ∂μ :=
      integral_mono (hint _ inferInstance) (integrable_const _) hFC
    refine this.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq (ENNReal.toReal_ofReal (by positivity))
  linarith
end IntermittentField
