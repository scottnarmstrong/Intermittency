module

public import LagrangianIntermittency.Ext.Floor.BadScales.Local
import LagrangianIntermittency.ABK5.QTail.Tail

/-! # Tails of the truncated site tests

The derivative tail is the AZ unit-shell tail transported by scaling.
The good-cube test uses the two ABK moment inputs through the tail bound of the good event. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- The paper's small-intermittency rate is bounded by the inverse intensity. -/
theorem floorBad_rate_le_inv {γ : ℝ} (hγ : 0 < γ) :
    (γ * (1 + |Real.log γ|) ^ 6)⁻¹ ≤ γ⁻¹ := by
  apply inv_anti₀ hγ
  exact le_mul_of_one_le_right hγ.le (one_le_pow₀ (by linarith [abs_nonneg (Real.log γ)]))

/-- The good-cube portion of the site test uses the same regularity calibration
as the ABK local good event. -/
theorem floorBad_goodCube_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₁ Cmin : ℝ, 0 < γ₁ ∧ 0 < Cmin ∧
    ∀ Cgood : ℝ, Cmin ≤ Cgood → ∃ Cfl cG : ℝ, 0 < Cfl ∧ 0 < cG ∧
    ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ γ₁ →
    ∀ (δ : ℝ), δ ∈ Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2)) (1 / 4) →
    ∀ (i : ℤ) (z : Vec d),
    (Cutoff.cutoffSampleLaw M).toMeasure.real (goodCubeEvent M Cgood i z δ)ᶜ ≤
      2 * Real.exp (-(cG * δ ^ 2 * (M.gamma * (1 + |Real.log M.gamma|) ^ 6)⁻¹)) := by
  obtain ⟨γ₁, Cmin, hγ₁, hCmin, h⟩ := llqtail_package d hd cstar hcstar
  refine ⟨γ₁, Cmin, hγ₁, hCmin, fun Cgood hCgood ↦ ?_⟩
  obtain ⟨Cfl, cG, hCfl, hcG, hQ⟩ := h Cgood hCgood 1 one_pos
  refine ⟨Cfl, cG, hCfl, hcG, fun M hcs hg δ hδ i z ↦ ?_⟩
  have hγ := M.shellPrefix.gamma_pos
  have hlog : 0 < |Real.log M.gamma| :=
    abs_pos.2 (Real.log_neg hγ ((M.shellPrefix.gamma_le_quarter.trans_lt (by norm_num)))).ne
  have hr : (M.gamma * (1 + |Real.log M.gamma|) ^ 6)⁻¹ ≤
      M.gamma⁻¹ * |Real.log M.gamma| ^ (-6 : ℤ) := by
    rw [zpow_neg, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hlog.le (by linarith) 6)) (inv_nonneg.2 hγ.le)
  have hc : ENNReal.ofReal (2 * Real.exp
      (-(cG * δ ^ 2 * (M.gamma * (1 + |Real.log M.gamma|) ^ 6)⁻¹))) =
      2 * ENNReal.ofReal (Real.exp (-(cG * δ ^ 2 * (M.gamma * (1 + |Real.log M.gamma|) ^ 6)⁻¹))) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1
  rw [hc]
  refine (measure_mono (Set.compl_subset_compl.2
    (Set.inter_subset_left : qEvent M Cgood 1 i z δ ⊆ _))).trans ((hQ M hcs hg δ hδ i z).trans ?_)
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [mul_assoc (cG * δ ^ 2)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

private theorem floorBad_short_tail (M : ABKModel d) (γ b₀ δ₀ : ℝ) (hγ : 0 < γ)
    (hmodel : M.gamma = γ) (hsmall : γ ≤ 1 / 32)
    (hθ : 1 ≤ b₀ * δ₀ * (Real.sqrt γ)⁻¹) (i : ℤ) (z : Vec d) (l : ℕ) :
    (Cutoff.cutoffSampleLaw M).toMeasure.real
      {ω | b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8) <
        floorCharge M i (i + l) (by omega) z ω.1} ≤
      Real.exp (-((b₀ * δ₀) ^ 2 * γ⁻¹ * (3 : ℝ) ^ ((5 / 4 : ℝ) * l))) := by
  let θ := b₀ * δ₀ * (Real.sqrt γ)⁻¹
  let t := θ * (3 : ℝ) ^ ((7 / 8 - γ) * (l : ℝ))
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have ht : 1 ≤ t := le_mul_of_one_le_right (by linarith only [hθ])
    (Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith only [hsmall]) hl)) |>.trans' hθ
  have hscale : (3 : ℝ) ^ ((M.gamma - 1) * (((i + (l : ℤ) : ℤ) : ℝ) - (i : ℝ))) * t =
      θ * (3 : ℝ) ^ (-(l : ℝ) / 8) := by
    dsimp only [t]
    rw [hmodel, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, mul_left_comm, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hpow : (3 : ℝ) ^ ((5 / 4 : ℝ) * l) ≤ ((3 : ℝ) ^ ((7 / 8 - γ) * (l : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((7 / 8 - γ) * (l : ℝ))) 2,
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hγ' : (5 / 4 : ℝ) ≤ 2 * (7 / 8 - γ) := by linarith
    have := mul_le_mul_of_nonneg_right hγ' hl
    push_cast
    linarith
  have hθsq : θ ^ 2 = (b₀ * δ₀) ^ 2 * γ⁻¹ := by
    dsimp only [θ]
    rw [mul_pow, inv_pow, Real.sq_sqrt hγ.le]
  have hsq : (b₀ * δ₀) ^ 2 * γ⁻¹ * (3 : ℝ) ^ ((5 / 4 : ℝ) * l) ≤ t ^ 2 := by
    calc
      _ = θ ^ 2 * (3 : ℝ) ^ ((5 / 4 : ℝ) * l) := by rw [hθsq]
      _ ≤ θ ^ 2 * ((3 : ℝ) ^ ((7 / 8 - γ) * (l : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = t ^ 2 := (mul_pow _ _ _).symm
  have h := floorCharge_gaussian_tail M i (i + l) (by omega) z t ht
  change _ ≤ _ at h
  rw [hscale] at h
  let E : Set (ℤ → ShellField d) := {ω | θ * (3 : ℝ) ^ (-(l : ℝ) / 8) <
    floorCharge M i (i + l) (by omega) z ω}
  change (Cutoff.cutoffSampleLaw M).toMeasure.real
    ((Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d) ⁻¹' E) ≤ _
  rw [Provider.Stream.measureReal_preimage_val_cutoffSampleLaw]
  exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).1 h).trans
    (Real.exp_le_exp.2 (neg_le_neg hsq))

/-- A common tail at every relative scale of a truncated site test. -/
theorem floorBad_site_measure (M : ABKModel d) (Cgood b₀ δ₀ γ a : ℝ)
    (hγ : 0 < γ) (hmodel : M.gamma = γ) (hsmall : γ ≤ 1 / 32)
    (hθ : 1 ≤ b₀ * δ₀ * (Real.sqrt γ)⁻¹)
    (ha : 0 < a) (haD : 2 * a ≤ (b₀ * δ₀) ^ 2) (i : ℤ) (r : ℕ) (z : Vec d)
    (l : ℕ) :
    let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
    Real.log 3 ≤ a * Mγ →
    (Cutoff.cutoffSampleLaw M).toMeasure.real (goodCubeEvent M Cgood i z δ₀)ᶜ ≤
      2 * Real.exp (-(2 * a * Mγ)) →
    (Cutoff.cutoffSampleLaw M).toMeasure.real (floorBad_site M Cgood δ₀ b₀ γ i r z l) ≤
      Real.exp (-(a * Mγ * (3 : ℝ) ^ ((5 / 4 : ℝ) * l))) := by
  intro Mγ hlog hG
  by_cases hl : l ≤ r
  · rw [floorBad_site, dite_eq_left hl]
    have hshort := floorBad_short_tail M γ b₀ δ₀ hγ hmodel hsmall hθ i z l
    have hA : 2 * a * Mγ ≤ (b₀ * δ₀) ^ 2 * γ⁻¹ :=
      (mul_le_mul_of_nonneg_left (floorBad_rate_le_inv hγ) (by positivity)).trans
        (mul_le_mul_of_nonneg_right haD (by positivity))
    have hD := hshort.trans (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (3 : ℝ) ^ ((5 / 4 : ℝ) * l)))))
    by_cases hz : l = 0
    · subst l
      simp only [ite_true, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hD ⊢
      refine (measureReal_union_le _ _).trans ?_
      calc
        _ ≤ 3 * Real.exp (-(2 * a * Mγ)) := by linarith only [hD, hG]
        _ ≤ _ := by
          nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith only [hlog])
    · rw [ite_eq_right hz, Set.union_empty]
      refine hD.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      have hM : 0 ≤ Mγ := by dsimp [Mγ]; positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith only [ha, hM, mul_nonneg ha.le hM]) (by positivity)
  · rw [floorBad_site, dite_eq_right hl, measureReal_empty]
    exact (Real.exp_pos _).le

end

end LagrangianIntermittency
