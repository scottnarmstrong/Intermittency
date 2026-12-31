module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.boundedCellError
import AnomalousScaling.Exports.ABKInputsP3
import QuenchedIntermittency.Ext.Upd.Annulus.CellAggregation
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Annulus.WeightedLayers
import QuenchedIntermittency.Ext.UpdB.Shells.DeepLayers

/-! # The cell tail for divergence-form shells

Step C2(i) of `sections/13-bshells.tex` (lines 296–297). The deterministic part of the layers is
linear in the depth, so the depth can be of the order of the square of the normalized threshold.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- The choice of the depth `⌊K² / (C₆ M²)⌋` for the threshold `K √γ`. -/
private theorem square_depth_conditions {H C C₆ K M γ : ℝ} (hCH : 1 ≤ C * H)
    (hC₆ : C₆ = 16 * (C * H)) (hM : 1 ≤ M) (hγ : 0 < γ)
    (hK : 2 * C₆ * M ≤ K) (hK' : K ≤ γ ^ (-(1 / 2 : ℝ))) :
    let l := ⌊K ^ 2 / (C₆ * M ^ 2)⌋
    let L := l.toNat
    2 ≤ L ∧ (L : ℤ) = l ∧ 2 * γ * L ≤ 1 ∧ ((L : ℝ) + 1) * γ ≤ 1 ∧
      C * H * M ^ 2 * ((L : ℝ) + 1) ≤ K ^ 2 / 4 := by
  intro l L
  let v := K ^ 2 / (C₆ * M ^ 2)
  have hC₆₁ : 16 ≤ C₆ := by rw [hC₆]; linarith only [hCH]
  have hM₂ : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hbase : 0 < C₆ * M ^ 2 := by positivity
  have hKsq : (2 * C₆ * M) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hK 2
  have hv : 2 ≤ v := by
    apply (le_div_iff₀ hbase).2
    refine le_trans ?_ hKsq
    have : 2 * (C₆ * M ^ 2) ≤ 4 * C₆ * (C₆ * M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC₆₁]) hbase.le
    linarith only [this]
  have hl : (2 : ℤ) ≤ l := Int.le_floor.mpr (by exact_mod_cast hv)
  have hlL : (L : ℤ) = l := Int.toNat_of_nonneg (by omega)
  have hLv : (L : ℝ) ≤ v := by
    have hh : (l : ℝ) ≤ v := Int.floor_le v
    simpa only [← hlL, Int.cast_natCast] using hh
  have hK₀ : 0 < K := (by positivity : 0 < 2 * C₆ * M).trans_le hK
  have hKγ : K ^ 2 * γ ≤ 1 := by
    have h := pow_le_pow_left₀ hK₀.le hK' 2
    rw [← Real.rpow_mul_natCast hγ.le] at h
    norm_num [Real.rpow_neg_one] at h
    exact (mul_le_mul_of_nonneg_right h hγ.le).trans_eq (inv_mul_cancel₀ hγ.ne')
  have hvK : 16 * v ≤ K ^ 2 := by
    have h : C₆ * M ^ 2 * v = K ^ 2 := by dsimp only [v]; field_simp
    rw [← h]
    exact mul_le_mul_of_nonneg_right
      (hC₆₁.trans (le_mul_of_one_le_right (by linarith only [hC₆₁]) hM₂)) (by linarith only [hv])
  have hvγ : 16 * v * γ ≤ 1 := (mul_le_mul_of_nonneg_right hvK hγ.le).trans hKγ
  have hLγ := mul_le_mul_of_nonneg_right hLv hγ.le
  have h2γ := mul_le_mul_of_nonneg_right hv hγ.le
  refine ⟨by omega, hlL, ?_, ?_, ?_⟩
  · nlinarith only [hvγ, hLγ, h2γ, hγ]
  · nlinarith only [hvγ, hLγ, h2γ, hγ]
  · have hL₂ : (L : ℝ) + 1 ≤ 2 * v := by linarith only [hLv, hv]
    have hCH₀ : 0 < C * H := zero_lt_one.trans_le hCH
    calc
      _ ≤ C * H * M ^ 2 * (2 * v) := by gcongr
      _ = K ^ 2 / 8 := by
        dsimp only [v]
        rw [hC₆]
        field_simp [hCH₀.ne']
        rw [show C * H * 2 * 8 = 16 * (C * H) by ring, mul_div_cancel_right₀ _ hCH₀.ne']
      _ ≤ _ := by linarith only [sq_nonneg K]

/-- Step C2(i): the concentrated cell tail, with the depth quadratic in the threshold. -/
theorem divForm_boundedCellError_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₃ C₆ C₇ c₂ c₅ : ℝ,
      1 ≤ C₃ ∧ 1 ≤ C₆ ∧ 1 ≤ C₇ ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧ 0 < c₅ ∧ c₅ ≤ 1 ∧
      ∀ M1 : ℝ, 0 < M1 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
          ∀ (z : Vec d) (n : ℤ) (K : ℝ), C₇ * (1 + M1) ≤ K → K ≤ γ ^ (-(1 / 2 : ℝ)) →
            M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} ≤
              ENNReal.ofReal (C₃ * Real.exp (-(c₂ * K ^ 2 *
                (3 : ℝ) ^ ((d : ℤ) * ⌊K ^ 2 / (C₆ * (1 + M1) ^ 2)⌋))) +
                  2 * Real.exp (-(c₅ / γ))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, g, hC, hg, hresp⟩ := ae_layerResponse_le d hd hc
  obtain ⟨B, a, b, t₀, g', hB, ha, hb, ht₀, hg', hlayer⟩ := layer_union_tail d hc.1
  obtain ⟨H, hH, hgrowth⟩ := weighted_layer_growth
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCH : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le hC hH
  let C₆ := 16 * (C * H)
  let c₂ := min 1 (b / (8 * C))
  let a' := a / 2
  let B' := B * a'⁻¹
  let c₅ := min 1 (a' / 2)
  let C₇ := max (2 * C₆) (1 + 8 * C * t₀)
  have ha' : 0 < a' := by dsimp only [a']; positivity
  have hB' : 0 ≤ B' := mul_nonneg (zero_le_one.trans hB) (inv_nonneg.2 ha'.le)
  have hC₆ : 1 ≤ C₆ := by dsimp only [C₆]; linarith only [hCH]
  have hc₂ : 0 < c₂ := lt_min one_pos (by positivity)
  have hc₅ : 0 < c₅ := lt_min one_pos (by positivity)
  have hC₇ : 1 ≤ C₇ := le_trans (by linarith only [hC₆]) (le_max_left _ _)
  refine ⟨B, C₆, C₇, c₂, c₅, hB, hC₆, hC₇, hc₂, min_le_left _ _, hc₅, min_le_left _ _, ?_⟩
  intro M1 hM1
  let F := (a' / 2)⁻¹ + B' + 1
  have hF : 0 < F := by dsimp only [F]; positivity
  let γ₀ := min g (min g' (min (1 / 256) (min ((C * (1 + M1))⁻¹ ^ 2) (F⁻¹ ^ 3))))
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγ₀' M hM hrot hdiv z n K hK hK'
  simp only [γ₀, le_min_iff] at hγ₀'
  obtain ⟨hγg, hγg', hγ₁, hγs, hγF⟩ := hγ₀'
  have hM₁ : 1 ≤ 1 + M1 := by linarith only [hM1]
  have hK₁ : C₇ ≤ K := (le_mul_of_one_le_right (zero_le_one.trans hC₇) hM₁).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le (hC₇.trans hK₁)
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hC₇.trans hK₁]
  have hKmin : 2 * C₆ * (1 + M1) ≤ K :=
    (mul_le_mul_of_nonneg_right (le_max_left (2 * C₆) _) (by positivity)).trans hK
  obtain ⟨hL, hLcast, hLγ, hLγ', hD⟩ := square_depth_conditions hCH rfl hM₁ hγ hKmin hK'
  let L := (⌊K ^ 2 / (C₆ * (1 + M1) ^ 2)⌋ : ℤ).toNat
  have hscale : C * M1 * Real.sqrt γ ≤ 1 := by
    have hp : 0 < C * (1 + M1) := by positivity
    have hs := Real.sqrt_le_sqrt hγs
    rw [Real.sqrt_sq (inv_nonneg.2 hp.le)] at hs
    calc
      _ ≤ C * (1 + M1) * (C * (1 + M1))⁻¹ := by
        refine mul_le_mul ?_ hs (Real.sqrt_nonneg _) hp.le
        exact mul_le_mul_of_nonneg_left (by linarith only) hC₀.le
      _ = 1 := mul_inv_cancel₀ hp.ne'
  let Q := originCube d n
  let s : ℝ := L + 1
  have hs₁ : 1 ≤ s := by dsimp only [s]; linarith only [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  let f (j : ℕ) := ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2
  let w (i : ℕ) : ℝ≥0∞ := (if i = 0 then 1 else 0) +
    ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L))
  let t (i : ℕ) := ENNReal.ofReal (C * (1 + M1) ^ 2 * f (i + L) / s)
  have ht : ∑' i, w i * t i ≤ ENNReal.ofReal (C * H * (1 + M1) ^ 2 * s) := by
    have hw₀ (i : ℕ) : 0 ≤ geometricWeight (1 / 32) 2 (i + L) :=
      geometricWeight_nonneg _ (by norm_num)
    let c := C * (1 + M1) ^ 2 / s
    have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
    have hti (i : ℕ) : t i = ENNReal.ofReal c * ENNReal.ofReal (f (i + L)) := by
      dsimp only [t]
      rw [← ENNReal.ofReal_mul hc₀]
      congr 1
      dsimp only [c]
      ring
    have hterm (i : ℕ) : w i * t i = ENNReal.ofReal c * ((if i = 0 then ENNReal.ofReal (f L) else 0) +
        ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L) * f (i + L))) := by
      rw [hti, ENNReal.ofReal_mul (hw₀ i)]
      by_cases hi : i = 0
      · subst hi
        simp only [w, ite_true]
        rw [Nat.zero_add]
        rw [mul_add, add_mul, one_mul, mul_left_comm (ENNReal.ofReal (geometricWeight _ _ _))]
      · simp only [w, ite_eq_right hi, zero_add]
        ring
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_ite_eq]
    refine (mul_le_mul_right (hgrowth (γ := 2 * γ) (by positivity)
      (by linarith only [hγ₁]) L hLγ) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc₀]
    congr 1
    dsimp only [c]
    field_simp
    rfl
  have hrare (i : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal s * layerRare M Q (i + L) ω) ∧
      ∫⁻ ω, ENNReal.ofReal s * layerRare M Q (i + L) ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (B' * Real.exp (-(a' / γ))) := by
    have h := (hlayer γ hγ hγg' M hM hrot Q).2 (i + L)
    refine ⟨measurable_const.mul h.1, ?_⟩
    rw [lintegral_const_mul _ h.1]
    refine (mul_le_mul_right h.2 _).trans ?_
    rw [← ENNReal.ofReal_mul hs₀.le]
    apply ENNReal.ofReal_le_ofReal
    have hx : a' / γ ≤ Real.exp (a' / γ) :=
      (by linarith only : a' / γ ≤ a' / γ + 1).trans (Real.add_one_le_exp _)
    have hs' : s ≤ a'⁻¹ * Real.exp (a' / γ) := by
      rw [inv_mul_eq_div, le_div_iff₀ ha']
      refine le_trans ?_ hx
      rw [le_div_iff₀ hγ]
      calc
        _ = (s * γ) * a' := by ring
        _ ≤ 1 * a' := mul_le_mul_of_nonneg_right hLγ' ha'.le
        _ = a' := one_mul _
    have he : Real.exp (-(a / γ)) = Real.exp (-(a' / γ)) * Real.exp (-(a' / γ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a']
      ring
    have hone : Real.exp (a' / γ) * Real.exp (-(a' / γ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ ≤ a'⁻¹ * Real.exp (a' / γ) * (B * Real.exp (-(a / γ))) :=
        mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = B * a'⁻¹ * Real.exp (-(a' / γ)) * (Real.exp (a' / γ) * Real.exp (-(a' / γ))) := by
        rw [he]; ring
      _ = _ := by rw [hone, mul_one]
  have hKlarge : t₀ ≤ K ^ 2 / (8 * C) := by
    have h := (le_max_right (2 * C₆) _).trans hK₁
    apply (le_div_iff₀ (by positivity)).2
    linarith only [h, hKsq, mul_comm t₀ (8 * C)]
  have hX : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (boundedCellError M 0 n ω ^ 2) ≤ ∑' i,
      (w i * ENNReal.ofReal (C * γ * layerSquare M Q (i + L) ω) +
        w i * t i * (ENNReal.ofReal γ + ENNReal.ofReal s * layerRare M Q (i + L) ω)) := by
    filter_upwards [hresp γ hγ hγg M hM hrot M1 hM1 hscale hdiv] with ω hω
    refine (ofReal_boundedCellError_sq_le M n L ω).trans (ENNReal.tsum_le_tsum fun i ↦ ?_)
    rw [mul_assoc (w i) (t i), ← mul_add (w i)]
    refine mul_le_mul_right (hω n (i + L) (hL.trans (Nat.le_add_left _ _)) s hs₁ ?_) _
    dsimp only [s]
    push_cast
    linarith only [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [cellError_tail_translate M hrot z n]
  refine (cell_aggregation M.P.toMeasure hC₀ hB' ha' hγ hK₀ (by positivity) hD
    (by positivity : 0 ≤ B * Real.exp (-(b * (K ^ 2 / (8 * C)) * (3 : ℝ) ^ (d * L)))) hγF
    (boundedCellError M 0 n) (fun i ↦ layerSquare M Q (i + L))
    (fun i ω ↦ ENNReal.ofReal s * layerRare M Q (i + L) ω) w (fun i ↦ w i * t i)
    (tsum_splitWeight_le L) ht hrare
    ((hlayer γ hγ hγg' M hM hrot Q).1 L _ hKlarge) hX).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hz : (3 : ℝ) ^ (d * L) = (3 : ℝ) ^ ((d : ℤ) * ⌊K ^ 2 / (C₆ * (1 + M1) ^ 2)⌋) := by
    rw [← hLcast, ← Int.natCast_mul, zpow_natCast]
  rw [hz]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (zero_le_one.trans hB)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (min_le_right 1 (a' / 2)) hγ.le))) (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ b / (8 * C) * K ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg K)
    _ = _ := by ring

end QuenchedIntermittency
