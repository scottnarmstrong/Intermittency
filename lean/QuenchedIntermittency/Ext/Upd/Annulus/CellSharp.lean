module

public import QuenchedIntermittency.Frozen.Defs.boundedCellError
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.Upd.Annulus.CellAggregation
import QuenchedIntermittency.Ext.Upd.Annulus.Layer
import QuenchedIntermittency.Ext.Upd.Annulus.LayerResponse
import QuenchedIntermittency.Ext.Upd.Annulus.LayerUnion
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Annulus.WeightedLayers
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.CutoffP3

/-! # The concentrated cell tail

This is Lemma 10.5(ii) at lines 36–37 of `sections/10-bounded.tex`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

private theorem depth_conditions {H C C₆ K M₀ γ : ℝ} (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hC₆ : C₆ = 4 * (C * H)) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hK : 2 * C₆ * (1 + M₀) ≤ K) (hK' : K ≤ (1 / 2) * γ ^ (-(1 / 2 : ℝ))) :
    let l := ⌊K / (C₆ * (1 + M₀))⌋
    let L := l.toNat
    2 ≤ L ∧ (L : ℤ) = l ∧ γ * L ≤ 1 ∧ C * H * (1 + M₀)^2 * ((L : ℝ) + 1)^2 ≤ K^2 / 4 := by
  intro l L
  let v := K / (C₆ * (1 + M₀))
  have hC₆₁ : 1 ≤ C₆ := by rw [hC₆]; nlinarith only [one_le_mul_of_one_le_of_one_le hC hH]
  have hbase : 1 ≤ C₆ * (1 + M₀) :=
    one_le_mul_of_one_le_of_one_le hC₆₁ (by linarith only [hM₀])
  have hbase₀ : 0 < C₆ * (1 + M₀) := zero_lt_one.trans_le hbase
  have hv : 2 ≤ v := (le_div_iff₀ hbase₀).2 (by linarith only [hK])
  have hl : (2 : ℤ) ≤ l := Int.le_floor.mpr (by exact_mod_cast hv)
  have hlL : (L : ℤ) = l := Int.toNat_of_nonneg (by omega)
  have hLv : (L : ℝ) ≤ v := by
    have hh : (l : ℝ) ≤ v := Int.floor_le v
    simpa only [← hlL, Int.cast_natCast] using hh
  have hK₀ : 0 < K := (by positivity : 0 < 2 * C₆ * (1 + M₀)).trans_le hK
  have hvK : v ≤ K := div_le_self hK₀.le hbase
  refine ⟨by omega, hlL, ?_, ?_⟩
  · have hs : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ₁
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hK'
    have h := (le_div_iff₀ (Real.sqrt_pos.2 hγ)).1 hK'
    have hγK : γ * K ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg γ)
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hγ.le] at hh
      nlinarith only [hh, hs]
    exact (mul_le_mul_of_nonneg_left (hLv.trans hvK) hγ.le).trans hγK
  · have hL₂ : (L : ℝ) + 1 ≤ 2 * v := by linarith only [hLv, hv]
    have hM : 0 ≤ 1 + M₀ := by linarith only [hM₀]
    have hCh : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le hC hH
    have hdiv : (1 + M₀) * (2 * v) = 2 * K / C₆ := by
      dsimp only [v]
      field_simp
    have hC₆₀ : 0 < C₆ := zero_lt_one.trans_le hC₆₁
    have hκ : 16 * (C * H) ≤ C₆^2 := by rw [hC₆]; nlinarith only [sq_nonneg (C * H - 1), hCh]
    calc
      _ = (C * H) * ((1 + M₀) * ((L : ℝ) + 1))^2 := by ring
      _ ≤ (C * H) * ((1 + M₀) * (2 * v))^2 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL₂ hM) 2) (by positivity)
      _ = (16 * (C * H)) / C₆^2 * (K^2 / 4) := by rw [hdiv]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_iff₀ (by positivity)).2 (by simpa using hκ))

/-- The sharp bounded-shell cell tail, uniformly in the centre and scale. -/
theorem boundedCellError_sharp_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C₃ C₆ C₇ c₂ c₅ ε₁ : ℝ,
      1 ≤ C₃ ∧ 1 ≤ C₆ ∧ 1 ≤ C₇ ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧ 0 < c₅ ∧ c₅ ≤ 1 ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧
      ∀ M0 : ℝ, 0 < M0 → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
          ∀ (z : Vec d) (n : ℤ) (K : ℝ), C₇ * (1 + M0) ≤ K → K ≤ ε₁ * γ ^ (-(1 / 2 : ℝ)) →
            M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} ≤
              ENNReal.ofReal (C₃ * Real.exp (-(c₂ * K ^ 2 *
                (3 : ℝ) ^ ((d : ℤ) * ⌊K / (C₆ * (1 + M0))⌋))) + 2 * Real.exp (-(c₅ / γ))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, g, hC, hg, hresp⟩ := descendant_layer_response hd hc
  obtain ⟨B, a, b, t₀, g', hB, ha, hb, ht₀, hg', hlayer⟩ := descendant_layer_estimates d hc
  obtain ⟨H, hH, hgrowth⟩ := weighted_layer_growth
  let C₃ := 2 * ((↑((d + 3) ^ d) : ℝ))
  let C₆ := 4 * (C * H)
  let c₂ := min 1 (b / (8 * C))
  let c₅ := min 1 (a / 2)
  let C₇ := max (2 * C₆) (1 + 8 * C * t₀ + Real.log 2 / c₂)
  have hC₃ : 1 ≤ C₃ := by
    have h := (show (1 : ℝ) ≤ ↑((d + 3) ^ d) by exact_mod_cast Nat.one_le_pow d (d + 3) (by omega))
    dsimp only [C₃]
    linarith
  have hC₆ : 1 ≤ C₆ := by
    dsimp only [C₆]
    nlinarith only [one_le_mul_of_one_le_of_one_le hC hH]
  have hc₂ : 0 < c₂ := lt_min one_pos (by positivity)
  have hc₅ : 0 < c₅ := lt_min one_pos (by positivity)
  have hC₇ : 1 ≤ C₇ := le_trans (by linarith only [hC₆]) (le_max_left _ _)
  refine ⟨C₃, C₆, C₇, c₂, c₅, 1 / 2, hC₃, hC₆, hC₇, hc₂, min_le_left _ _, hc₅,
    min_le_left _ _, by norm_num, by norm_num, ?_⟩
  intro M0 hM0
  let F := (a / 2)⁻¹ + B + 1
  let γ₀ := min g (min g' (min (1 / 128) (min ((C * (1 + M0))⁻¹ ^ 2) (F⁻¹ ^ 3))))
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀, F]; positivity
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγ₀' M hM hrot hbound z n K hK hK'
  have hγg : γ ≤ g := hγ₀'.trans (min_le_left _ _)
  have hrest := hγ₀'.trans (min_le_right g _)
  have hγg' : γ ≤ g' := hrest.trans (min_le_left _ _)
  have hrest' := hrest.trans (min_le_right g' _)
  have hγ₁ : γ ≤ 1 / 128 := hrest'.trans (min_le_left _ _)
  have hrest'' := hrest'.trans (min_le_right (1 / 128) _)
  have hM₁ : 1 ≤ 1 + M0 := by linarith only [hM0]
  have hK₁ : C₇ ≤ K := (le_mul_of_one_le_right (zero_le_one.trans hC₇) hM₁).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le (hC₇.trans hK₁)
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hC₇.trans hK₁, sq_nonneg (K - 1)]
  have hKmin : 2 * C₆ * (1 + M0) ≤ K :=
    (mul_le_mul_of_nonneg_right (le_max_left (2 * C₆) _) (by positivity)).trans hK
  obtain ⟨hL, hLcast, hLγ, hD⟩ := depth_conditions hH hC rfl hM0.le hγ
    (hγ₁.trans (by norm_num)) hKmin hK'
  let L := (⌊K / (C₆ * (1 + M0))⌋ : ℤ).toNat
  change 2 ≤ L at hL
  have hscale : C * M0 * Real.sqrt γ ≤ 1 := by
    have hp : 0 < C * (1 + M0) := by positivity
    have hs := Real.sqrt_le_sqrt (hrest''.trans (min_le_left _ _))
    rw [Real.sqrt_sq (inv_nonneg.2 hp.le)] at hs
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (zero_le_one.trans hC) hM0.le)
    refine hh.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    nlinarith only [hC]
  let Q := originCube d n
  let E (P : TriadicCube d) (ω : ℤ → ShellField d) := homogErrorS (1 / 32) 1
    (latticePt P.scale P.index) P.scale (coeffField M.nu P.scale ω).toFun (sigmaBar M P.scale)
  let Y (i : ℕ) (ω : ℤ → ShellField d) := descendantsAverage Q (i + L)
    (fun P ↦ if E P ω ≤ 1 then E P ω ^ 2 / γ else 0)
  let R (i : ℕ) (ω : ℤ → ShellField d) := ((descendantsAtDepth Q (i + L)).card : ℝ≥0∞)⁻¹ *
    ∑ P ∈ descendantsAtDepth Q (i + L), if 1 < E P ω then ENNReal.ofReal (E P ω) ^ 6 else 0
  let w (i : ℕ) := ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L))
  let f (i : ℕ) := ((i : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (γ * (i : ℝ))) ^ 2
  let δ (i : ℕ) : ℝ≥0∞ := if i = 0 then 1 else 0
  let p := C₃ * Real.exp (-(c₂ * K ^ 2 * (3 : ℝ) ^ (d * L)))
  let t (i : ℕ) := ENNReal.ofReal (C * (1 + M0) ^ 2 * f (i + L))
  have hδ (u : ℕ → ℝ≥0∞) : (∑' i, δ i * u i) = u 0 := by
    simp only [δ, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  have hw₀ (i : ℕ) : 0 ≤ geometricWeight (1 / 32) 2 (i + L) :=
    geometricWeight_nonneg _ (by norm_num)
  have hws := summable_geometricWeight (s := 1 / 32) (q := 2) (by norm_num : (0 : ℝ) < 1 / 32 * 2)
  have hwm : ∑' i, (δ i + w i) ≤ 2 := by
    rw [ENNReal.tsum_add, show (∑' i, δ i) = 1 by simpa only [mul_one] using hδ (fun _ ↦ 1)]
    have hsum : ∑' i, geometricWeight (1 / 32) 2 (i + L) ≤ 1 := by
      calc
        _ ≤ (∑ i ∈ Finset.range L, geometricWeight (1 / 32) 2 i) +
            ∑' i, geometricWeight (1 / 32) 2 (i + L) :=
          le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ geometricWeight_nonneg i (by norm_num : (0 : ℝ) ≤ 1 / 32 * 2))
        _ = _ := (hws.sum_add_tsum_nat_add L).trans (tsum_geometricWeight_eq_one (by norm_num))
    have hshift := (summable_nat_add_iff L).2 hws
    rw [show (∑' i, w i) = ENNReal.ofReal (∑' i, geometricWeight (1 / 32) 2 (i + L)) from
      (ENNReal.ofReal_tsum_of_nonneg hw₀ hshift).symm]
    simpa only [one_add_one_eq_two, ENNReal.ofReal_one] using add_le_add_right (ENNReal.ofReal_le_ofReal hsum) (1 : ℝ≥0∞)
  have hweight (i : ℕ) : w i * t i =
      ENNReal.ofReal (C * (1 + M0)^2) *
        ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L) * f (i + L)) := by
    simp only [w, t, ← ENNReal.ofReal_mul (hw₀ i), ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1 + M0)^2)]
    congr 1
    ring
  have htm : (∑' i, (δ i + w i) * t i) ≤ ENNReal.ofReal (C * H * (1 + M0)^2 * ((L : ℝ) + 1)^2) := by
    simp_rw [add_mul, ENNReal.tsum_add, hδ, hweight, ENNReal.tsum_mul_left]
    rw [show t 0 = ENNReal.ofReal (C * (1 + M0)^2) * ENNReal.ofReal (f L) by
      simp only [t, zero_add, ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1 + M0)^2)], ← mul_add]
    refine (mul_le_mul_right (hgrowth hγ hγ₁ L hLγ) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hlog : Real.log 2 ≤ c₂ * K^2 := by
    have h := (le_max_right (2 * C₆) _).trans hK₁
    have hk : Real.log 2 / c₂ ≤ K := by nlinarith only [h, mul_nonneg (show 0 ≤ 8 * C by positivity) ht₀]
    linarith only [(div_le_iff₀ hc₂).1 hk, mul_le_mul_of_nonneg_left hKsq hc₂.le]
  have hKlarge : t₀ ≤ K^2 / (8 * C) := by
    have h := (le_max_right (2 * C₆) _).trans hK₁
    apply (le_div_iff₀ (by positivity)).2
    have hl := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hc₂.le
    nlinarith only [h, hKsq, hl]
  have hY : M.P.toMeasure (⋃ i, {ω | K ^ 2 / (8 * C) < Y i ω}) ≤ ENNReal.ofReal p := by
    refine layer_union d L (by omega) M.P.toMeasure _ (by positivity) hlog ?_
    intro i
    refine ((hlayer γ hγ hγg' M hM hrot Q (i + L)).1 _ hKlarge).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (b / (8 * C))) (sq_nonneg K)
    have he : b * (K^2 / (8 * C)) = (b / (8 * C)) * K^2 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hX : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (boundedCellError M 0 n ω ^ 2) ≤ ∑' i,
      ((δ i + w i) * ENNReal.ofReal (C * γ * Y i ω) +
        ((δ i + w i) * t i) * (ENNReal.ofReal γ + R i ω)) := by
    filter_upwards [Cutoff.ae_lowerTailGood M, ae_shellSize_le_of_bounded M hbound]
      with ω hω hω'
    let A j := descendantsAverage Q j (fun P ↦
      coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2)))
    have hA (j : ℕ) : 0 ≤ A j := descendantsAverage_nonneg _ _ _ (fun P _ ↦ coarseJ_nonneg _ _ _)
    have hsubs : ENNReal.ofReal (boundedCellError M 0 n ω ^ 2) ≤ ENNReal.ofReal (A L) +
        ∑' i, w i * ENNReal.ofReal (A (i + L)) := by
      refine (ENNReal.ofReal_le_ofReal (boundedCellError_sq_split M n L ω)).trans ?_
      rw [ENNReal.ofReal_add (hA L) (tsum_nonneg (fun i ↦ mul_nonneg (hw₀ i) (hA _)))]
      apply add_le_add_right
      by_cases hs : Summable (fun i : ℕ ↦ geometricWeight (1 / 32) 2 (i + L) * A (i + L))
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw₀ i) (hA _)) hs]
        exact le_of_eq (congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∑' i, f i)
          (funext fun i ↦ ENNReal.ofReal_mul (hw₀ i)))
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact bot_le
    have hterms (i : ℕ) : ENNReal.ofReal (A (i + L)) ≤
        ENNReal.ofReal (C * γ * Y i ω) + t i * (ENNReal.ofReal γ + R i ω) :=
      hresp hγ (hγ₁.trans (by norm_num)) hγg M hM hM0.le hscale n (i + L) (by omega) ω hω (hM.1 ▸ hω')
    have hsum : ENNReal.ofReal (A L) + ∑' i, w i * ENNReal.ofReal (A (i + L)) =
        ∑' i, (δ i + w i) * ENNReal.ofReal (A (i + L)) := by
      simp_rw [add_mul, ENNReal.tsum_add, hδ, zero_add]
    refine hsubs.trans (hsum.le.trans (ENNReal.tsum_le_tsum fun i ↦ ?_))
    simpa only [mul_add, mul_assoc] using mul_le_mul_right (hterms i) (δ i + w i)
  rw [cellError_tail_translate M hrot z n]
  refine (cell_aggregation M.P.toMeasure (zero_lt_one.trans_le hC) (zero_le_one.trans hB)
    ha hγ hK₀ (by positivity) hD (by positivity) (hrest''.trans (min_le_right _ _))
    (boundedCellError M 0 n) Y R (fun i ↦ δ i + w i) (fun i ↦ (δ i + w i) * t i) hwm htm
    (fun i ↦ (hlayer γ hγ hγg' M hM hrot Q (i + L)).2) hY hX).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hz : (3 : ℝ) ^ (d * L) = (3 : ℝ) ^ ((d : ℤ) * ⌊K / (C₆ * (1 + M0))⌋) := by
    rw [← hLcast, ← Int.natCast_mul, zpow_natCast]
  dsimp only [p]
  rw [hz]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (min_le_right 1 (a / 2)) hγ.le))) (by norm_num)

end QuenchedIntermittency
