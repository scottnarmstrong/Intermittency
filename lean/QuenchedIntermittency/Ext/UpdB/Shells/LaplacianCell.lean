module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.boundedCellError
import AnomalousScaling.Exports.ABKInputsP3
import QuenchedIntermittency.Ext.Upd.Annulus.CellAggregation
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Annulus.WeightedLayers
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianLayers
import QuenchedIntermittency.Ext.UpdB.Shells.Potential

/-! # The cell tail for Laplacian shells

The cell part of Step A5 of `sections/13-bshells.tex` (lines 90–108). The layers above a fixed depth
`L` are bounded by the mean square of the matched errors at depth `L`, so the deviations of all
layers have the rate `3^{dL}`, and the constants do not depend on `L`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The square of the cell error on the event that the cells at depth `L` have small errors: the
layers up to the depth `L` are controlled by the layer `L`. -/
private theorem ae_cellError_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ M₂ : ℝ, 0 < M₂ →
      (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M₂) → ∀ L : ℕ, 2 ≤ L →
      C * (1 + M₂) * (L : ℝ) ^ 2 * Real.sqrt γ ≤ 1 →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ,
        (∀ P ∈ descendantsAtDepth (originCube d n) L, C * matchedError M P ω ≤ 1) →
        ENNReal.ofReal (boundedCellError M 0 n ω ^ 2) ≤ ∑' j : ℕ,
          ((if j = 0 then 1 else 0) + ENNReal.ofReal (geometricWeight (1 / 32) 2 j)) *
            (ENNReal.ofReal (C * γ * layerSquare M (originCube d n) (max j L) ω) +
              ENNReal.ofReal (C * (1 + M₂) ^ 2 *
                (((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2)) *
                (ENNReal.ofReal γ + layerRare M (originCube d n) j ω)) := by
  obtain ⟨C₁, g₁, hC₁, hg₁, hdeep⟩ := ae_layerResponse_le d hd hc
  obtain ⟨C₂, g₂, hC₂, hg₂, htop⟩ := ae_top_layerResponse_le d hd hc
  let C := max C₁ C₂
  have hCa : C₁ ≤ C := le_max_left _ _
  have hCb : C₂ ≤ C := le_max_right _ _
  have hC : 1 ≤ C := hC₁.trans hCa
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, ?_⟩
  intro γ hγ hγg M hM hrot M₂ hM₂ hlap L hL hsmall
  have hs₀ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hsm₁ : C₁ * M₂ * Real.sqrt γ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs₀) hsmall
    calc
      _ ≤ C * (1 + M₂) := by gcongr; linarith only
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL₁
  have hsm₂ : C₂ * (1 + M₂) * (L : ℝ) ^ 2 * Real.sqrt γ ≤ 1 := le_trans (by gcongr) hsmall
  filter_upwards [hdeep γ hγ (hγg.trans (min_le_left _ _)) M hM hrot M₂ hM₂ hsm₁
      (hlap.mono fun _ h ↦ isDivFormShell_of_isLaplacianShell h),
    htop γ hγ (hγg.trans (min_le_right _ _)) M hM hrot M₂ hM₂ hlap L hL hsm₂] with ω h₁ h₂ n hcells
  refine (ofReal_boundedCellError_sq_le M n 0 ω).trans (ENNReal.tsum_le_tsum fun j ↦ ?_)
  simp only [Nat.add_zero]
  refine mul_le_mul_right ?_ _
  have hY (i : ℕ) := layerSquare_nonneg M (originCube d n) i ω
  let f := ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hf : (j : ℝ) + 1 ≤ f := by
    have h₃ : 1 ≤ (3 : ℝ) ^ (2 * γ * (j : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    exact (by nlinarith only [hj₀] : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₃))
  have hf₀ : 0 ≤ f := le_trans (by positivity) hf
  rcases le_or_gt j L with hj | hj
  · have h := h₂ n j hj fun P hP ↦ (mul_le_mul_of_nonneg_right hCb
      (homogErrorS_nonneg (by norm_num) _ _ _ _ _)).trans (hcells P hP)
    rw [max_eq_right hj]
    have h₃ : layerResponse M n j ω ≤ C * γ * layerSquare M (originCube d n) L ω +
        C * (1 + M₂) ^ 2 * f * γ := by
      refine h.trans ?_
      have := hY L
      gcongr
    refine (ENNReal.ofReal_le_ofReal h₃).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hY L)) (by positivity),
      ENNReal.ofReal_mul (q := γ) (by positivity), mul_add]
    exact add_le_add le_rfl (le_add_of_nonneg_right bot_le)
  · have h := h₁ n j (by omega) 1 le_rfl (by linarith only [hj₀])
    rw [max_eq_left hj.le]
    refine h.trans ?_
    rw [ENNReal.ofReal_one, one_mul, div_one]
    have := hY j
    gcongr

/-- The weights of the layers against the growth of their deterministic parts. -/
private theorem tsum_layer_growth_le : ∃ H : ℝ, 1 ≤ H ∧ ∀ {γ c : ℝ}, 0 < γ → γ ≤ 1 / 256 → 0 ≤ c →
    ∑' j : ℕ, ((if j = 0 then 1 else 0) + ENNReal.ofReal (geometricWeight (1 / 32) 2 j)) *
      ENNReal.ofReal (c * (((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2)) ≤
        ENNReal.ofReal (c * H) := by
  obtain ⟨H, hH, hgrowth⟩ := weighted_layer_growth
  refine ⟨H, hH, fun {γ c} hγ hγ₁ hc ↦ ?_⟩
  let f (j : ℕ) := ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2
  have h := hgrowth (γ := 2 * γ) (by positivity) (by linarith only [hγ₁]) 0 (by simp)
  simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_pow, mul_one] at h
  have hw (j : ℕ) : 0 ≤ geometricWeight (1 / 32) 2 j := geometricWeight_nonneg _ (by norm_num)
  have hterm (j : ℕ) : ((if j = 0 then 1 else 0) + ENNReal.ofReal (geometricWeight (1 / 32) 2 j)) *
      ENNReal.ofReal (c * f j) = ENNReal.ofReal c * ((if j = 0 then ENNReal.ofReal (f 0) else 0) +
        ENNReal.ofReal (geometricWeight (1 / 32) 2 j * f j)) := by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (hw j)]
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true]
      ring
    · simp only [ite_eq_right hj, zero_add]
      ring
  change ∑' j : ℕ, _ * ENNReal.ofReal (c * f j) ≤ _
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_add, tsum_ite_eq]
  rw [ENNReal.ofReal_mul hc]
  refine mul_le_mul_right (le_trans (le_of_eq ?_) h) _
  simp [f]

/-- **The cell part of Step A5.** The constants do not depend on the depth `L`. -/
theorem laplacian_boundedCellError_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ A c₂ c₅ C₇ : ℝ, 1 ≤ A ∧ 0 < c₂ ∧ 0 < c₅ ∧ 1 ≤ C₇ ∧ ∀ M2 : ℝ, 0 < M2 →
      ∀ L : ℕ, 2 ≤ L → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          (∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M2) →
          ∀ (z : Vec d) (n : ℤ) (K : ℝ), C₇ * (1 + M2) ≤ K →
            M.P.toMeasure {ω | K * Real.sqrt γ < boundedCellError M z n ω} ≤
              ENNReal.ofReal (A * Real.exp (-(c₂ * K ^ 2 * (3 : ℝ) ^ (d * L))) +
                A * Real.exp (-(c₅ / γ))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, g₁, hC, hg₁, hsq⟩ := ae_cellError_sq_le d hd hc
  obtain ⟨δ, g₂, hδ, hg₂, hgood⟩ := matchedError_layer_tail d hc.1 hC
  obtain ⟨B, a, b, t₀, g₃, hB, ha, hb, ht₀, hg₃, hlayer⟩ := layer_union_tail d hc.1
  obtain ⟨H, hH, hgrowth⟩ := tsum_layer_growth_le
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCH : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le hC hH
  let C₇ := 4 * (C * H) + 8 * C * t₀
  have hC₇ : 1 ≤ C₇ := by
    have : 0 ≤ 8 * C * t₀ := by positivity
    dsimp only [C₇]; linarith only [hCH, this]
  refine ⟨B + 3, b / (8 * C), min (a / 2) (δ / 2), C₇, by linarith only [hB], by positivity,
    lt_min (by positivity) (by positivity), hC₇, ?_⟩
  intro M2 hM2 L hL
  let F := (a / 2)⁻¹ + B + 1
  have hF : 0 < F := by dsimp only [F]; positivity
  let S := C * (1 + M2) * (L : ℝ) ^ 2
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨min (min g₁ g₂) (min (min g₃ (1 / 256)) (min (min (S⁻¹ ^ 2) (F⁻¹ ^ 3))
    (δ / (2 * (3 : ℝ) ^ (d * L))))), by positivity, ?_⟩
  intro γ hγ hγg M hM hrot hlap z n K hK
  simp only [le_min_iff] at hγg
  obtain ⟨⟨hγ₁, hγ₂⟩, ⟨hγ₃, hγ₄⟩, ⟨hγS, hγF⟩, hγL⟩ := hγg
  have hsmall : S * Real.sqrt γ ≤ 1 := by
    have h := Real.sqrt_le_sqrt hγS
    rw [Real.sqrt_sq (inv_nonneg.2 hS.le)] at h
    exact (mul_le_mul_of_nonneg_left h hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  have hM₁ : 1 ≤ 1 + M2 := by linarith only [hM2]
  have hK₁ : C₇ ≤ K := (le_mul_of_one_le_right (zero_le_one.trans hC₇) hM₁).trans hK
  have hK₀ : 0 < K := zero_lt_one.trans_le (hC₇.trans hK₁)
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hC₇.trans hK₁]
  let Q := originCube d n
  let G := {ω : ℤ → ShellField d | ∀ P ∈ descendantsAtDepth Q L, C * matchedError M P ω ≤ 1}
  let X := G.indicator (boundedCellError M 0 n)
  let w (j : ℕ) : ℝ≥0∞ := (if j = 0 then 1 else 0) + ENNReal.ofReal (geometricWeight (1 / 32) 2 j)
  let c := C * (1 + M2) ^ 2
  let t (j : ℕ) : ℝ≥0∞ := w j * ENNReal.ofReal (c * (((j : ℝ) + 1) ^ 2 *
    ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2))
  have hw : ∑' j, w j ≤ 2 := by simpa only [Nat.add_zero] using tsum_splitWeight_le 0
  have ht : ∑' j, t j ≤ ENNReal.ofReal (c * H) := hgrowth hγ hγ₄ (by positivity)
  have hD : c * H ≤ K ^ 2 / 4 := by
    have h₁ : 4 * (C * H) * (1 + M2) ≤ K := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hK
      have : 0 ≤ 8 * C * t₀ := by positivity
      dsimp only [C₇]; linarith only [this]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    have h₃ : C * H * (1 + M2) ^ 2 ≤ (C * H) ^ 2 * (1 + M2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hCH]) (sq_nonneg _)
    have h₄ : 0 ≤ (C * H) ^ 2 * (1 + M2) ^ 2 := by positivity
    dsimp only [c]
    linarith only [h₂, h₃, h₄]
  have hKt : t₀ ≤ K ^ 2 / (8 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have : 8 * C * t₀ ≤ C₇ := by dsimp only [C₇]; linarith only [hCH]
    linarith only [this, hK₁, hKsq]
  have hY : M.P.toMeasure (⋃ j : ℕ, {ω | K ^ 2 / (8 * C) < layerSquare M Q (max j L) ω}) ≤
      ENNReal.ofReal (B * Real.exp (-(b * (K ^ 2 / (8 * C)) * (3 : ℝ) ^ (d * L)))) := by
    refine (measure_mono (Set.iUnion_subset fun j ω hω ↦ Set.mem_iUnion.2 ⟨max j L - L, ?_⟩)).trans
      ((hlayer γ hγ hγ₃ M hM hrot Q).1 L _ hKt)
    change K ^ 2 / (8 * C) < layerSquare M Q (max j L - L + L) ω
    rwa [Nat.sub_add_cancel (le_max_right _ _)]
  have hX : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (X ω ^ 2) ≤ ∑' j,
      (w j * ENNReal.ofReal (C * γ * layerSquare M Q (max j L) ω) +
        t j * (ENNReal.ofReal γ + layerRare M Q j ω)) := by
    filter_upwards [hsq γ hγ hγ₁ M hM hrot M2 hM2 hlap L hL hsmall] with ω hω
    by_cases hG : ω ∈ G
    · rw [show X ω = boundedCellError M 0 n ω from Set.indicator_of_mem hG _]
      refine (hω n hG).trans_eq (tsum_congr fun j ↦ ?_)
      rw [mul_add, mul_assoc (w j)]
    · rw [show X ω = 0 from Set.indicator_of_notMem hG _]
      simp
  have hagg := cell_aggregation M.P.toMeasure hC₀ (zero_le_one.trans hB) ha hγ hK₀
    (by positivity : 0 ≤ c * H) hD
    (by positivity : 0 ≤ B * Real.exp (-(b * (K ^ 2 / (8 * C)) * (3 : ℝ) ^ (d * L)))) hγF X
    (fun j ↦ layerSquare M Q (max j L)) (fun j ↦ layerRare M Q j) w t hw ht
    (hlayer γ hγ hγ₃ M hM hrot Q).2 hY hX
  have hbad : M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (Real.exp (-(δ / 2 / γ))) := by
    refine (hgood γ hγ hγ₂ M hM hrot Q L).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₁ : (3 : ℝ) ^ (d * L) ≤ δ / 2 / γ := by
      rw [le_div_iff₀ hγ]
      have h := (le_div_iff₀ (by positivity)).1 hγL
      linarith only [h]
    have h₂ : (3 : ℝ) ^ (d * L) ≤ Real.exp (δ / 2 / γ) :=
      h₁.trans ((by linarith only : δ / 2 / γ ≤ δ / 2 / γ + 1).trans (Real.add_one_le_exp _))
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cellError_tail_translate M hrot z n]
  have hcover : {ω | K * Real.sqrt γ < boundedCellError M 0 n ω} ⊆
      {ω | K * Real.sqrt γ < X ω} ∪ Gᶜ := by
    intro ω hω
    by_cases hG : ω ∈ G
    · refine Or.inl ?_
      change _ < X ω
      rwa [show X ω = boundedCellError M 0 n ω from Set.indicator_of_mem hG _]
    · exact Or.inr hG
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add hagg hbad).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have e₁ : b * (K ^ 2 / (8 * C)) * (3 : ℝ) ^ (d * L) =
      b / (8 * C) * K ^ 2 * (3 : ℝ) ^ (d * L) := by ring
  rw [e₁]
  have e₂ : Real.exp (-(a / 2 / γ)) ≤ Real.exp (-(min (a / 2) (δ / 2) / γ)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le))
  have e₃ : Real.exp (-(δ / 2 / γ)) ≤ Real.exp (-(min (a / 2) (δ / 2) / γ)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le))
  have e₄ := Real.exp_pos (-(b / (8 * C) * K ^ 2 * (3 : ℝ) ^ (d * L)))
  have e₅ := mul_nonneg (zero_le_one.trans hB) (Real.exp_pos (-(min (a / 2) (δ / 2) / γ))).le
  linarith only [e₂, e₃, e₄, e₅]

end QuenchedIntermittency
