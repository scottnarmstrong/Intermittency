module

public import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Thresholds
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Lower.Cells.Far
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaLE
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.SlopeWindow
import QuenchedIntermittency.Window.Lower.Net.Slopes

/-! # The lower window bound for all slopes, from local variables

`sections/12-order.tex:513` (Step 8.4, "The conclusion"): the bound for one slope, applied to a finite net of
slopes which is chosen after the constant of the scale inequality only. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

/-- **The lower window bound from local variables**, for all slopes. The window constant `cw` and the net `𝒩`
depend only on `d`, `cstar`, `κ` and the constant `Cj` of the scale inequality. -/
theorem exists_window_le_of_local_variables (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ} (hκ : 2 / 3 < κ ∧ κ < 1) {Cj : ℝ} (hCj : 1 ≤ Cj) :
    ∃ cw ∈ Set.Ioc (0 : ℝ) 1, ∃ 𝒩 : Finset (Vec d), (∀ ζ ∈ 𝒩, vecNorm ζ = 1) ∧
    ∀ C₅ Cf KB Λ : ℝ, 1 ≤ C₅ → 1 ≤ Cf → 0 ≤ KB →
    ∃ (X : ℝ) (G : ℕ) (γ₀ : ℝ), 0 < X ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ Λ * γ ^ (-(1 / 2 : ℝ)) → ∀ (n lp l : ℤ) (hn : n ≤ lp) (hl : lp + G ≤ l),
      X * (d * C₅) ^ p ≤ ((3 : ℝ) ^ (l - lp)) ^ d → Real.sqrt γ * ((l - lp : ℤ) : ℝ) ≤ KB →
      molecularRatio M.nu γ cstar (lp - slopeDepth γ) ≤ 1 / blockLength κ γ →
      ∀ e' : Vec d, vecNorm e' = 1 →
      let T := structureFn M e' p (lp + 2) n (by omega)
      T ≠ 0 → T ≠ ⊤ →
      structureFn M e' p (l + 2) n (by omega) ≤ ENNReal.ofReal (Cj ^ p) * T →
      (∀ (k : ℤ) (hk : n + 2 ≤ k), k ≤ lp + 2 → structureFn M e' p k n hk ≤ 2 * T) →
      (∀ ζ ∈ 𝒩, ∀ (k : ℤ) (hk : k + 2 ≤ l + 2), structureFn M ζ 2 (l + 2) k hk ≤
        ENNReal.ofReal (Cf * (3 : ℝ) ^ (Cf * Real.sqrt γ * ((l + 2 - k : ℤ) : ℝ)))) →
      (∀ ζ ∈ 𝒩, ∃ (Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) (a : ℝ),
        (∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) ∧
        (∀ z ω, 0 ≤ Z z ω) ∧
        (∀ z ω, Z z ω ≤ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ) ∧
        (∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ∂M.P.toMeasure = ENNReal.ofReal a) ∧
        (d : ℝ) ^ (-p / 2) / 2 * T.toReal ≤ a ∧
        ∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C₅ ^ p * T.toReal ^ 2)) →
      ∀ uJ : Fin d → ℤ, M.P.toMeasure {ω | ¬ ∀ ζ : Vec d, vecNorm ζ = 1 →
          ENNReal.ofReal (cw ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ)} ≤
          ENNReal.ofReal (1 / 500) := by
  obtain ⟨c₀, hc₀, hc₁, H⟩ := exists_slope_window_le d hd hcstar hκ
  have hCj0 : 0 < Cj := zero_lt_one.trans_le hCj
  obtain ⟨cw, hcw⟩ : ∃ cw, cw = c₀ * Cj⁻¹ / 2 := ⟨_, rfl⟩
  have hcw0 : 0 < cw := hcw ▸ by positivity
  have hcw1 : cw ≤ 1 := by
    have h : c₀ * Cj⁻¹ ≤ 1 := (mul_le_of_le_one_right hc₀.le (inv_le_one_of_one_le₀ hCj)).trans hc₁
    rw [hcw]
    linarith only [h]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨𝒩, hunit, hnet⟩ := qiwinlowA_exists_net d (show 0 < cw / (36 * Real.sqrt d) by positivity)
  refine ⟨cw, ⟨hcw0, hcw1⟩, 𝒩, hunit, fun C₅ Cf KB Λ hC₅ hCf hKB ↦ ?_⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (4000 * ((max 1 𝒩.card : ℕ) : ℝ))⁻¹ := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ (max 1 𝒩.card : ℕ) := by exact_mod_cast le_max_left 1 𝒩.card
  have hη : 0 < η := hηdef ▸ by positivity
  have hη1 : η ≤ 1 := hηdef ▸ inv_le_one_of_one_le₀ (by linarith only [hN1])
  have hηN : (𝒩.card : ℝ) * (3 * η) ≤ 1 / 1000 := by
    have hN' : (𝒩.card : ℝ) ≤ (max 1 𝒩.card : ℕ) := by exact_mod_cast le_max_right 1 𝒩.card
    rw [hηdef, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hN']
  obtain ⟨X, G, γ₀, hX, hγ₀, H⟩ := H Cj C₅ Cf KB Λ η hCj hC₅ hCf hKB hη hη1
  refine ⟨X, G + 5, γ₀, hX, hγ₀, ?_⟩
  intro γ hγ hle M hM hR p hp hpΛ n lp l hn hl hcount hdepth hmol e' he' T hT0 hTtop hjump hmax hfloor hZ uJ
  have hG : lp + G ≤ l := by push_cast at hl; omega
  have hnl : n + 5 ≤ l := by push_cast at hl; omega
  refine (qiwinlowA_reduce_to_net d hd cstar γ hcstar M hM hR n l hnl p hp e' he' uJ cw hcw0 𝒩 hnet).trans ?_
  have hgoal : ∀ ζ ∈ 𝒩, M.P.toMeasure {ω | ¬ ENNReal.ofReal ((2 * cw) ^ p) *
      structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ)} ≤
          ENNReal.ofReal (3 * η) := by
    intro ζ hζ
    obtain ⟨Z, a, hZm, hZ0, hZle, hmean, ha, hsecond⟩ := hZ ζ hζ
    rw [show 2 * cw = c₀ * Cj⁻¹ by rw [hcw]; ring]
    exact H γ hγ hle M hM hR p hp hpΛ n lp l hn hG hcount hdepth hmol e' he' hT0 hTtop hjump hmax ζ (hunit ζ hζ)
      (hfloor ζ hζ) Z a hZm hZ0 hZle hmean ha hsecond uJ
  refine (add_le_add le_rfl (Finset.sum_le_sum hgoal)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hηN])

end QuenchedIntermittency.OrderLocalWindow
