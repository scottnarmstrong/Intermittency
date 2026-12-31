module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.boundedCellError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.CutoffP3
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Annulus.Layer
import QuenchedIntermittency.Ext.Upd.Annulus.LayerUnion
import QuenchedIntermittency.Ext.UpdB.Shells.Cancellation
import QuenchedIntermittency.Ext.UpdB.Shells.MeanResponse

/-! # The deep layers of a cell error for divergence-form shells

The layer estimate (e.bsA.levels) of `sections/13-bshells.tex` (lines 98–102) on one event of full
probability, in the form used by the aggregation of the layers. A Laplacian shell is a
divergence-form shell with the same constant, so the estimates serve both classes.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The error of a triadic cube at the cutoff equal to its scale. -/
@[expose] def matchedError [NeZero d] (M : ABKModel d) (P : TriadicCube d)
    (ω : ℤ → ShellField d) : ℝ :=
  homogErrorS (1 / 32) 1 (latticePt P.scale P.index) P.scale (coeffField M.nu P.scale ω).toFun
    (sigmaBar M P.scale)

/-- The average over the descendants at depth `j` of the squares of the small matched errors. -/
@[expose] def layerSquare [NeZero d] (M : ABKModel d) (Q : TriadicCube d) (j : ℕ)
    (ω : ℤ → ShellField d) : ℝ :=
  descendantsAverage Q j
    (fun P ↦ if matchedError M P ω ≤ 1 then matchedError M P ω ^ 2 / M.gamma else 0)

/-- The average over the descendants at depth `j` of the sixth powers of the large matched errors. -/
@[expose] def layerRare [NeZero d] (M : ABKModel d) (Q : TriadicCube d) (j : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ((descendantsAtDepth Q j).card : ℝ≥0∞)⁻¹ * ∑ P ∈ descendantsAtDepth Q j,
    if 1 < matchedError M P ω then ENNReal.ofReal (matchedError M P ω) ^ 6 else 0

/-- The average at depth `j` of the responses at the cutoff two levels below the cube `□_n`. -/
@[expose] def layerResponse (M : ABKModel d) (n : ℤ) (j : ℕ) (ω : ℤ → ShellField d) : ℝ :=
  descendantsAverage (originCube d n) j (fun P ↦
    coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2)))

theorem layerResponse_nonneg (M : ABKModel d) (n : ℤ) (j : ℕ) (ω : ℤ → ShellField d) :
    0 ≤ layerResponse M n j ω :=
  descendantsAverage_nonneg _ _ _ fun _ _ ↦ coarseJ_nonneg _ _ _

theorem layerSquare_nonneg [NeZero d] (M : ABKModel d) (Q : TriadicCube d) (j : ℕ)
    (ω : ℤ → ShellField d) : 0 ≤ layerSquare M Q j ω :=
  descendantsAverage_nonneg _ _ _ fun P _ ↦ by
    have := M.shellPrefix.gamma_pos
    split_ifs <;> positivity

/-- The layer estimate (e.bsA.levels) at every scale and depth on one event of full probability.
The free parameter `s` distributes the powers of the depth between the two last terms. -/
theorem ae_layerResponse_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ M₁ : ℝ, 0 < M₁ → C * M₁ * Real.sqrt γ ≤ 1 →
      (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M₁) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (j : ℕ), 2 ≤ j → ∀ s : ℝ, 1 ≤ s → s ≤ j + 1 →
        ENNReal.ofReal (layerResponse M n j ω) ≤
          ENNReal.ofReal (C * γ * layerSquare M (originCube d n) j ω) +
            ENNReal.ofReal (C * (1 + M₁) ^ 2 * (((j : ℝ) + 1) ^ 2 *
              ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2) / s) *
              (ENNReal.ofReal γ + ENNReal.ofReal s * layerRare M (originCube d n) j ω) := by
  obtain ⟨Cd, hCd, hcan⟩ := divForm_cancellation d hd
  obtain ⟨C, g, hC, hg, hlay⟩ := layer_response_with_mean hd hc.1 hCd
  have hC₀ := zero_le_one.trans hC
  refine ⟨C, min g (1 / 4), hC, lt_min hg (by norm_num), ?_⟩
  intro γ hγ hγg M hM hrot M₁ hM₁ hsmall hdiv
  have hγ₁ := hγg.trans (min_le_right _ _)
  filter_upwards [Cutoff.ae_lowerTailGood M, ae_shellSize_le_of_bounded M (hdiv.mono fun _ h ↦ h.1),
    hcan cstar hc.1 hc.2 γ hγ hγ₁ M hM hrot M₁ hM₁ hdiv] with ω hω hbound hω₂ n j hj s hs hsj
  have hcan' (r : ℕ) (hr : 1 ≤ r) := hω₂ 0 n r hr
  simp only [zero_add] at hcan'
  have h := hlay hγ hγ₁ (hγg.trans (min_le_left _ _)) M hM hM₁.le hsmall n j hj ω hω
    (hM.1 ▸ hbound) hcan'
  have hγM : M.gamma = γ := hM.1
  let Q := originCube d n
  let q := (3 : ℝ) ^ (γ * (j : ℝ))
  have hq : 1 ≤ q := Real.one_le_rpow (by norm_num) (by positivity)
  have hq4 : ((3 : ℝ) ^ (2 * γ * (j : ℝ))) ^ 2 = q ^ 4 := by
    rw [show (3 : ℝ) ^ (2 * γ * (j : ℝ)) = q ^ 2 by
      dsimp only [q]
      rw [← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring]
    ring
  rw [hq4]
  let Z (P : TriadicCube d) := if 1 < matchedError M P ω then matchedError M P ω ^ 6 else 0
  have hZ (P : TriadicCube d) : 0 ≤ Z P := by
    dsimp only [Z]
    split_ifs with h
    · exact pow_nonneg (zero_le_one.trans h.le) 6
    · exact le_rfl
  have hZn : 0 ≤ descendantsAverage Q j Z := descendantsAverage_nonneg _ _ _ fun P _ ↦ hZ P
  have hR : ENNReal.ofReal (descendantsAverage Q j Z) = layerRare M Q j ω := by
    have hpos : 0 < ((descendantsAtDepth Q j).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (descendantsAtDepth_nonempty Q j)
    rw [descendantsAverage, layerRare, ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun P _ ↦ hZ P]
    congr 1
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    dsimp only [Z]
    split_ifs with h
    · exact ENNReal.ofReal_pow (zero_le_one.trans h.le) 6
    · exact ENNReal.ofReal_zero
  let t := C * (1 + M₁) ^ 2 * (((j : ℝ) + 1) ^ 2 * q ^ 4) / s
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hYn := layerSquare_nonneg M Q j ω
  have hreal : layerResponse M n j ω ≤ C * γ * layerSquare M Q j ω +
      t * (γ + s * descendantsAverage Q j Z) := by
    have h' : layerResponse M n j ω ≤ C * γ * layerSquare M Q j ω +
        C * (1 + M₁) ^ 2 * ((j : ℝ) + 1) * q ^ 3 * γ +
        C * (1 + M₁) ^ 2 * ((j : ℝ) + 1) ^ 2 * q ^ 2 * descendantsAverage Q j Z := by
      rw [layerSquare, hγM]
      exact h
    refine h'.trans ?_
    have h₁ : C * (1 + M₁) ^ 2 * ((j : ℝ) + 1) * q ^ 3 ≤ t := by
      dsimp only [t]
      rw [le_div_iff₀ hs₀]
      calc
        _ ≤ C * (1 + M₁) ^ 2 * ((j : ℝ) + 1) * q ^ 4 * ((j : ℝ) + 1) := by
          have := pow_le_pow_right₀ hq (by norm_num : 3 ≤ 4)
          gcongr
        _ = _ := by ring
    have h₂ : C * (1 + M₁) ^ 2 * ((j : ℝ) + 1) ^ 2 * q ^ 2 ≤ t * s := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ hs₀.ne', ← mul_assoc]
      have := pow_le_pow_right₀ hq (by norm_num : 2 ≤ 4)
      gcongr
    rw [mul_add t, ← mul_assoc t]
    linarith only [mul_le_mul_of_nonneg_right h₁ hγ.le, mul_le_mul_of_nonneg_right h₂ hZn]
  rw [← hR, ← ENNReal.ofReal_mul hs₀.le, ← ENNReal.ofReal_add hγ.le (mul_nonneg hs₀.le hZn),
    ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The square of the cell error is at most the response at depth `L` and the weighted sum of the
responses at larger depths. -/
theorem ofReal_boundedCellError_sq_le [NeZero d] (M : ABKModel d) (n : ℤ) (L : ℕ)
    (ω : ℤ → ShellField d) :
    ENNReal.ofReal (boundedCellError M 0 n ω ^ 2) ≤
      ∑' i : ℕ, ((if i = 0 then 1 else 0) +
        ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L))) *
          ENNReal.ofReal (layerResponse M n (i + L) ω) := by
  have hw (i : ℕ) : 0 ≤ geometricWeight (1 / 32) 2 (i + L) :=
    geometricWeight_nonneg _ (by norm_num)
  have hA (j : ℕ) := layerResponse_nonneg M n j ω
  simp_rw [add_mul, ENNReal.tsum_add, ite_mul, one_mul, zero_mul, tsum_ite_eq, zero_add]
  refine (ENNReal.ofReal_le_ofReal (boundedCellError_sq_split M n L ω)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  simp_rw [← ENNReal.ofReal_mul (hw _)]
  by_cases hs : Summable fun i : ℕ ↦ geometricWeight (1 / 32) 2 (i + L) * layerResponse M n (i + L) ω
  · exact (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw i) (hA _)) hs).le
  · refine le_trans (le_of_eq ?_) bot_le
    exact (congrArg ENNReal.ofReal (tsum_eq_zero_of_not_summable hs)).trans ENNReal.ofReal_zero

/-- The weights of the split at depth `L` have mass at most two. -/
theorem tsum_splitWeight_le (L : ℕ) :
    ∑' i : ℕ, (((if i = 0 then 1 else 0) : ℝ≥0∞) +
      ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L))) ≤ 2 := by
  have hws := summable_geometricWeight (s := 1 / 32) (q := 2) (by norm_num : (0 : ℝ) < 1 / 32 * 2)
  rw [ENNReal.tsum_add, tsum_ite_eq]
  refine (add_le_add (le_refl (1 : ℝ≥0∞)) ?_).trans_eq one_add_one_eq_two
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ ↦ i + L)
    (fun _ _ h ↦ Nat.add_right_cancel h)
    (fun j ↦ ENNReal.ofReal (geometricWeight (1 / 32) 2 j))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ geometricWeight_nonneg _ (by norm_num)) hws,
    tsum_geometricWeight_eq_one (by norm_num), ENNReal.ofReal_one]

/-- The deviations of all layers from depth `L` on, and the moments of the rare parts. -/
theorem layer_union_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ B a b t₀ g : ℝ, 1 ≤ B ∧ 0 < a ∧ 0 < b ∧ 0 ≤ t₀ ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ Q : TriadicCube d,
        (∀ (L : ℕ) (t : ℝ), t₀ ≤ t →
          M.P.toMeasure (⋃ i : ℕ, {ω | t < layerSquare M Q (i + L) ω}) ≤
            ENNReal.ofReal (B * Real.exp (-(b * t * (3 : ℝ) ^ (d * L))))) ∧
        ∀ j : ℕ, Measurable (layerRare M Q j) ∧
          ∫⁻ ω, layerRare M Q j ω ∂M.P.toMeasure ≤ ENNReal.ofReal (B * Real.exp (-(a / γ))) := by
  obtain ⟨B, a, b, t₀, g, hB, ha, hb, ht₀, hg, hlay⟩ := descendant_layer_estimates d hc
  let A : ℝ := 2 * ((d + 3 : ℕ) ^ d : ℝ)
  refine ⟨max B A, a, b, max t₀ (Real.log 2 / b), g, hB.trans (le_max_left _ _), ha, hb,
    ht₀.trans (le_max_left _ _), hg, ?_⟩
  intro γ hγ hγg M hM hrot Q
  have h (j : ℕ) := hlay γ hγ hγg M hM hrot Q j
  refine ⟨fun L t ht ↦ ?_, fun j ↦ ⟨(h j).2.1, (h j).2.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩⟩
  have hlog : Real.log 2 ≤ b * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).1 ((le_max_right _ _).trans ht)
  refine (layer_union d L (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) M.P.toMeasure _
    (A := ((d + 3 : ℕ) ^ d : ℝ)) (by positivity) hlog fun i ↦ ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  have h' := (h (i + L)).1 t ((le_max_left _ _).trans ht)
  simpa only [layerSquare, matchedError, hM.1] using h'

end

end QuenchedIntermittency
