module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Shell
import QuenchedIntermittency.Ext.Upd.Annulus.BandResponse
import QuenchedIntermittency.Ext.Upd.Annulus.CellCases
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Exports.ABKInputsP3

/-! # Splitting the response on each layer

The small-error response is a truncated square plus a deterministic
perturbation. The complementary part is controlled by a sixth moment.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace QuenchedIntermittency

/-- Average the two response estimates on a descendant layer. The upper
cutoff is two levels below the outer cube. -/
theorem descendant_layer_response {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 4 → γ ≤ g →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
        ∀ {M₀ : ℝ}, 0 ≤ M₀ → C * M₀ * Real.sqrt γ ≤ 1 →
          ∀ (n : ℤ) (j : ℕ), 2 ≤ j → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            (∀ l : ℤ, shellSize γ l Set.univ (ω l) ≤ ENNReal.ofReal M₀) →
            let Q := originCube d n
            let S := descendantsAtDepth Q j
            let E (P : TriadicCube d) := homogErrorS (1 / 32) 1
              (latticePt P.scale P.index) P.scale (coeffField M.nu P.scale ω).toFun (sigmaBar M P.scale)
            let Y P := if E P ≤ 1 then E P ^ 2 / γ else 0
            let R := ((S.card : ℝ≥0∞))⁻¹ * ∑ P ∈ S,
              if 1 < E P then ENNReal.ofReal (E P) ^ 6 else 0
            let f := ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (γ * (j : ℝ))) ^ 2
            let J P := coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2))
            ENNReal.ofReal (descendantsAverage Q j J) ≤
              ENNReal.ofReal (C * γ * descendantsAverage Q j Y) +
              ENNReal.ofReal (C * (1 + M₀) ^ 2 * f) * (ENNReal.ofReal γ + R) := by
  obtain ⟨D, g, hD, hg, hresp⟩ := band_response hd hc
  obtain ⟨A, hA, hcases⟩ := band_response_sq_cases hD
  let C := max D A
  have hC : 1 ≤ C := hD.trans (le_max_left _ _)
  have hCA : A ≤ C := le_max_right _ _
  refine ⟨C, g, hC, hg, ?_⟩
  intro γ hγ hγ₁ hγg M hM M₀ hM₀ hCγ n j hj ω hω hbound Q S E Y R f J
  have hγM : M.gamma = γ := hM.1
  have hlow : D * M₀ * Real.sqrt γ ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left D A) hM₀) (Real.sqrt_nonneg γ)).trans hCγ
  let t := C * (1 + M₀) ^ 2 * f
  let Z (P : TriadicCube d) := if 1 < E P then ENNReal.ofReal (E P) ^ 6 else 0
  have ht : 0 ≤ t := by dsimp only [t, f]; positivity
  have hY (P : TriadicCube d) : 0 ≤ Y P := by dsimp only [Y]; split <;> positivity
  have hJ (P : TriadicCube d) (_ : P ∈ S) : 0 ≤ J P := coarseJ_nonneg _ _ _
  have hpt (P : TriadicCube d) (hP : P ∈ S) :
      ENNReal.ofReal (J P) ≤ ENNReal.ofReal (C * γ * Y P) + ENNReal.ofReal t *
        (ENNReal.ofReal γ + Z P) := by
    have hk : P.scale = n - (j : ℤ) := scale_eq_sub_of_mem_descendantsAtDepth hP
    have hkm : P.scale ≤ n - 2 := by rw [hk]; omega
    let r : ℝ := ((n - 2 - P.scale : ℤ) : ℝ)
    have hr : 0 ≤ r := by dsimp only [r]; exact_mod_cast sub_nonneg.2 hkm
    have hrj : r ≤ (j : ℝ) := by dsimp only [r]; push_cast; push_cast [hk]; linarith
    let p : ℝ := (3 : ℝ) ^ (γ * r)
    have hp : 1 ≤ p := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le hr)
    have hE : 0 ≤ E P := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) _ _ _ _ _
    have h := hresp M hM.2.1 (hγM.symm ▸ hγg) (hγM.symm ▸ hγ₁)
      hkm P.index hM₀ ω hω (hγM.symm ▸ hbound)
    have hcube : openCubeSet P = cube (latticePt P.scale P.index) P.scale := openCubeSet_eq_cube P
    have hrespP : Real.sqrt (J P) ≤ 2 * (D * (1 + E P + D * M₀ * Real.sqrt γ) ^ 2 *
        (E P + D * M₀ * Real.sqrt γ) + D * (1 + M₀) * (r + 1) * Real.sqrt γ * p *
          (1 + D * (1 + E P + D * M₀ * Real.sqrt γ) ^ 2 * (E P + D * M₀ * Real.sqrt γ))) := by
      simpa only [J, hcube, hγM] using h
    have hcase := hcases (hJ P hP) hE hM₀ hγ (hγ₁.trans (by norm_num)) hr hp hlow hrespP
    have hfac : A * (1 + M₀) ^ 2 * (r + 1) ^ 2 * p ^ 2 ≤ t := by
      have hpj : p ≤ (3 : ℝ) ^ (γ * (j : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hrj hγ.le)
      dsimp only [t, f]
      have hR : (r + 1)^2 ≤ ((j : ℝ) + 1)^2 :=
        pow_le_pow_left₀ (by linarith only [hr]) (show r + 1 ≤ (j : ℝ) + 1 by linarith only [hrj]) 2
      have hP : p^2 ≤ ((3 : ℝ) ^ (γ * (j : ℝ)))^2 :=
        pow_le_pow_left₀ (zero_le_one.trans hp) hpj 2
      calc
        _ = (A * (1 + M₀)^2) * ((r + 1)^2 * p^2) := by ring
        _ ≤ (C * (1 + M₀)^2) * (((j : ℝ) + 1)^2 * ((3 : ℝ) ^ (γ * (j : ℝ)))^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCA (sq_nonneg _))
            (mul_le_mul hR hP (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)
        _ = _ := by ring
    by_cases hsmall : E P ≤ 1
    · simp only [Y, Z, ite_eq_left hsmall, ite_eq_right (not_lt.mpr hsmall), add_zero]
      rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add (by positivity) (mul_nonneg ht hγ.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc C, mul_div_cancel₀ _ hγ.ne']
      refine (hcase.trans_eq ?_).trans (add_le_add
        (mul_le_mul_of_nonneg_right hCA (sq_nonneg _)) (mul_le_mul_of_nonneg_right hfac hγ.le))
      rw [ite_eq_left hsmall]
      ring
    · simp only [Y, Z, ite_eq_right hsmall, ite_eq_left (lt_of_not_ge hsmall), mul_zero,
        ENNReal.ofReal_zero, zero_add]
      have hR : J P ≤ t * E P ^ 6 := by
        refine hcase.trans ?_
        rw [ite_eq_right hsmall, ← mul_assoc]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfac (pow_nonneg hE 6)
      refine (ENNReal.ofReal_le_ofReal hR).trans ?_
      rw [ENNReal.ofReal_mul ht, ENNReal.ofReal_pow hE]
      exact mul_le_mul_right (le_add_self) _
  have havg (F : TriadicCube d → ℝ) (hF : ∀ P ∈ S, 0 ≤ F P) :
      ENNReal.ofReal (descendantsAverage Q j F) =
        ((S.card : ℝ≥0∞))⁻¹ * ∑ P ∈ S, ENNReal.ofReal (F P) := by
    dsimp only [descendantsAverage]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hF]
    exact_mod_cast (Finset.card_pos.mpr (descendantsAtDepth_nonempty Q j))
  rw [havg J hJ]
  have hN : (S.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (descendantsAtDepth_nonempty Q j)
  refine (mul_le_mul_right (Finset.sum_le_sum hpt) _).trans_eq ?_
  have hCY (P : TriadicCube d) : ENNReal.ofReal (C * γ * Y P) =
      ENNReal.ofReal (C * γ) * ENNReal.ofReal (Y P) := ENNReal.ofReal_mul (by positivity)
  simp_rw [hCY]
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_left_comm ((S.card : ℝ≥0∞))⁻¹ (ENNReal.ofReal (C * γ)),
    ← havg Y (fun P _ ↦ hY P), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_left_comm ((S.card : ℝ≥0∞))⁻¹ (ENNReal.ofReal t), Finset.sum_add_distrib,
    mul_add, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hN (by simp), one_mul]

end QuenchedIntermittency
