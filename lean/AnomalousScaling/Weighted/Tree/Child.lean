module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.Tactic.NormNum

/-!
# Passing the tree estimate from a child to its parent

The conditional estimate of AZ `sections/08-weighted.tex:586–589`. Conditional Lebesgue
expectations allow the induction to be used before finiteness of the maximal observable is known.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} {m g v : MeasurableSpace Ω} {μ : @Measure Ω m}

theorem tree_condLExp_tower [IsFiniteMeasure μ] (hgv : g ≤ v) (hv : v ≤ m)
    (F : Ω → ℝ≥0∞) :
    μ⁻[μ⁻[F | v] | g] =ᵐ[μ] μ⁻[F | g] := by
  refine ae_eq_condLExp (hgv.trans hv) μ F (measurable_condLExp _ _ _) fun s hs ↦ ?_
  rw [setLIntegral_condLExp (hgv.trans hv) μ _ hs, setLIntegral_condLExp hv μ _ (hgv s hs)]

private theorem tree_condLExp_fourthRoot_le_eighthRoot [IsProbabilityMeasure μ] (hg : g ≤ m)
    {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ F η ^ (4 : ℝ) | g] ω ^ (1 / 4 : ℝ) ≤
      μ⁻[fun η ↦ F η ^ (8 : ℝ) | g] ω ^ (1 / 8 : ℝ) := by
  have H := wtCondLExp_holder hg (hF.pow_const (4 : ℝ)) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    Real.HolderConjugate.two_two
  filter_upwards [H] with ω ho
  have ho' : μ⁻[fun η ↦ F η ^ (4 : ℝ) | g] ω ≤
      μ⁻[fun η ↦ F η ^ (8 : ℝ) | g] ω ^ (1 / 2 : ℝ) := by
    simpa only [mul_one, ENNReal.one_rpow, condLExp_const hg μ, ← ENNReal.rpow_mul,
      show (4 : ℝ) * 2 = 8 by norm_num] using ho
  have h := ENNReal.rpow_le_rpow ho' (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num] at h

/-- The probability step in (e.wt.child). Here `F = Y_v^p S_v^flat`, `Ξ` is the conditional
size at the child, `Φ` its shell weight, and `K = (C_tr t)^p M_{a-1}`. -/
theorem tree_child_condLExp_le [IsProbabilityMeasure μ] (hgv : g ≤ v) (hv : v ≤ m)
    {G F Ξ Φ B : Ω → ℝ≥0∞} {p : ℝ} {K : ℝ≥0∞}
    (hG : Measurable[v] G) (hF : AEMeasurable F μ) (hΞ : Measurable[v] Ξ)
    (hΦ : Measurable[v] Φ)
    (hchild : ∀ᵐ ω ∂μ, μ⁻[F | v] ω ≤ K * Ξ ω * Φ ω)
    (hsize : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Ξ η ^ (2 : ℝ) | g] ω ≤ 8)
    (hweight : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Φ η ^ (8 : ℝ) | g] ω ^ (1 / 8 : ℝ) ≤ B ω) :
    ∀ᵐ ω ∂μ, μ⁻[fun η ↦ G η ^ p * F η | g] ω ≤
      K * ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * B ω) *
        μ⁻[fun η ↦ G η ^ (4 * p) | g] ω ^ (1 / 4 : ℝ) := by
  let H := fun η ↦ G η ^ p
  let J := fun η ↦ H η * Φ η
  have hH : AEMeasurable H μ := ((hG.pow_const p).mono hv le_rfl).aemeasurable
  have hΦm := (hΦ.mono hv le_rfl).aemeasurable (μ := μ)
  have hΞm := (hΞ.mono hv le_rfl).aemeasurable (μ := μ)
  have hg := hgv.trans hv
  have houter := wtCondLExp_holder hg (hH.mul hΦm) hΞm Real.HolderConjugate.two_two
  have hinner := wtCondLExp_holder hg (hH.pow_const (2 : ℝ)) (hΦm.pow_const (2 : ℝ))
    Real.HolderConjugate.two_two
  have hpow : (fun η ↦ J η ^ (2 : ℝ)) = fun η ↦ H η ^ (2 : ℝ) * Φ η ^ (2 : ℝ) :=
    funext fun η ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hHpow : (fun η ↦ (H η ^ (2 : ℝ)) ^ (2 : ℝ)) = fun η ↦ G η ^ (4 * p) := by
    funext η
    dsimp only [H]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show p * (2 * 2) = 4 * p by ring]
  have hΦpow : (fun η ↦ (Φ η ^ (2 : ℝ)) ^ (2 : ℝ)) = fun η ↦ Φ η ^ (4 : ℝ) := by
    funext η
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
  have hinner' : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ J η ^ (2 : ℝ) | g] ω ≤
      μ⁻[fun η ↦ G η ^ (4 * p) | g] ω ^ (1 / 2 : ℝ) *
        μ⁻[fun η ↦ Φ η ^ (4 : ℝ) | g] ω ^ (1 / 2 : ℝ) := by
    rw [hpow, ← hHpow, ← hΦpow]
    exact hinner
  have htower := tree_condLExp_tower (μ := μ) hgv hv (fun η ↦ H η * F η)
  have hstep : μ⁻[fun η ↦ H η * F η | v] ≤ᵐ[μ] fun η ↦ K * (J η * Ξ η) := by
    filter_upwards [wtCondLExp_mul_of_measurable hv (hG.pow_const p) hF, hchild] with η he hb
    rw [he]
    exact (mul_le_mul_right hb (H η)).trans_eq (by dsimp only [J]; ac_rfl)
  filter_upwards [htower, condLExp_mono (mΩ := g) hstep, houter, hinner', hsize, hweight,
    tree_condLExp_fourthRoot_le_eighthRoot hg hΦm,
    condLExp_smul (mΩ := g) (fun η ↦ J η * Ξ η) ((hH.mul hΦm).mul hΞm) K]
    with ω ht hs ho hi hξ hφ hfour hk
  change μ⁻[fun η ↦ H η * F η | g] ω ≤ _
  rw [← ht]
  refine hs.trans ?_
  change μ⁻[K • (fun η ↦ J η * Ξ η) | g] ω ≤ _
  rw [hk]
  have hJ : μ⁻[fun η ↦ J η ^ (2 : ℝ) | g] ω ^ (1 / 2 : ℝ) ≤
      μ⁻[fun η ↦ G η ^ (4 * p) | g] ω ^ (1 / 4 : ℝ) * B ω := by
    have hh := ENNReal.rpow_le_rpow hi (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hh
    exact hh.trans (mul_le_mul_right (hfour.trans hφ) _)
  exact (mul_le_mul_right (ho.trans
    (mul_le_mul' hJ (ENNReal.rpow_le_rpow hξ (by norm_num)))) K).trans_eq (by ac_rfl)

end AnomalousScaling.Weighted
