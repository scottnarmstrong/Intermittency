module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import ScalarMultifractal.Convex.Stieltjes.Parabola
import ScalarMultifractal.Frozen.dim_lower

/-! # The slopes of the pressure at the order one (proof of Theorem 3.15, Steps 1 and 2)

Source: `sections/10-typical.tex:38-42`. A convex `μ_q` which is within `Cγ/h` of `2γ q(q - 1)/(d + 2)` near `q = 1` has
one-sided derivatives within `(1 + 2C) γ h^{-1/2}` of `2γ/(d + 2)` there. By Theorem 3.1, `μ_1 = 0`, and the right
derivative bounds the lower local dimensions. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Typical

/-- **Step 1**: convexity of `μ_q = ξ_{2q} - γq`, and the one-sided derivatives of `μ_q` and `T(q) = d(q - 1) - μ_q` at one. -/
theorem exists_slopes_at_one (d : ℕ) {ξe : ℝ → ℝ} {γ h C : ℝ} (hγ : 0 < γ) (hh : 16 ≤ h) (hC : 0 < C)
    (hγC : γ ≤ 1 / (2 + 2 * C)) (hconv : ConvexOn ℝ (Set.Icc (3 / 2) (5 / 2)) ξe)
    (hbound : ∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), |ξe p - γ * growthExponent d p| ≤ C * γ / h) :
    ConvexOn ℝ (Set.Icc (3 / 4 : ℝ) (5 / 4)) (fun q ↦ ξe (2 * q) - γ * q) ∧
    ∃ mplus mminus : ℝ,
      HasDerivWithinAt (fun q ↦ ξe (2 * q) - γ * q) mplus (Set.Ioi 1) 1 ∧
      HasDerivWithinAt (fun q ↦ ξe (2 * q) - γ * q) mminus (Set.Iio 1) 1 ∧
      HasDerivWithinAt (fun q ↦ (d : ℝ) * (q - 1) - (ξe (2 * q) - γ * q)) ((d : ℝ) - mplus) (Set.Ioi 1) 1 ∧
      HasDerivWithinAt (fun q ↦ (d : ℝ) * (q - 1) - (ξe (2 * q) - γ * q)) ((d : ℝ) - mminus) (Set.Iio 1) 1 ∧
      |((d : ℝ) - mplus) - d + 2 * γ / (d + 2)| ≤ (1 + 2 * C) * γ * h ^ (-(1 / 2 : ℝ)) ∧
      |((d : ℝ) - mminus) - d + 2 * γ / (d + 2)| ≤ (1 + 2 * C) * γ * h ^ (-(1 / 2 : ℝ)) ∧
      mplus ≤ 1 ∧ mminus ≤ 1 := by
  have hm : ConvexOn ℝ (Set.Icc (3 / 4 : ℝ) (5 / 4)) fun q ↦ ξe (2 * q) - γ * q := by
    refine ((hconv.comp_linearMap (LinearMap.lsmul ℝ ℝ 2)).subset (fun q hq ↦ ?_) (convex_Icc _ _)).sub
      ((LinearMap.lsmul ℝ ℝ γ).concaveOn (convex_Icc _ _))
    exact ⟨by simpa using (by linarith [hq.1] : (3 / 2 : ℝ) ≤ 2 * q), by simpa using (by linarith [hq.2] : 2 * q ≤ (5 / 2 : ℝ))⟩
  have h1 : (1 : ℝ) ∈ interior (Set.Icc (3 / 4 : ℝ) (5 / 4)) := by
    rw [interior_Icc]
    norm_num
  have hR := hm.hasDerivWithinAt_rightDeriv_of_mem_interior h1
  have hL := hm.hasDerivWithinAt_leftDeriv_of_mem_interior h1
  have hlin (s : Set ℝ) : HasDerivWithinAt (fun q : ℝ ↦ (d : ℝ) * (q - 1)) d s 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (d : ℝ)).hasDerivWithinAt
  have hle := hm.leftDeriv_le_rightDeriv_of_mem_interior h1
  have hh0 : 0 < h := by linarith
  -- the step `δ = h^{-1/2} ≤ 1/4`
  set δ : ℝ := h ^ (-(1 / 2 : ℝ))
  have hδ : 0 < δ := by positivity
  have hδ2 : δ * δ = 1 / h := by
    rw [← Real.rpow_add hh0, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hδ4 : δ ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [sq, hδ2]
    exact (one_div_le_one_div_of_le (by norm_num) hh).trans_eq (by norm_num)
  have ha : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have key (t : ℝ) (ht : t ∈ Set.Icc (derivWithin (fun q ↦ ξe (2 * q) - γ * q) (Set.Iio 1) 1)
      (derivWithin (fun q ↦ ξe (2 * q) - γ * q) (Set.Ioi 1) 1)) :
      |((d : ℝ) - t) - d + 2 * γ / (d + 2)| ≤ (1 + 2 * C) * γ * δ := by
    have := Convex.Stieltjes.abs_sub_le_of_near_parabola (c := 2 * γ / ((d : ℝ) + 2)) (ε := C * γ / h) hm h1 hδ
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (fun q hq ↦ ?_) ht
    · rw [← abs_neg]
      refine le_trans (le_of_eq ?_) (this.trans ?_)
      · congr 1
        ring
      · have e : 2 * (C * γ / h) / δ = 2 * C * γ * δ := by
          rw [div_eq_iff hδ.ne', mul_assoc, hδ2]
          ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_right ha hδ.le]
    · have hq' : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
        rcases hq with rfl | rfl | rfl <;> constructor <;> linarith
      convert hbound (2 * q) ⟨by linarith [hq'.1], by linarith [hq'.2]⟩ using 2
      simp only [growthExponent]
      field_simp
      ring
  have hone {t : ℝ} (ht : |((d : ℝ) - t) - d + 2 * γ / (d + 2)| ≤ (1 + 2 * C) * γ * δ) : t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hγC
    have h2 : (1 + 2 * C) * γ * δ ≤ (1 + 2 * C) * γ * 1 := by
      gcongr
      linarith
    linarith [(abs_le.1 ht).1]
  have hp := key _ ⟨hle, le_rfl⟩
  have hn := key _ ⟨le_rfl, hle⟩
  exact ⟨hm, _, _, hR, hL, (hlin _).sub hR, (hlin _).sub hL, hp, hn, hone hp, hone hn⟩

/-- **Step 2**: `ξ_2 = γ`, and the lower local dimensions of `τ` and of all `μ_ξ` are almost everywhere at least
`d - μ'_+(1)`, on one event. -/
theorem exists_lower_at_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξe : ℝ → ℝ,
      (∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q)) →
      ξe 2 = γ ∧ ∀ mplus : ℝ, HasDerivWithinAt (fun q ↦ ξe (2 * q) - γ * q) mplus (Set.Ioi 1) 1 →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ x ∂energyMeasureOf s (μ ω) hA,
            (((d : ℝ) - mplus : ℝ) : EReal) ≤ lowerLocalDim (energyMeasureOf s (μ ω) hA) x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, crg, C, hγB, -, -, H⟩ := dim_lower d hd cstar hcstar κ hκ
  refine ⟨γB, hγB, fun γ hγ hle M hM hrot ξe hξ ↦ ?_⟩
  obtain ⟨h4, H⟩ := H γ hγ hle
  obtain ⟨μe, hμe, -, -, h1, -, m, hm, -, -, -, hdim⟩ := H M hM hrot
  have heq {q : ℝ} (hq : q ∈ Set.Icc (1 : ℝ) (5 / 4)) : ξe (2 * q) - γ * q = μe q :=
    (hμe q ⟨hq.1, by linarith [hq.2]⟩).2 _ (hξ q ⟨by linarith [hq.1], hq.2⟩)
  have h2 : ξe (2 * 1) - γ * 1 = 0 := (heq ⟨le_rfl, by norm_num⟩).trans h1
  refine ⟨by rw [mul_one] at h2; linarith, fun mplus hmp μ hμ ↦ ?_⟩
  obtain rfl : mplus = m := by
    refine tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 hmp) (hm.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 5 / 4 by norm_num)] with q hq
    rw [slope_def_field, h2, sub_zero, heq ⟨hq.1.le, hq.2⟩]
  filter_upwards [hdim μ hμ] with ω ⟨hA, ⟨hτ, _, hs⟩, _⟩
  refine ⟨hA, fun s ↦ ?_⟩
  cases s with
  | none => exact hτ
  | some ξ => exact hs ξ.1 ξ.2

end ScalarMultifractal.Typical
