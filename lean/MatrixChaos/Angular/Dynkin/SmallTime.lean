module

public import MatrixChaos.Angular.Dynkin.Markov
public import MatrixChaos.Angular.Dynkin.Covariance
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import MatrixChaos.Angular.Dynkin.Taylor
import MatrixChaos.Angular.SmallTime.Expansion
import MatrixChaos.Frozen.identDistrib_transpose_brownianSL
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The uniform small-time expansion for compactly supported tests -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularDynkin_hessian_entries_bounded
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Fin d → ℝ,
      (∑ i, ∑ j, |fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single j 1)|) ≤ B := by
  let H := fderiv ℝ (fderiv ℝ g)
  have hcH : HasCompactSupport H := (hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hH : Continuous H :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hex : ∃ B : ℝ, ∀ y : Fin d → ℝ, ‖H y‖ ≤ B :=
    HasCompactSupport.exists_bound_of_continuous (f := H) hcH hH
  obtain ⟨B, hB⟩ := hex
  let J : ℝ := ∑ i : Fin d, ‖(Pi.single i 1 : Fin d → ℝ)‖
  refine ⟨max B 0 * J ^ 2, by positivity, fun y => ?_⟩
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, max B 0 * ‖(Pi.single i 1 : Fin d → ℝ)‖ *
        ‖(Pi.single j 1 : Fin d → ℝ)‖ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← Real.norm_eq_abs]
      refine ((H y (Pi.single i 1)).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((H y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hB y).trans (le_max_left _ _)) (norm_nonneg _))
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, J]; ring

/-- Uniform small-time generator expansion with polynomial weights in the starting point. -/
theorem angularTransition_smallTime (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ y : Fin d → ℝ,
      |angularTransition hG s g y - g y - (s : ℝ) * angularGenerator g y| ≤
        ε * s * euclidNorm y ^ 2 +
          K * (s : ℝ) ^ ((3 : ℝ) / 2) * (euclidNorm y ^ 2 + euclidNorm y ^ 3) := by
  obtain ⟨D₂, hD₂, h₂⟩ := integral_euclidNorm_mulVec_brownianSL_sub_rpow_le hd hG 2 le_rfl
  obtain ⟨D₃, hD₃, h₃⟩ := integral_euclidNorm_mulVec_brownianSL_sub_rpow_le hd hG 3 (by norm_num)
  obtain ⟨Q, hQ, hquad⟩ := angularDynkin_quadratic_bound hd hG
  obtain ⟨M, hM, hsum⟩ := angularDynkin_hessian_entries_bounded hg hc
  let LL : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
  let A := ‖LL‖
  have hA : 0 ≤ A := norm_nonneg _
  let e := ε / (1 + A ^ 2 * D₂)
  have he' : 0 < e := by dsimp only [e]; positivity
  obtain ⟨C₀, hC₀, hrem⟩ := angularDynkin_taylor_remainder hg hc he'
  let C := C₀ * A ^ 3
  have hC : 0 ≤ C := mul_nonneg hC₀ (pow_nonneg hA _)
  refine ⟨C * D₃ + Q * M, by positivity, ?_⟩
  intro s hs y
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let Δ := fun ω => (brownianSL hG s ω - 1) *ᵥ y
  let L := fderiv ℝ g y
  let B := fderiv ℝ (fderiv ℝ g) y
  let R := fun ω => g (y + Δ ω) - g y - L (Δ ω) - B (Δ ω) (Δ ω) / 2
  have hnorm (v : Fin d → ℝ) : ‖v‖ ≤ A * euclidNorm v := by
    have h := LL.le_opNorm (WithLp.toLp 2 v)
    change ‖v‖ ≤ A * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ at h
    simp only [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs] at h
    simpa only [euclidNorm, dotProduct, ← pow_two] using h
  let : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hm : Measurable Δ :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp
      ((brownianSL hG s).measurable.sub measurable_const)
  obtain ⟨hI₂, hE₂⟩ := h₂ s hs y
  obtain ⟨hI₃, hE₃⟩ := h₃ s hs y
  simp only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hI₂ hE₂
  have hp3 (r : ℝ) : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 3
  simp only [hp3] at hI₃ hE₃
  have hr (ω : Ω) : ‖R ω‖ ≤ (e * A ^ 2) * euclidNorm (Δ ω) ^ 2 + C * euclidNorm (Δ ω) ^ 3 := by
    have h := hrem y (Δ ω)
    refine h.trans ?_
    have hle := hnorm (Δ ω)
    calc
      _ ≤ (e + C₀ * (A * euclidNorm (Δ ω))) * (A * euclidNorm (Δ ω)) ^ 2 := by
        have hδ : 0 ≤ euclidNorm (Δ ω) := Real.sqrt_nonneg _
        gcongr
      _ = _ := by dsimp only [C]; ring
  have hgm := hg.continuous.measurable
  have hR : Integrable R P :=
    ((hI₂.const_mul (e * A ^ 2)).add (hI₃.const_mul C)).mono'
      (show Measurable R by
        dsimp only [R]; fun_prop).aestronglyMeasurable (ae_of_all _ hr)
  have hRE : |∫ ω, R ω ∂P| ≤
      ε * (s : ℝ) * euclidNorm y ^ 2 + (C * D₃) * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm R).trans ?_
    refine (integral_mono hR.norm ((hI₂.const_mul (e * A ^ 2)).add (hI₃.const_mul C)) hr).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hI₂.const_mul (e * A ^ 2)) (hI₃.const_mul C), integral_const_mul, integral_const_mul]
    have heD : e * A ^ 2 * D₂ ≤ ε := by
      dsimp only [e]
      have h := (div_mul_cancel₀ ε (show 1 + A ^ 2 * D₂ ≠ 0 by positivity))
      nlinarith only [h, he'.le]
    calc
      _ ≤ (e * A ^ 2) * (D₂ * (s : ℝ) * euclidNorm y ^ 2) +
          C * (D₃ * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hE₂ (mul_nonneg he'.le (sq_nonneg _))) (mul_le_mul_of_nonneg_left hE₃ hC)
      _ = (e * A ^ 2 * D₂) * (s : ℝ) * euclidNorm y ^ 2 +
          (C * D₃) * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 3 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨hIΔ, hmΔ⟩ := integral_mulVec_brownianSL_sub_eq_zero hd hG s y
  obtain ⟨hIQ, hEQ⟩ := hquad s hs g y
  have hL : Integrable (fun ω => L (Δ ω)) P := L.integrable_comp hIΔ
  have hEL : (∫ ω, L (Δ ω) ∂P) = 0 := by rw [L.integral_comp_comm hIΔ, hmΔ, map_zero]
  have hdecomp (ω : Ω) : g (brownianSL hG s ω *ᵥ y) =
      ((R ω + g y) + L (Δ ω)) + B (Δ ω) (Δ ω) / 2 := by
    have hy : y + Δ ω = brownianSL hG s ω *ᵥ y := by
      simp only [Δ, sub_mulVec, one_mulVec, add_sub_cancel]
    simp only [R, hy]
    ring
  have hlt : angularTransition hG s g y = ∫ ω, g (brownianSL hG s ω *ᵥ y) ∂P := by
    exact ((identDistrib_transpose_brownianSL hd hG s).comp
      (hg.continuous.comp (continuous_id.matrix_mulVec continuous_const)).measurable).integral_eq
  rw [hlt]
  simp_rw [hdecomp]
  change Integrable (fun ω => B (Δ ω) (Δ ω) / 2) P at hIQ
  have hconst : Integrable (fun _ : Ω => g y) P := integrable_const _
  have hR₀ : Integrable (fun ω => R ω + g y) P := hR.add hconst
  have hR₁ : Integrable (fun ω => R ω + g y + L (Δ ω)) P := hR₀.add hL
  rw [integral_add hR₁ hIQ, integral_add hR₀ hL, integral_add hR hconst,
    hEL, add_zero, integral_const, probReal_univ, one_smul]
  rw [show (∫ ω, R ω ∂P) + g y + (∫ ω, B (Δ ω) (Δ ω) / 2 ∂P) -
      g y - (s : ℝ) * angularGenerator g y =
      (∫ ω, R ω ∂P) + ((∫ ω, B (Δ ω) (Δ ω) / 2 ∂P) -
        (s : ℝ) * angularGenerator g y) by ring]
  refine (abs_add_le ..).trans (add_le_add hRE hEQ |>.trans ?_)
  have hy : 0 ≤ euclidNorm y := Real.sqrt_nonneg _
  calc
    _ ≤ ε * (s : ℝ) * euclidNorm y ^ 2 +
        (C * D₃) * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 3 +
        Q * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 2 * M := by gcongr; exact hsum y
    _ ≤ _ := by
      have ht : 0 ≤ (s : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg s.coe_nonneg _
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hQ hM) ht) (pow_nonneg hy 3),
        mul_nonneg (mul_nonneg (mul_nonneg hC hD₃) ht) (sq_nonneg (euclidNorm y))]

end MatrixChaos
