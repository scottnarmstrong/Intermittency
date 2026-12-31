module

public import MatrixChaos.Energy.Pair.Moment
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.indep_log_norm_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-! # Independent stretch factors for restarted energy

Proposition 2.8(i) turns the length ratio of a fresh band into an independent scalar
with mean one after energy normalization.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The fixed-point chaos matrix of any band is almost surely nonsingular. -/
theorem sepChaos_ae_det_ne_zero (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, (sepChaos hX β t x ω).det ≠ 0 := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hEq⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  rw [hEq t]
  exact (Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1).mono
    fun _ h => h.trans_ne (Real.exp_ne_zero _)

private theorem pair_norm_pos {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < euclidNorm v := by
  apply Real.sqrt_pos.2
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm fun h => hv (dotProduct_self_eq_zero.1 h))

/-- The factor by which a band stretches the scalar energy in the current direction. -/
@[expose] noncomputable def pairStretch (σS2 σΩ2 β : ℝ) (u : ℝ≥0)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) *
    Real.exp (2 * Real.log (euclidNorm (A *ᵥ v) / euclidNorm v))

omit mΩ in
/-- The stretching factor is measurable in the band and the direction. -/
theorem measurable_pairStretch {𝒢 : MeasurableSpace Ω}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → Fin d → ℝ}
    (hA : Measurable[𝒢] A) (hv : Measurable[𝒢] v) (β : ℝ) (u : ℝ≥0) :
    Measurable[𝒢] (fun ω => pairStretch σS2 σΩ2 β u (A ω) (v ω)) := by
  have hn : Measurable (euclidNorm (d := d)) := by
    unfold euclidNorm dotProduct
    fun_prop
  have hm : Measurable[𝒢] (fun ω => A ω *ᵥ v ω) := by
    rw [measurable_pi_iff]
    intro i
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply j).comp hv)
  exact measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (Real.measurable_log.comp ((hn.comp hm).div (hn.comp hv)))))

/-- If the band is independent of the current direction and has the left Brownian
law, its scalar energy multiplier is independent of the past and has mean one. -/
theorem pairStretch_indep_integral (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hG : IsSlBrownian P G σS2 σΩ2)
    (β : ℝ) (u : ℝ≥0) {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → Fin d → ℝ}
    (hA : IdentDistrib A (leftBrownian hG β u) P P)
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hAi : Indep (MeasurableSpace.comap A inferInstance) 𝒢 P)
    (hv : Measurable[𝒢] v) (hv₀ : ∀ᵐ ω ∂P, v ω ≠ 0) :
    Indep (MeasurableSpace.comap (fun ω => pairStretch σS2 σΩ2 β u (A ω) (v ω)) inferInstance)
      𝒢 P ∧ Integrable (fun ω => pairStretch σS2 σΩ2 β u (A ω) (v ω)) P ∧
      ∫ ω, pairStretch σS2 σΩ2 β u (A ω) (v ω) ∂P = 1 := by
  let _ : MeasurableSpace Ω := mΩ
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hind, hL⟩ := indep_log_norm_leftBrownian
    (P₀ := P) (P₁ := P) (mΩ₁ := mΩ) hd hS.le hΩ hne hG β u h𝒢 hA hAi hv hv₀
  let c := tensorC σS2 σΩ2 * β ^ 2 * (u : ℝ)
  let L (ω : Ω) := Real.log (euclidNorm (A ω *ᵥ v ω) / euclidNorm (v ω))
  let F (z : ℝ) := Real.exp (-c) * Real.exp (2 * z)
  have hF : Measurable F := by dsimp [F]; fun_prop
  change Indep (MeasurableSpace.comap (F ∘ L) inferInstance) 𝒢 P ∧
    Integrable (F ∘ L) P ∧ ∫ ω, F (L ω) ∂P = 1
  refine ⟨indep_of_indep_of_le_left hind ?_, ?_, ?_⟩
  · exact (hF.comp (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap L inferInstance]
      L)).comap_le
  · exact (hL.integrable_comp (integrable_exp_mul_gaussianReal 2)).const_mul _
  · change ∫ ω, Real.exp (-c) * Real.exp (2 * L ω) ∂P = 1
    rw [integral_const_mul, ← mgf, mgf_gaussianReal hL, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    have hB : 0 ≤ tensorB d σS2 := by unfold tensorB; positivity
    rw [Real.coe_toNNReal _ (by positivity)]
    unfold c tensorA
    ring

/-- On nonsingular samples, multiplying the early matrix by the fresh band
multiplies its normalized quadratic form by the stretch factor. -/
theorem energyDensity_pairStretch_mul (β : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {e : Fin d → ℝ}
    (hB : B *ᵥ e ≠ 0) :
    Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) * euclidNorm ((A * B) *ᵥ e) ^ 2 =
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s)) * euclidNorm (B *ᵥ e) ^ 2) *
        pairStretch σS2 σΩ2 β (t - s) A (B *ᵥ e) := by
  rw [← mulVec_mulVec]
  have hv := pair_norm_pos hB
  have hw := pair_norm_pos (show A *ᵥ (B *ᵥ e) ≠ 0 from fun h =>
    hB (mulVec_injective_of_det_ne_zero hA (h.trans (mulVec_zero A).symm)))
  rw [pairStretch, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (div_pos hw hv), NNReal.coe_sub hst]
  have hc : -(tensorC σS2 σΩ2 * β ^ 2 * (s : ℝ)) +
      -(tensorC σS2 σΩ2 * β ^ 2 * ((t : ℝ) - s)) =
      -(tensorC σS2 σΩ2 * β ^ 2 * (t : ℝ)) := by ring
  rw [← hc, Real.exp_add]
  field_simp

end MatrixChaos.Energy
