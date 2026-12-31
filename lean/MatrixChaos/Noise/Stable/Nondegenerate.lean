module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Frozen.tendsto_energyM_energyLimit

/-! # The trace variance of the limit mixture is nondegenerate

`sections/10-pf-noise.tex:56–57` (Step 5). For `f ≥ 0` in `C_c`, not zero, and `a_E < 2d`, the
random variable `∫ f² dν = ∫ f² d tr 𝓜_∞` is not almost surely zero, because `E[𝓜_∞(A)] = |A| Id`
(`tendsto_energyM_energyLimit`) and `f² ≥ δ² 1_A` on a set `A` of positive volume. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- For `β² < d(d+2)/2`, the energy exponent `a_E = 8 σ_S² β²/(d+2)` (with `σ_S² = 1/2`) is below
`2d`. -/
theorem stable_energyExponent_lt (hγ' : β ^ 2 < d * (d + 2) / 2) :
    energyExponent d (1 / 2) β < 2 * d := by
  have h2 : (0 : ℝ) < d + 2 := by positivity
  have : energyExponent d (1 / 2) β = 4 * β ^ 2 / (d + 2) := by
    simp only [energyExponent, tensorB]
    field_simp
  rw [this, div_lt_iff₀ h2]
  nlinarith

/-- `∫ f² dν_ω` is not almost surely zero. -/
theorem stable_not_ae_integral_sq_eq_zero (hd : 2 ≤ d) (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (hβ : β ≠ 0)
    (haE : energyExponent d (1 / 2) β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (hf : f ≠ 0) :
    ¬ ∀ᵐ ω ∂P, ∫ x, f x ^ 2 ∂ν ω = 0 := by
  intro hae
  obtain ⟨q, hq, hmain⟩ := tendsto_energyM_energyLimit hd (by norm_num) (by norm_num) hk₀ hX hβ haE
  obtain ⟨x₀, hx₀⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    exact hf (funext fun x => not_not.1 (not_exists.1 h x))
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf0 x₀) (Ne.symm hx₀)
  obtain ⟨δ, A, hδ0, hAo, hAb, hApos, hAle⟩ : ∃ (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))),
      0 < δ ∧ IsOpen A ∧ Bornology.IsBounded A ∧ 0 < volume A ∧ ∀ x ∈ A, δ ≤ f x := by
    refine ⟨f x₀ / 2, f ⁻¹' Set.Ioi (f x₀ / 2), by positivity, isOpen_Ioi.preimage hfc,
      hfs.isCompact.isBounded.subset fun x hx => subset_tsupport _ ?_, ?_, fun x hx => le_of_lt hx⟩
    · exact ne_of_gt ((half_pos hpos).trans (show f x₀ / 2 < f x from hx))
    · exact (isOpen_Ioi.preimage hfc).measure_pos volume ⟨x₀, by
        show f x₀ / 2 < f x₀
        linarith⟩
  obtain ⟨hmem, -, hmean⟩ := hmain A hAo.measurableSet hAb ν dens hν
  have hint (i : Fin d) : Integrable (fun ω => symRadonApply (ν ω) (dens ω) A i i) P :=
    (hmem i i).integrable (ENNReal.one_le_ofReal.2 hq.le)
  have h1 : ∫ ω, (symRadonApply (ν ω) (dens ω) A).trace ∂P = d * (volume A).toReal := by
    have h := congrArg Matrix.trace hmean
    simp only [Matrix.trace, Matrix.diag_apply, matrixIntegral, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h ⊢
    rw [integral_finsetSum _ fun i _ => hint i]
    exact h
  have h2 : ∀ᵐ ω ∂P, (symRadonApply (ν ω) (dens ω) A).trace = 0 := by
    filter_upwards [hae] with ω hω
    have h := hν.1 ω
    have := h.locallyFinite
    rw [h.trace_symRadonApply hAo.measurableSet hAb.measure_lt_top.ne]
    have hcs : HasCompactSupport (fun x => f x ^ 2) := by
      exact HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) hfs (by simp)
    have hfi : Integrable (fun x => f x ^ 2) (ν ω) :=
      (hfc.pow 2).integrable_of_hasCompactSupport hcs
    have hnn : ∀ x, 0 ≤ A.indicator (fun _ => δ ^ 2) x := fun x =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg δ) x
    have hmono : ∀ x, A.indicator (fun _ => δ ^ 2) x ≤ f x ^ 2 := fun x => by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ hδ0.le (hAle x hx) 2
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _
    have hle : ∫ x, A.indicator (fun _ => δ ^ 2) x ∂ν ω ≤ ∫ x, f x ^ 2 ∂ν ω :=
      integral_mono_of_nonneg (ae_of_all _ hnn) hfi (ae_of_all _ hmono)
    rw [hω, integral_indicator_const _ hAo.measurableSet] at hle
    have h3 : δ ^ 2 * (ν ω).real A ≤ 0 := by simpa [mul_comm] using hle
    have h4 : 0 ≤ (ν ω).real A := measureReal_nonneg
    nlinarith [pow_pos hδ0 2]
  rw [integral_congr_ae h2, integral_zero] at h1
  have : 0 < (d : ℝ) * (volume A).toReal := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.trans_lt' (by norm_num)
    exact mul_pos hd0 (ENNReal.toReal_pos hApos.ne' hAb.measure_lt_top.ne)
  linarith

end MatrixChaos.Noise
