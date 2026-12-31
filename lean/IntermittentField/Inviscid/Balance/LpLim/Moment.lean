module

public import IntermittentField.Inviscid.Balance.Lp.Energy
import IntermittentField.Inviscid.PreA.Affine

/-!
# Moment tools for the `L^p(ℙ)` upgrade (Lemma 7.3, last paragraph)

`sections/07-inviscid.tex:226-227`. `ivbal_energy_ofReal`: `|E_κ| ≤ c R_κ²` with `c = B S |ξ|²`, in `ℝ≥0∞`;
`ivbal_rpow_add_le`: `(a + b)^q ≤ 2^q (a^q + b^q)`; `ivbal_lintegral_split`: the Cauchy–Schwarz step
`∫ Λ ≤ a + ℙ(W)^{1/2} (∫ H)^{1/2}` if `Λ ≤ a` off `W` and `Λ ≤ H^{1/2}` on `W`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- `(a + b)^q ≤ 2^q (a^q + b^q)` for `q > 0`. -/
theorem ivbal_rpow_add_le (a b : ℝ≥0∞) {q : ℝ} (hq : 0 < q) : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h2 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h2 hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  gcongr
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

variable {d : ℕ} [NeZero d]

/-- **`|E_κ| ≤ c R_κ²`** in `ℝ≥0∞`, `c = B S |ξ|²`, if `|χ| ≤ B` and `σ̄_0(κ) ≤ S`. -/
theorem ivbal_energy_ofReal (M : ABKModel d) (κ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    {χ : Vec d → ℝ} {B S : ℝ} (hB : ∀ x, |χ x| ≤ B) (hS : sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 ≤ S) :
    ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, χ x * κ.1 * vecNormSq (ivbalGrad κ ω ξ x)| ≤
      ENNReal.ofReal (B * S * vecNormSq ξ) * ENNReal.ofReal (ivpre_R M κ ω) ^ 2 := by
  have hξ : 0 ≤ vecNormSq ξ := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hR1 := ivpre_one_le_R M κ ω
  have hσ : 0 ≤ sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 := (Annealed.sigmaBar _ _).2.le
  have hS0 : 0 ≤ S := hσ.trans hS
  have h1 := ivbal_energy_le M κ ω ξ hB
  have h2 : B * (sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 * ivpre_R M κ ω ^ 2 * vecNormSq ξ) ≤
      B * S * vecNormSq ξ * ivpre_R M κ ω ^ 2 := by
    have := mul_le_mul_of_nonneg_right hS (mul_nonneg hξ (sq_nonneg (ivpre_R M κ ω)))
    calc _ = B * (sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 * (vecNormSq ξ * ivpre_R M κ ω ^ 2)) := by ring
      _ ≤ B * (S * (vecNormSq ξ * ivpre_R M κ ω ^ 2)) := mul_le_mul_of_nonneg_left this hB0
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h1.trans (h2.trans_eq (by ring)))

omit [NeZero d] in
/-- **The Cauchy–Schwarz step**: `∫ Λ ≤ a + ℙ(W)^{1/2} (∫ H)^{1/2}` if `Λ ≤ a` off `W` and `Λ ≤ H^{1/2}` on `W`
(`ℙ` a probability measure; `Λ` need not be measurable). -/
theorem ivbal_lintegral_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ H : Ω → ℝ≥0∞} (hH : Measurable H) {W : Set Ω} (hW : MeasurableSet W) {a : ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, (ω ∉ W → Λ ω ≤ a) ∧ (ω ∈ W → Λ ω ≤ H ω ^ (1 / 2 : ℝ))) :
    ∫⁻ ω, Λ ω ∂P ≤ a + P W ^ (1 / 2 : ℝ) * (∫⁻ ω, H ω ∂P) ^ (1 / 2 : ℝ) := by
  have h1 : ∫⁻ ω, Λ ω ∂P ≤ ∫⁻ ω, (a + (W.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) * H ω ^ (1 / 2 : ℝ)) ∂P := by
    refine lintegral_mono_ae (h.mono fun ω ⟨h1, h2⟩ ↦ ?_)
    by_cases hω : ω ∈ W
    · simp only [Set.indicator_of_mem hω, one_mul]; exact (h2 hω).trans le_add_self
    · simp only [Set.indicator_of_notMem hω, zero_mul, add_zero]; exact h1 hω
  have hf : Measurable (W.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hW
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf.aemeasurable
    (hH.pow_const (1 / 2 : ℝ)).aemeasurable
  have e1 : ∫⁻ ω, (W.indicator fun _ ↦ (1 : ℝ≥0∞)) ω ^ (2 : ℝ) ∂P = P W := by
    rw [← lintegral_indicator_one hW]
    exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ W <;> simp [hω]
  have e2 : ∫⁻ ω, (H ω ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂P = ∫⁻ ω, H ω ∂P :=
    lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul]; norm_num
  rw [e1, e2] at hCS
  refine h1.trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl hCS

end IntermittentField
