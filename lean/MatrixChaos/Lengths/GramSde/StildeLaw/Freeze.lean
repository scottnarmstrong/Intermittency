module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.GramSde.Eq.Orth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Common.RandomPoint.Freezing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # One step of the integral process: freezing an orthogonal conjugation

`D = S_b - S_a` has the same law as `Rᵗ D R` for `R` orthogonal, and is independent of the past `𝒢`;
for `Y` orthogonal, `U` measurable for `𝒢` and `H` a bounded weight measurable for `𝒢`,
`E[H f(U + Yᵗ D Y)] = E[H g(U)]` with `g(u) = E f(u + D)` (`sections/06-pf-brownian.tex:47`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 : ℝ}

omit [IsProbabilityMeasure P] in
/-- Orthogonal conjugation does not change the law of an increment of a Brownian motion. -/
theorem gram_identDistrib_conj (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0) {a b : ℝ≥0} (hab : a ≤ b)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    IdentDistrib (fun ω => Rᵀ * (S b ω - S a ω) * R) (fun ω => S b ω - S a ω) P P := by
  have hR' : Rᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa using hR
  have h := (hS.shift a).identDistrib_fdd ((hS.shift a).conj hd hR') (n := 1) (fun _ => b - a)
  have h1 := h.comp (measurable_pi_apply (0 : Fin 1))
  rw [add_tsub_cancel_of_le hab] at h1
  exact h1.symm

/-- Freezing: the conjugated increment is averaged against the past as the increment itself. -/
theorem gram_integral_freeze (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0) {a b : ℝ≥0} (hab : a ≤ b)
    (𝓕 : Filtration ℝ≥0 mΩ)
    (hind : Indep (MeasurableSpace.comap (fun ω => S b ω - S a ω) inferInstance) (𝓕 a) P)
    {Y U : Ω → Matrix (Fin d) (Fin d) ℝ} (hYo : ∀ ω, (Y ω)ᵀ * Y ω = 1) (hY : Measurable[𝓕 a] Y)
    (hU : Measurable[𝓕 a] U) {H : Ω → ℝ} (hH : Measurable[𝓕 a] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (f : Matrix (Fin d) (Fin d) ℝ →ᵇ ℝ) :
    ∫ ω, H ω * f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω) ∂P =
      ∫ ω, H ω * ∫ ω', f (U ω + (S b ω' - S a ω')) ∂P ∂P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have hD : Measurable fun ω => S b ω - S a ω := (hS.measurable b).sub (hS.measurable a)
  have hbd : ∀ ω, ‖H ω * f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω)‖ ≤ C * ‖f‖ := fun ω => by
    rw [norm_mul]
    exact mul_le_mul (by simpa using hC ω) (f.norm_coe_le_norm _) (norm_nonneg _)
      ((abs_nonneg _).trans (hC ω))
  have hmeas' : Measurable fun ω => f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω) := by
    refine f.continuous.measurable.comp ((hU.mono (𝓕.le a) le_rfl).add ?_)
    exact gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose (hY.mono (𝓕.le a) le_rfl)) hD)
      (hY.mono (𝓕.le a) le_rfl)
  have hint' : Integrable (fun ω => f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω)) P :=
    Integrable.of_bound hmeas'.aestronglyMeasurable ‖f‖ (.of_forall fun ω => f.norm_coe_le_norm _)
  have hmeas : Measurable fun ω => H ω * f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω) := by
    have hH' := hH.mono (𝓕.le a) le_rfl
    have hU' := hU.mono (𝓕.le a) le_rfl
    have hY' := hY.mono (𝓕.le a) le_rfl
    refine hH'.mul (f.continuous.measurable.comp (hU'.add ?_))
    exact (gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose hY') hD) hY')
  have hint : Integrable (fun ω => H ω * f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable (C * ‖f‖) (.of_forall hbd)
  let h : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun p => f (p.1.2 + p.1.1ᵀ * p.2 * p.1.1)
  have hh : Measurable h := by
    refine f.continuous.measurable.comp ?_
    exact (continuous_snd.comp continuous_fst |>.add
      ((continuous_fst.comp continuous_fst).matrix_transpose.matrix_mul continuous_snd |>.matrix_mul
        (continuous_fst.comp continuous_fst))).measurable
  have hYU : Measurable[𝓕 a] (fun ω => (Y ω, U ω)) := hY.prodMk hU
  have hce := condExp_comp_indep_eq (P := P) (𝓕.le a) hYU hD hind hh hint'
  have hHm : StronglyMeasurable[𝓕 a] H := hH.stronglyMeasurable
  have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) hHm hint hint'
  rw [← integral_condExp (𝓕.le a) (f := fun ω => H ω * f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω))]
  refine integral_congr_ae ?_
  filter_upwards [hmul, hce] with ω h1 h2
  refine h1.trans ?_
  have h3 : P[fun ω => f (U ω + (Y ω)ᵀ * (S b ω - S a ω) * Y ω) | 𝓕 a] ω =
      ∫ ω', f (U ω + (Y ω)ᵀ * (S b ω' - S a ω') * Y ω) ∂P := h2
  simp only [Pi.mul_apply, h3]
  congr 1
  have hid := gram_identDistrib_conj hd hS hab (hYo ω)
  exact (hid.comp (f.continuous.comp (continuous_const.add continuous_id)
    (f := fun M : Matrix (Fin d) (Fin d) ℝ => U ω + M)).measurable).integral_eq

end MatrixChaos
