module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Transfer of the double limit along an `L²`-close family

Let `A_γ`, `B_γ` be families of random `m`-tuples of matrices with `E ∑ᵢ |A_i - B_i|_F² → 0`.
If `B_γ → Z` in law, then `A_γ → Z` in law (Slutsky); if moreover `A_γ` has uniformly bounded
moments of every order and `E f(B_γ) → E f(Z)` is not needed, then `E f(A_γ) → E f(Z)` for every
continuous `f` of polynomial growth (truncation of `f(A_γ)` at height `R`, which costs
`E f(A_γ)² / R`). This is the last step of `sections/07-pf-composition.tex:71`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- The sup norm of an `m`-tuple of matrices is at most the root of the sum of the squares of the
Frobenius norms. -/
private theorem transfer_norm_sq_le (v : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    ‖fun i => Matrix.of.symm (v i)‖ ^ 2 ≤ ∑ i, frobNorm (v i) ^ 2 := by
  have h0 : 0 ≤ ∑ i, frobNorm (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ‖fun i => Matrix.of.symm (v i)‖ ≤ Real.sqrt (∑ i, frobNorm (v i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs]
    refine (abs_apply_le_frobNorm (v i) k l).trans (Real.le_sqrt_of_sq_le ?_)
    exact Finset.single_le_sum (f := fun i => frobNorm (v i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖fun i => Matrix.of.symm (v i)‖ ^ 2 ≤ Real.sqrt (∑ i, frobNorm (v i) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

private theorem transfer_bcf_aux [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A B : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ γ, AEMeasurable (A γ) P) (hB : ∀ γ, AEMeasurable (B γ) P) (hZ : AEMeasurable Z P')
    (hBZ : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (B γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')))
    (hint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2) P)
    (hAB : Tendsto (fun γ => ∫ ω, ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0))
    (f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ) :
    Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  have hXZ : TendstoInDistribution (E := Fin m → Fin d → Fin d → ℝ)
      (fun γ ω => fun i => Matrix.of.symm (B γ ω i)) (𝓝[>] (0 : ℝ))
      (fun ω => fun i => Matrix.of.symm (Z ω i)) (fun _ => P) P' :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := Fin m → Fin d → Fin d → ℝ)
      (mE := inferInstance) ℝ
      (fun γ => hB γ)
      hZ).2 fun g => hBZ g
  have hXY : TendstoInMeasure P
      ((fun γ ω i => Matrix.of.symm (A γ ω i) : ℝ → Ω → Fin m → Fin d → Fin d → ℝ) -
        fun γ ω i => Matrix.of.symm (B γ ω i)) (𝓝[>] (0 : ℝ)) 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := by positivity
    have hup : Tendsto (fun γ => ENNReal.ofReal ((∫ ω, ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P) /
        ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (hAB.div_const (ε ^ 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hint] with γ hγ
    have hsub : {ω | ε ≤ ‖((fun γ ω i => Matrix.of.symm (A γ ω i) :
          ℝ → Ω → Fin m → Fin d → Fin d → ℝ) - fun γ ω i => Matrix.of.symm (B γ ω i)) γ ω -
          (0 : Ω → Fin m → Fin d → Fin d → ℝ) ω‖} ⊆
        {ω | ε ^ 2 ≤ ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2} := fun ω hω => by
      have e : ((fun γ ω i => Matrix.of.symm (A γ ω i) : ℝ → Ω → Fin m → Fin d → Fin d → ℝ) -
          fun γ ω i => Matrix.of.symm (B γ ω i)) γ ω - (0 : Ω → Fin m → Fin d → Fin d → ℝ) ω =
          fun i => Matrix.of.symm (A γ ω i - B γ ω i) := by
        funext i k l
        simp
      exact (pow_le_pow_left₀ hε.le (e ▸ hω) 2).trans
        (transfer_norm_sq_le (fun i => A γ ω i - B γ ω i))
    calc _ ≤ P {ω | ε ^ 2 ≤ ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hε2, mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) hγ _
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := Fin m → Fin d → Fin d → ℝ)
    (mE := inferInstance) ℝ (fun γ => hA γ) hZ).1
    (tendstoInDistribution_of_tendstoInMeasure_sub (X := fun γ ω i => Matrix.of.symm (B γ ω i))
      (fun γ ω i => Matrix.of.symm (A γ ω i)) (fun ω i => Matrix.of.symm (Z ω i)) hXZ hXY
      fun γ => hA γ) f

/-- **Slutsky.** If `B_γ → Z` in law and `E ∑ᵢ |A_i - B_i|_F² → 0`, then `A_γ → Z` in law
(the families are only used for `γ ∈ (0, 1]`). -/
theorem tendsto_integral_bcf_of_sq_close [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A B : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P)
    (hB : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (B γ) P) (hZ : AEMeasurable Z P')
    (hBZ : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (B γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')))
    (hint : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2) P)
    (hAB : Tendsto (fun γ => ∫ ω, ∑ i, frobNorm (A γ ω i - B γ ω i) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0))
    (f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ) :
    Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  classical
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  let A' : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ := fun γ => if γ ∈ Set.Ioc (0 : ℝ) 1 then A γ else 0
  let B' : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ := fun γ => if γ ∈ Set.Ioc (0 : ℝ) 1 then B γ else 0
  have hAe : ∀ᶠ γ in 𝓝[>] (0 : ℝ), A' γ = A γ := hJ.mono fun γ h => by
    simp only [A', h, ↓reduceIte]
  have hBe : ∀ᶠ γ in 𝓝[>] (0 : ℝ), B' γ = B γ := hJ.mono fun γ h => by
    simp only [B', h, ↓reduceIte]
  have hmeas {C : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ}
      (hC : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (C γ) P) (γ : ℝ) :
      AEMeasurable ((fun γ => if γ ∈ Set.Ioc (0 : ℝ) 1 then C γ else 0) γ) P := by
    by_cases h : γ ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [h, ↓reduceIte] using hC γ h
    · simp only [h, ↓reduceIte]
      exact aemeasurable_zero
  have := transfer_bcf_aux (A := A') (B := B') (Z := Z) (hmeas hA) (hmeas hB) hZ
    (fun g => (hBZ g).congr' (hBe.mono fun γ h => by simp only [h]))
    ((hint.and (hAe.and hBe)).mono fun γ ⟨h1, h2, h3⟩ => by simpa only [h2, h3] using h1)
    (hAB.congr' ((hAe.and hBe).mono fun γ ⟨h2, h3⟩ => by simp only [h2, h3])) f
  exact this.congr' (hAe.mono fun γ h => by simp only [h])

end MatrixChaos
