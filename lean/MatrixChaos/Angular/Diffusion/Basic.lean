module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Angular.Dynkin.Markov
import MatrixChaos.Brownian.Sde.Transpose

/-! # The equation and Markov clauses of the diffusion `η = 𝐅ᵗξ`

The equation clause is the transposed matrix equation (`tendstoInMeasure_stochSum_transpose_brownianSL`)
applied to `ξ`; the Markov clause is the conditional transition formula `condExp_angularTransition`
along a continuous version. (`sections/01-statements.tex:179-183`.)
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
/-- Convergence in measure passes to a finite linear combination of coordinates. -/
theorem tendstoInMeasure_sum_mul {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ} {Z : Ω → ι → ℝ}
    (hX : ∀ j, TendstoInMeasure P (fun n ω => X n ω j) atTop (fun ω => Z ω j)) (c : ι → ℝ) :
    TendstoInMeasure P (fun n ω => ∑ j, X n ω j * c j) atTop (fun ω => ∑ j, Z ω j * c j) := by
  simp only [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  set S : ℝ := ∑ j, |c j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hδ : 0 < ε / (S + 1) := by positivity
  have hsub (n : ℕ) : {ω | ε ≤ dist (∑ j, X n ω j * c j) (∑ j, Z ω j * c j)} ⊆
      ⋃ j, {ω | ε / (S + 1) ≤ dist (X n ω j) (Z ω j)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hcon hω
    have : dist (∑ j, X n ω j * c j) (∑ j, Z ω j * c j) < ε := by
      rw [Real.dist_eq, ← Finset.sum_sub_distrib]
      calc |∑ j, (X n ω j * c j - Z ω j * c j)|
          ≤ ∑ j, |X n ω j * c j - Z ω j * c j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c j| * (ε / (S + 1)) := Finset.sum_le_sum fun j _ => by
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hcon j).le)
              (abs_nonneg _)
        _ = S * (ε / (S + 1)) := by rw [← Finset.sum_mul]
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    exact absurd hω (not_le.2 this)
  have hsum : Tendsto (fun n => ∑ j, P {ω | ε / (S + 1) ≤ dist (X n ω j) (Z ω j)}) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hX j _ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)

/-- The equation clause of the diffusion: the Riemann sums of `dGᵗ η` converge in measure to
`η_t - ξ`. -/
theorem tendstoInMeasure_stochSum_mulVec_brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (ξ : Fin d → ℝ) (t : ℝ≥0) (k : Fin d) :
    TendstoInMeasure P
      (fun n ω => (stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t
        (2 ^ n) ω *ᵥ ξ) k) atTop (fun ω => ((Y t ω)ᵀ *ᵥ ξ - ξ) k) := by
  have h := tendstoInMeasure_sum_mul (P := P)
    (X := fun n ω j => stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t
      (2 ^ n) ω k j) (Z := fun ω j => ((Y t ω)ᵀ - 1) k j)
    (fun j => tendstoInMeasure_stochSum_transpose_brownianSL hG hY t k j) ξ
  have e (ω : Ω) : ((Y t ω)ᵀ *ᵥ ξ - ξ) k = ∑ j, ((Y t ω)ᵀ - 1) k j * ξ j := by
    rw [← dotProduct, ← mulVec, Matrix.sub_mulVec, one_mulVec]
  simp only [e]
  exact h

/-- The Markov clause of the diffusion, for a continuous version `Y` of `𝐅`. -/
theorem condExp_mulVec_continuousVersion (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (ξ : Fin d → ℝ) (s t : ℝ≥0) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hC : ∃ C, ∀ y, |f y| ≤ C) :
    P[fun ω => f ((Y (t + s) ω)ᵀ *ᵥ ξ) | augmentedFiltration P G hG.measurable t] =ᵐ[P]
      fun ω => ∫ ω', f ((brownianSL hG s ω')ᵀ *ᵥ ((Y t ω)ᵀ *ᵥ ξ)) ∂P := by
  obtain ⟨C, hC⟩ := hC
  have h1 := condExp_angularTransition hd hG s t ξ hf (C := C) hC
  have e1 : (fun ω => f ((Y (t + s) ω)ᵀ *ᵥ ξ)) =ᵐ[P]
      fun ω => f ((brownianSL hG (t + s) ω)ᵀ *ᵥ ξ) :=
    (hY.2.2 (t + s)).mono fun ω hω => by simp only [hω]
  have e2 : (fun ω => angularTransition hG s f ((brownianSL hG t ω)ᵀ *ᵥ ξ)) =ᵐ[P]
      fun ω => angularTransition hG s f ((Y t ω)ᵀ *ᵥ ξ) :=
    (hY.2.2 t).mono fun ω hω => by simp only [hω]
  exact (condExp_congr_ae e1).trans (h1.trans e2)

end MatrixChaos
