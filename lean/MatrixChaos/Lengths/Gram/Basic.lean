module

public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.matrixIntegral_leftBrownian
import MatrixChaos.Lengths.Law.LeftSymmetry
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The Gram matrix of the left Brownian motion

Two facts behind Proposition 2.11 (first sentence) and Theorem 4.5(i):
`E[𝐇_tᵗ 𝐇_t] = e^{c β² t} Id`, and a process whose later values are obtained from the earlier
ones by independent left factors with this second moment has a martingale normalized Gram matrix.

The paper obtains the first from Itô's formula. Here `E[𝐇ᵗ𝐇]` is invariant under orthogonal
conjugation, hence scalar, and its trace is that of `E[𝐇 𝐇ᵗ]`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Lengths

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The entries of `Hᵗ H` are integrable when those of `H` are square integrable. -/
private theorem integrable_gram_apply {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ i j, MemLp (fun ω => H ω i j) 2 P) (i j : Fin d) :
    Integrable (fun ω => ((H ω)ᵀ * H ω) i j) P := by
  simp only [mul_apply, transpose_apply]
  exact integrable_finsetSum _ fun k _ => (hH k i).integrable_mul (hH k j)

/-- `E[𝐇_tᵗ 𝐇_t] = e^{c(𝖢) β² t} Id`. -/
theorem matrixIntegral_transpose_mul_leftBrownian [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (t : ℝ≥0) :
    matrixIntegral P (fun ω => (leftBrownian hG β t ω)ᵀ * leftBrownian hG β t ω) =
      Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set H : Ω → Matrix (Fin d) (Fin d) ℝ := ⇑(leftBrownian hG β t) with hHdef
  set M := matrixIntegral P (fun ω => (H ω)ᵀ * H ω) with hM
  have hH : ∀ i j, MemLp (fun ω => H ω i j) 2 P := (leftBrownian_spec hG β t).1.1
  have hi := integrable_gram_apply hH
  have hconj : ∀ R ∈ orthogonalGroup (Fin d) ℝ, R * M * Rᵀ = M := fun R hR => by
    ext i j
    have hRt : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR
    have hm : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => (Aᵀ * A) i j :=
      show Measurable fun A : Fin d → Fin d → ℝ => ∑ k, A k i * A k j by fun_prop
    have h := ((identDistrib_conj_leftBrownian hd hG β t hR).comp hm).integral_eq
    have he (A : Matrix (Fin d) (Fin d) ℝ) :
        (R * A * Rᵀ)ᵀ * (R * A * Rᵀ) = R * (Aᵀ * A) * Rᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul]
    simp only [Function.comp_def, ← hHdef, he] at h
    refine Eq.trans ?_ h
    have hRi (k : Fin d) : Integrable (fun ω => (R * ((H ω)ᵀ * H ω)) i k) P := by
      simp only [mul_apply (M := R)]
      exact integrable_finsetSum _ fun l _ => (hi l k).const_mul _
    simp only [mul_apply (N := Rᵀ)]
    rw [integral_finsetSum _ fun k _ => (hRi k).mul_const _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const]
    simp only [mul_apply (M := R)]
    rw [integral_finsetSum _ fun l _ => (hi l k).const_mul _]
    simp only [integral_const_mul, hM, matrixIntegral, of_apply]
  have hoff : ∀ i j, i ≠ j → M i j = 0 := fun i j hij => by
    let r : Fin d → ℝ := Function.update 1 i (-1)
    have hr : diagonal r ∈ orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      by_cases hk : k = i <;> simp [r, hk]
    have h := congrFun (congrFun (hconj _ hr) i) j
    simp [r, mul_diagonal, diagonal_mul, hij.symm] at h
    linarith
  have hdiag : ∀ i j, M i i = M j j := fun i j => by
    let σ : Equiv.Perm (Fin d) := Equiv.swap i j
    have hsub (A : Matrix (Fin d) (Fin d) ℝ) :
        σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
      rw [transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        submatrix_submatrix]
      rfl
    have hσ : σ.permMatrix ℝ ∈ orthogonalGroup (Fin d) ℝ := by
      rw [mem_orthogonalGroup_iff]
      simpa using hsub 1
    have h := congrFun (congrFun (hconj _ hσ) i) i
    rw [hsub] at h
    simpa [σ] using h.symm
  have htr : M.trace = d * Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) := by
    have h := matrixIntegral_leftBrownian hd hS hΩ hne hG β t
    have h' : (matrixIntegral P fun ω => H ω * (H ω)ᵀ).trace =
        d * Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) := by
      rw [h.2.2.2, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
      ring_nf
    rw [← h']
    simp only [Matrix.trace, diag_apply, hM, matrixIntegral, of_apply]
    rw [← integral_finsetSum _ fun i _ => hi i i, ← integral_finsetSum _ fun i _ => h.2.2.1 i i]
    exact integral_congr_ae (.of_forall fun ω => trace_mul_comm (H ω)ᵀ (H ω))
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    have h : M.trace = d * M i i := by
      simp [Matrix.trace, fun k => hdiag k i]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (by lia : d ≠ 0)) (h.symm.trans htr)
  · rw [hoff i j hij, Matrix.smul_apply, one_apply_ne hij, smul_zero]

/-- Let `Z_t = H Z_s` for `s ≤ t`, where `H` is independent of `𝓕_s` and
`E[Hᵗ H] = e^{κ(t - s)} Id`. Then `e^{-κt} Z_tᵗ Z_t` is an entrywise martingale. -/
theorem martingale_gram [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (κ : ℝ)
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hZm : ∀ t i j, StronglyMeasurable[𝓕 t] fun ω => Z t ω i j)
    (hZ : ∀ t i j, MemLp (fun ω => Z t ω i j) 2 P)
    (hstep : ∀ s t, s ≤ t → ∃ H : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable H ∧
      Indep (MeasurableSpace.comap H inferInstance) (𝓕 s) P ∧
      (∀ i j, MemLp (fun ω => H ω i j) 2 P) ∧
      matrixIntegral P (fun ω => (H ω)ᵀ * H ω) =
        Real.exp (κ * ((t : ℝ) - s)) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      Z t =ᵐ[P] fun ω => H ω * Z s ω)
    (i j : Fin d) :
    Martingale (fun (t : ℝ≥0) ω => (Real.exp (-(κ * t)) • ((Z t ω)ᵀ * Z t ω)) i j) 𝓕 P := by
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · simp only [Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul]
    exact (Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      (hZm t k i).mul (hZm t k j)).const_mul _
  obtain ⟨H, hHm, hind, hH, hmean, heq⟩ := hstep s t hst
  let f (p : Fin d × Fin d) (ω : Ω) : ℝ := Z s ω p.1 i * Z s ω p.2 j
  let g (p : Fin d × Fin d) (ω : Ω) : ℝ := ((H ω)ᵀ * H ω) p.1 p.2
  have hf (p) : StronglyMeasurable[𝓕 s] (f p) := (hZm s p.1 i).mul (hZm s p.2 j)
  have hfi (p) : Integrable (f p) P := (hZ s p.1 i).integrable_mul (hZ s p.2 j)
  have hgi (p) : Integrable (g p) P := integrable_gram_apply hH p.1 p.2
  have hgH (p) : StronglyMeasurable[MeasurableSpace.comap H inferInstance] (g p) := by
    have hm : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => (Aᵀ * A) p.1 p.2 :=
      show Measurable fun A : Fin d → Fin d → ℝ => ∑ k, A k p.1 * A k p.2 by fun_prop
    exact (hm.comp (comap_measurable H)).stronglyMeasurable
  have hfg (p) : Integrable (f p * g p) P := by
    refine IndepFun.integrable_mul ?_ (hfi p) (hgi p)
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm
      (hgH p).measurable.comap_le) (hf p).measurable.comap_le
  have hce (p) : P[f p * g p | 𝓕 s] =ᵐ[P]
      fun ω => f p ω * (Real.exp (κ * ((t : ℝ) - s)) * (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) := by
    have h₂ : P[g p | 𝓕 s] =ᵐ[P] fun _ => ∫ ω, g p ω ∂P :=
      condExp_indep_eq hHm.comap_le (𝓕.le s) (hgH p) hind
    have h₃ : ∫ ω, g p ω ∂P =
        Real.exp (κ * ((t : ℝ) - s)) * (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 :=
      congrFun (congrFun hmean p.1) p.2
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf p) (hfg p) (hgi p), h₂]
      with ω h1 h2
    rw [h1, Pi.mul_apply, h2, h₃]
  have hsum : (fun ω => (Real.exp (-(κ * t)) • ((Z t ω)ᵀ * Z t ω)) i j) =ᵐ[P]
      Real.exp (-(κ * t)) • ∑ p, f p * g p := by
    filter_upwards [heq] with ω hω
    have he : (H ω * Z s ω)ᵀ * (H ω * Z s ω) = (Z s ω)ᵀ * ((H ω)ᵀ * H ω) * Z s ω := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [hω, he, Matrix.smul_apply, Pi.smul_apply, Finset.sum_apply, Fintype.sum_prod_type_right]
    congr 1
    rw [mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, g, Pi.mul_apply, transpose_apply]
    ring
  have hall : ∀ᵐ ω ∂P, ∀ p, P[f p * g p | 𝓕 s] ω =
      f p ω * (Real.exp (κ * ((t : ℝ) - s)) * (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) :=
    ae_all_iff.2 hce
  filter_upwards [condExp_congr_ae (m := 𝓕 s) hsum,
    condExp_smul (μ := P) (Real.exp (-(κ * t))) (∑ p, f p * g p) (𝓕 s),
    condExp_finsetSum (μ := P) (s := Finset.univ) (fun p _ => hfg p) (𝓕 s), hall]
    with ω h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Finset.sum_apply]
  simp only [h4]
  have hexp : Real.exp (-(κ * t)) * Real.exp (κ * ((t : ℝ) - s)) = Real.exp (-(κ * s)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Fintype.sum_prod_type]
  simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_mul, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul, f]
  rw [← hexp]
  ring

end MatrixChaos.Lengths
