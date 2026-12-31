module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Matrix.PosDef
import MatrixChaos.Frozen.identDistrib_conj_brownianSL
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Pair

/-! # Averaging over rotations (Lemma 9.4)

Source: `sections/09-thin.tex:56`. The law of `Y_t = e^{-t} F_tᵗ F_t` is invariant under conjugation
by orthogonal matrices. The source averages over the Haar measure of `O(d)`; here the average is
over the `d` cyclic shifts of an eigenbasis of `D₁`. For fixed `Y ≥ 0` the `d` values of `tr(D₁ Y')`
have sum `tr Y`, so one of them is at least `tr Y / d`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- `e^{-t} AᵗA`, so that `Y_t = gramRate t F_t`. -/
@[expose] noncomputable def gramRate (t : ℝ≥0) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(t : ℝ)) • (Aᵀ * A)

theorem measurable_trace_mul_gramRate (t : ℝ≥0) (D : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => trace (D * gramRate t A) := by
  have h1 : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => Aᵀ * A :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have h2 : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => gramRate t A :=
    h1.const_smul (Real.exp (-(t : ℝ)))
  exact (continuous_const.matrix_mul h2).matrix_trace.measurable

theorem measurable_trace_gramRate (t : ℝ≥0) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => trace (gramRate t A) := by
  simpa only [Matrix.one_mul] using measurable_trace_mul_gramRate t (1 : Matrix (Fin d) (Fin d) ℝ)

private theorem gramRate_diag_nonneg (t : ℝ≥0) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    0 ≤ gramRate t A j j := by
  simp only [gramRate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

private theorem trace_mul_gramRate_conj (t : ℝ≥0) (D A : Matrix (Fin d) (Fin d) ℝ)
    {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) :
    trace (D * gramRate t (O * A * Oᵀ)) = trace (Oᵀ * D * O * gramRate t A) := by
  have h : gramRate t (O * A * Oᵀ) = O * gramRate t A * Oᵀ := by
    simp only [gramRate, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (O * A * Oᵀ)ᵀ * (O * A * Oᵀ) = O * Aᵀ * (Oᵀ * O) * A * Oᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by
          rw [(mem_orthogonalGroup_iff' (Fin d) ℝ).1 hO, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [h, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- An eigenbasis of a density matrix, in all its cyclic orders. -/
private theorem exists_rotations [NeZero d] {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef)
    (h1 : trace D = 1) :
    ∃ (O : Fin d → Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ),
      (∀ i, O i ∈ orthogonalGroup (Fin d) ℝ) ∧
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ i, (O i)ᵀ * D * O i = diagonal fun j => p (j + i) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hD.1.eigenvectorUnitary
  let p := hD.1.eigenvalues
  have hU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hD.1.eigenvectorUnitary.2
  have hDU : Uᵀ * D * U = diagonal p := by
    have h : D = U * diagonal p * Uᵀ := by
      have := hD.1.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply] at this
    calc Uᵀ * D * U = Uᵀ * U * diagonal p * (Uᵀ * U) := by
          conv_lhs => rw [h]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hsub (i : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) : (U.submatrix id (Equiv.addRight i))ᵀ * A *
      U.submatrix id (Equiv.addRight i) =
        (Uᵀ * A * U).submatrix (Equiv.addRight i) (Equiv.addRight i) := by
    ext a b
    simp [Matrix.mul_apply]
  refine ⟨fun i => U.submatrix id (Equiv.addRight i), p, fun i => ?_, hD.eigenvalues_nonneg, ?_,
    fun i => ?_⟩
  · have h := hsub i 1
    rw [Matrix.mul_one, Matrix.mul_one, hU, submatrix_one_equiv] at h
    exact (mem_orthogonalGroup_iff' (Fin d) ℝ).2 h
  · have h := congrArg trace hDU
    rw [trace_mul_comm, ← Matrix.mul_assoc, (mul_eq_one_comm.1 hU : U * Uᵀ = 1), Matrix.one_mul,
      h1, trace_diagonal] at h
    exact h.symm
  · rw [hsub, hDU, submatrix_diagonal_equiv]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The averaging step of Lemma 9.4 (c): for `D ≥ 0` of trace one and a Borel set `B`,
`P[tr Y_t ∈ B] ≤ d P[tr Y_t / d ≤ tr(D Y_t) ≤ tr Y_t, tr Y_t ∈ B]`. -/
theorem measure_trace_gramRate_mem_le [NeZero d] (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.PosSemidef) (h1 : trace D = 1) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | trace (gramRate t (brownianSL hG t ω)) ∈ B} ≤
      d * P {ω | trace (gramRate t (brownianSL hG t ω)) / d ≤
          trace (D * gramRate t (brownianSL hG t ω)) ∧
        trace (D * gramRate t (brownianSL hG t ω)) ≤ trace (gramRate t (brownianSL hG t ω)) ∧
        trace (gramRate t (brownianSL hG t ω)) ∈ B} := by
  obtain ⟨O, p, hO, hp0, hp1, hOD⟩ := exists_rotations hD h1
  let T : Set (Matrix (Fin d) (Fin d) ℝ) := {A |
    trace (gramRate t A) / d ≤ trace (D * gramRate t A) ∧
    trace (D * gramRate t A) ≤ trace (gramRate t A) ∧ trace (gramRate t A) ∈ B}
  have hT : MeasurableSet T :=
    (measurableSet_le ((measurable_trace_gramRate t).div_const _)
      (measurable_trace_mul_gramRate t D)).inter
    ((measurableSet_le (measurable_trace_mul_gramRate t D) (measurable_trace_gramRate t)).inter
      (measurable_trace_gramRate t hB))
  have hcover (A : Matrix (Fin d) (Fin d) ℝ) (hA : trace (gramRate t A) ∈ B) :
      ∃ i, O i * A * (O i)ᵀ ∈ T := by
    set S := gramRate t A with hS
    have hS0 (j : Fin d) : 0 ≤ S j j := gramRate_diag_nonneg t A j
    have htr (i : Fin d) : trace (gramRate t (O i * A * (O i)ᵀ)) = trace S := by
      have h := trace_mul_gramRate_conj t 1 A (hO i)
      rwa [Matrix.one_mul, Matrix.mul_one, (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (hO i),
        Matrix.one_mul] at h
    have hval (i : Fin d) : trace (D * gramRate t (O i * A * (O i)ᵀ)) =
        ∑ j, p (j + i) * S j j := by
      rw [trace_mul_gramRate_conj t D A (hO i), hOD i]
      simp only [trace, diag_apply, diagonal_mul, hS]
    have hsum : ∑ i, ∑ j, p (j + i) * S j j = trace S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ∑ i, p (j + i) = 1 := (Equiv.sum_comp (Equiv.addLeft j) p).trans hp1
      rw [← Finset.sum_mul, hj, one_mul, diag_apply]
    have hd0 : (0 : ℝ) < d := by positivity
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, trace S / d ≤ ∑ j, p (j + i) * S j j := by
      refine Finset.exists_le_of_sum_le Finset.univ_nonempty (le_of_eq ?_)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    refine ⟨i, ?_, ?_, ?_⟩
    · rw [htr, hval]
      exact hi
    · rw [htr, hval]
      refine Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hS0 j) ?_
      rw [← hp1]
      exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ _)
    · rw [htr]
      exact hA
  calc P {ω | trace (gramRate t (brownianSL hG t ω)) ∈ B}
      ≤ P (⋃ i, {ω | O i * brownianSL hG t ω * (O i)ᵀ ∈ T}) :=
        measure_mono fun ω hω => Set.mem_iUnion.2 (hcover _ hω)
    _ ≤ ∑ i, P {ω | O i * brownianSL hG t ω * (O i)ᵀ ∈ T} := measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin d, P {ω | brownianSL hG t ω ∈ T} :=
        Finset.sum_congr rfl fun i _ =>
          ((MatrixChaos.identDistrib_conj_brownianSL hd hG (hO i) fun _ : Fin 1 => t).comp
            (measurable_pi_apply 0)).measure_mem_eq hT
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

end ScalarMultifractal.SigmaOne.Law
