module

public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Aligned tests for the separable chaos

The tests in Section 8, line 39, align with the finite-scale density and have
Frobenius norm at most one. The finite-time error is a pairing against the
restarted density minus the identity.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TopologicalSpace
open scoped NNReal ENat

namespace MatrixChaos.Separable

variable {d : ℕ}

private theorem aligned_frobNorm_pos (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    0 < frobNorm A := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine lt_of_le_of_ne (frobNorm_nonneg A) fun h => hA ?_
  have hzero : A = 0 := by
    ext i j
    have hij := abs_apply_le_frobNorm A i j
    rw [← h] at hij
    exact abs_eq_zero.mp (le_antisymm hij (abs_nonneg _))
  rw [hzero, det_zero]

private theorem aligned_contDiff_norm {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hd : 0 < d)
    (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (fun x => frobNorm (B x)) := by
  have he (x : EuclideanSpace ℝ (Fin d)) : frobNorm (B x) =
      Real.sqrt (∑ i, ∑ j, B x i j * B x i j) := by
    rw [frobNorm, frob_eq_sum_entries]
  simp_rw [he]
  refine (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hs i j).mul (hs i j)).sqrt ?_
  intro x hx
  have hpos := aligned_frobNorm_pos hd (hB x)
  rw [he, hx, Real.sqrt_zero] at hpos
  exact (lt_irrefl _ hpos)

/-- The compactly supported test `χ B / |B|_F` from the first step of the Radon argument. -/
@[expose] noncomputable def radonAlignedTest (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (i j : Fin d) : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  ⟨fun x => χ x * ((frobNorm (B x))⁻¹ * B x i j),
    (by exact χ.contDiff.mul (((aligned_contDiff_norm hd hs hB).inv
      (fun x => (aligned_frobNorm_pos hd (hB x)).ne')).mul (hs i j))),
    χ.hasCompactSupport.mul_right, Set.subset_univ _⟩

/-- Each component of the aligned test is supported in the support of the cutoff. -/
theorem tsupport_radonAlignedTest_subset (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (i j : Fin d) :
    tsupport (radonAlignedTest χ B hd hs hB i j) ⊆ tsupport χ :=
  tsupport_mul_subset_left

private theorem radonAlignedTest_matrix (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    testMatrix (radonAlignedTest χ B hd hs hB) x = (χ x * (frobNorm (B x))⁻¹) • B x := by
  ext i j
  exact (mul_assoc _ _ _).symm

/-- The Frobenius norm of the aligned test is exactly the absolute value of the cutoff. -/
theorem frobNorm_radonAlignedTest (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    frobNorm (testMatrix (radonAlignedTest χ B hd hs hB) x) = |χ x| := by
  have hpos := aligned_frobNorm_pos hd (hB x)
  rw [radonAlignedTest_matrix, frobNorm_smul_eq, abs_mul, abs_inv,
    abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

private theorem radon_frob_mul_transpose (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frob (A * Bᵀ) C = frob A (C * B) := by
  rw [frob, frob, transpose_mul, transpose_transpose, mul_assoc,
    trace_mul_comm B, mul_assoc]

private theorem radon_frob_continuous : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => frob p.1 p.2) := by
  simp_rw [frob_eq_sum_entries]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    have hentry : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    (hentry.comp continuous_fst).mul (hentry.comp continuous_snd)

/-- The finite-time aligned pairing splits into its coarse-scale length and a correction.
Here `W` is the restarted density, so the full density is `W B`. -/
theorem funPairing_radonAlignedTest (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (B W : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (hW : Continuous W) :
    funPairing (testMatrix (radonAlignedTest χ B hd hs hB)) (fun x => W x * B x) =
      (∫ x, χ x * frobNorm (B x)) +
      funPairing (fun x => testMatrix (radonAlignedTest χ B hd hs hB) x * (B x)ᵀ)
        (fun x => W x - 1) := by
  let Ψ := testMatrix (radonAlignedTest χ B hd hs hB)
  have hcB : Continuous B := continuous_pi fun i => continuous_pi fun j => (hs i j).continuous
  have hΨ : Continuous Ψ := continuous_pi fun i => continuous_pi fun j =>
    (radonAlignedTest χ B hd hs hB i j).contDiff.continuous
  have hzero {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport χ) : Ψ x = 0 := by
    change testMatrix (radonAlignedTest χ B hd hs hB) x = 0
    rw [radonAlignedTest_matrix, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_smul]
  let f := fun x => χ x * frobNorm (B x)
  let g := fun x => frob (Ψ x * (B x)ᵀ) (W x - 1)
  have hf : Integrable f :=
    (χ.contDiff.continuous.mul (aligned_contDiff_norm hd hs hB).continuous).integrable_of_hasCompactSupport
      χ.hasCompactSupport.mul_right
  have hg : Integrable g := by
    apply (radon_frob_continuous.comp ((hΨ.mul hcB.matrix_transpose).prodMk
      (hW.sub continuous_const))).integrable_of_hasCompactSupport
    exact χ.hasCompactSupport.mono' fun x hx => by
      by_contra hn
      simp [hzero hn, frob] at hx
  change (∫ x, frob (Ψ x) (W x * B x)) = (∫ x, f x) + ∫ x, g x
  rw [← integral_add hf hg]
  apply integral_congr_ae
  filter_upwards with x
  have hmain : frob (Ψ x) (B x) = f x := by
    change frob (testMatrix (radonAlignedTest χ B hd hs hB) x) (B x) = _
    rw [radonAlignedTest_matrix]
    have hsq : frob (B x) (B x) = frobNorm (B x) ^ 2 := by
      rw [frobNorm_sq_eq_sum_entries, frob_eq_sum_entries]
      simp only [pow_two]
    have hsmul (c : ℝ) : frob (c • B x) (B x) = c * frob (B x) (B x) := by
      rw [frob, transpose_smul, smul_mul_assoc, trace_smul]
      rfl
    rw [hsmul, hsq]
    dsimp [f]
    field_simp [(aligned_frobNorm_pos hd (hB x)).ne']
  have hsub : frob (Ψ x) (W x * B x - B x) =
      frob (Ψ x) (W x * B x) - frob (Ψ x) (B x) := by
    simp only [frob, Matrix.mul_sub, trace_sub]
  dsimp [g]
  rw [radon_frob_mul_transpose, Matrix.sub_mul, one_mul, hsub, hmain]
  ring

/-- The inverse of a smooth everywhere invertible matrix field is smooth entrywise. -/
theorem contDiff_radon_matrix_inv {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (B x)⁻¹ i j) := by
  classical
  have hdet {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (hC : ∀ k l, ContDiff ℝ (⊤ : ℕ∞) (fun x => C x k l)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => (C x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => hC (σ k) k)
  have hadj : ContDiff ℝ (⊤ : ℕ∞) (fun x => (B x).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro k l
    by_cases h : k = j
    · simp only [Matrix.updateRow_apply, ite_eq_left h]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply, ite_eq_right h]
      exact hs k l
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((hdet hs).inv hB).mul hadj

/-- The coefficient of the band in the aligned pairing is bounded by the
cutoff times the coarse-scale Frobenius norm. -/
theorem frobNorm_radonAlignedTest_mul_transpose
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    frobNorm (testMatrix (radonAlignedTest χ B hd hs hB) x * (B x)ᵀ) ≤
      |χ x| * frobNorm (B x) := by
  have ht : frobNorm (B x)ᵀ = frobNorm (B x) := by
    unfold frobNorm
    simp only [frob_eq_sum_entries, transpose_apply]
    rw [Finset.sum_comm]
  exact (frobNorm_mul_le _ _).trans_eq (by rw [frobNorm_radonAlignedTest, ht])

/-- The restarted density can be represented pathwise by the ratio of the two
smooth matrices. This gives the pairing split in the form used for the chaos. -/
theorem funPairing_radonAlignedTest_ratio
    (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (B C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 0 < d) (hs : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (hB : ∀ x, (B x).det ≠ 0) (hC : Continuous C) :
    let Ψ := testMatrix (radonAlignedTest χ B hd hs hB)
    funPairing Ψ C = (∫ x, χ x * frobNorm (B x)) +
      funPairing (fun x => Ψ x * (B x)ᵀ) (fun x => C x * (B x)⁻¹ - 1) := by
  let W := fun x => C x * (B x)⁻¹
  have hW : Continuous W := hC.mul (continuous_pi fun i => continuous_pi fun j =>
    (contDiff_radon_matrix_inv hs hB i j).continuous)
  have he : (fun x => W x * B x) = C := by
    funext x
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hB x))
  simpa only [he] using funPairing_radonAlignedTest χ B W hd hs hB hW

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The aligned test is jointly measurable for the augmented past and the spatial Borel space. -/
theorem measurable_radonAlignedTest (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀1 : k₀ 0 = 1) {β : ℝ} {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (k : ℝ≥0) (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (hd : 0 < d)
    (hs : ∀ ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E k ω x i j))
    (hB : ∀ ω x, (E k ω x).det ≠ 0) :
    Measurable[(augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) k).prod
      inferInstance] (Function.uncurry fun ω x =>
      testMatrix (radonAlignedTest χ (E k ω) hd (hs ω) (hB ω)) x) := by
  have hEsm := stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE k
  let 𝒢 := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) k
  let _ : MeasurableSpace Ω := 𝒢
  let _ : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hEm (x : EuclideanSpace ℝ (Fin d)) : Measurable (fun ω => E k ω x) :=
    (hEsm x).measurable
  refine Measurable.of_eval_matrix _ fun i j => ?_
  let f (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    radonAlignedTest χ (E k ω) hd (hs ω) (hB ω) i j x
  suffices h : Measurable (Function.uncurry f) from h.comp measurable_swap
  refine measurable_uncurry_of_continuous_of_measurable
    (fun ω => (radonAlignedTest χ (E k ω) hd (hs ω) (hB ω) i j).contDiff.continuous) fun x => ?_
  have hn : Measurable (fun ω => frobNorm (E k ω x)) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable.comp (hEm x)
  exact measurable_const.mul (hn.inv.mul ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (hEm x))))

end MatrixChaos.Separable
