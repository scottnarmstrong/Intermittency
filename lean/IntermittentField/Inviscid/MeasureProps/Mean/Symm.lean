module

public import IntermittentField.Inviscid.MeasureProps.Mean.Cov
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Fresh.Inner.Symmetry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Inviscid.Uniqueness.Viscous

/-! # The mean of the viscous dissipation matrix is a multiple of `I`

`A^ν_0(ω) := ∫_D (J^ν_0)ᵗ J^ν_0 dx` satisfies `A(ω^{R,0}) = Rᵗ A(ω) R` for the signed permutations `R`
(`ivpropA_gradMatrix_conj`), and `ω^{R,0}` has the law of `ω`; so `E A` commutes with sign flips and
swaps (AZ Lemma 5.1(b), Assumption 1.1(iv)) and is a multiple of `I` once its entries are integrable. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The dissipation matrix `∫_D (J^ν_0)ᵗ J^ν_0 dx`. -/
@[expose] noncomputable def ivpropA_diss (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : Mat d :=
  Matrix.of fun a b ↦ ∫ x in cube 0 0, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b

/-- The entries of `J^ν_0` are in `L²(D)`. -/
theorem ivpropA_memLp_entry (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (i k : Fin d) :
    MemLp (fun x ↦ gradMatrix ν.2 0 ω x i k) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  exact (memLp_const ((Pi.single k 1 : Vec d) i)).add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) (Pi.single k 1) 0)))))

/-- The entries of `JᵗJ` are integrable on `D`. -/
theorem ivpropA_integrable_entry (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d) :
    Integrable (fun x ↦ ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b)
      (volume.restrict (cube 0 0)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact integrable_finsetSum _ fun i _ ↦
    (ivpropA_memLp_entry ν ω i a).integrable_mul (ivpropA_memLp_entry ν ω i b)


private def ivpropA_homeo {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Vec d ≃ₜ Vec d :=
  ⟨⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
    matVecMul_matVecMul_transpose hR⟩, (Matrix.mulVecLin R).continuous_of_finiteDimensional,
    (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional⟩

/-- `A(ω^{R,0}) = Rᵗ A(ω) R` for `R ∈ O(d)` preserving `D`. -/
theorem ivpropA_diss_conj (ν : {v : ℝ // 0 < v}) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ x : Vec d, matVecMul R x ∈ cube 0 0 ↔ x ∈ cube 0 0) (ω : ℤ → ShellField d) :
    ivpropA_diss ν (envPull R 0 ω) = R.transpose * ivpropA_diss ν ω * R := by
  have hV : cube (0 : Vec d) 0 = (fun x ↦ matVecMul R (x + 0)) ⁻¹' cube 0 0 := by
    ext x; simp only [Set.mem_preimage, add_zero, hpres]
  have hmp : MeasurePreserving (matVecMul R) (volume.restrict (cube 0 0))
      (volume.restrict (cube 0 0)) := by
    simpa only [add_zero] using measurePreserving_cubeMotion hR 0 hV
  have hemb : MeasurableEmbedding (matVecMul R) := (ivpropA_homeo hR).measurableEmbedding
  have hRR : R * R.transpose = 1 := orthogonal_mul_transpose hR
  set N : Vec d → Mat d := fun x ↦ (gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x with hN
  have hent (A : Mat d) (a b : Fin d) : (R.transpose * A * R) a b =
      ∑ e, ∑ c, R c a * A c e * R e b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  ext a b
  have hcongr : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      ((gradMatrix ν.2 0 (envPull R 0 ω) x).transpose * gradMatrix ν.2 0 (envPull R 0 ω) x) a b =
        ∑ e, ∑ c, R c a * N (matVecMul R x) c e * R e b := by
    filter_upwards [ivpropA_gradMatrix_conj ν.2 hR hpres ω] with x hx
    rw [← hx, ← hent, hN]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R.transpose, hRR, Matrix.one_mul]
  rw [ivpropA_diss, Matrix.of_apply, integral_congr_ae hcongr, hent]
  have hI (c e : Fin d) : Integrable (fun x ↦ N (matVecMul R x) c e) (volume.restrict (cube 0 0)) :=
    hmp.integrable_comp_of_integrable (ivpropA_integrable_entry ν ω c e)
  rw [integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun c _ ↦ ((hI c e).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ ((hI c e).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, hmp.integral_comp hemb (fun y ↦ N y c e)]
  rfl


/-- If the entries of `A(ω)` are integrable, `E A` is a multiple of `I`: it commutes with the signed
permutations (they preserve `D` and the law of `ω`). -/
theorem ivpropA_integral_diss_scalar (M : ABKModel d) (hrot : IsRotationInvariant M)
    (ν : {v : ℝ // 0 < v})
    (hint : ∀ a b, Integrable (fun ω ↦ ivpropA_diss ν ω a b) M.P.toMeasure) :
    ∃ c : ℝ, ∀ a b, ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure = c * (1 : Mat d) a b := by
  have hmeas (a b : Fin d) : Measurable fun ω : ℤ → ShellField d ↦ ivpropA_diss ν ω a b := by
    simpa only [ivpropA_diss, Matrix.of_apply, one_mul] using
      ivuniq_measurable_energyIntegral ν.2 0 (f := fun _ ↦ (1 : ℝ)) continuous_const a b
  have hconj {R : Mat d} (hS : IsSignedPermutationMatrix R) :
      R.transpose * Matrix.of (fun a b ↦ ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure) * R =
        Matrix.of fun a b ↦ ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure := by
    have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (Matrix.mem_orthogonalGroup_iff _ _).2 hS.mul_transpose_self
    obtain ⟨-, -, hpres, -⟩ := FirstOrder.mean_signedPermutation_geometry hS
    ext a b
    have h1 : ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure =
        ∫ ω, ivpropA_diss ν (envPull R 0 ω) a b ∂M.P.toMeasure := by
      rw [← integral_map (measurable_envPull R 0).aemeasurable (hmeas a b).aestronglyMeasurable,
        map_envPull M hrot hR 0]
    have h2 (ω : ℤ → ShellField d) : ivpropA_diss ν (envPull R 0 ω) a b =
        ∑ e, ∑ c, R c a * ivpropA_diss ν ω c e * R e b := by
      rw [ivpropA_diss_conj ν hR (hpres 0) ω]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    simp only [Matrix.of_apply]
    rw [h1]
    simp only [h2]
    rw [integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun c _ ↦
      ((hint c e).const_mul _).mul_const _]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ ((hint c e).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
  obtain ⟨c, hc⟩ := isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
    (A := Matrix.of fun a b ↦ ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure)
    (fun i ↦ by
      simpa only [signFlipMatrix, Matrix.diagonal_transpose] using
        hconj (isSignedPermutationMatrix_signFlipMatrix i))
    (fun i j ↦ by
      simpa only [Matrix.transpose_swap] using hconj (isSignedPermutationMatrix_swap i j))
  exact ⟨c, fun a b ↦ by simpa using congrFun (congrFun hc a) b⟩

end IntermittentField
