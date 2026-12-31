module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Model.Obs.CellTransport
import AZCondensed.Model.Obs.Measurable
import AZCondensed.Model.Measurability.CellMoment
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Misc.HaarMoment
import Mathlib.MeasureTheory.Integral.Prod
import AZCondensed.Prelim.Haar.SphereLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The cell moment identity from the Haar-projected observation.
Adapted from `AnomalousScaling/Prelim/Pullback/Haar.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Model

private theorem dot_haar_projection {d : ℕ} (v e : Vec d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    vecDot v (matVecMul (matTranspose R.1) e) = vecDot (matVecMul R.1 v) e := by
  change dotProduct v (R.1.transpose.mulVec e) = dotProduct (R.1.mulVec v) e
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem haar_projection {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (v e : Vec d) (he : vecNorm e = 1) :
    (∫ R : Matrix.orthogonalGroup (Fin d) ℝ,
      |vecDot v (matVecMul (matTranspose R.1) e)| ^ p ∂haarO d) = kappa d p * vecNorm v ^ p := by
  simp_rw [dot_haar_projection]
  rw [(Misc.integral_haarO_projected_moment hd hp e v).2.1, he, Real.one_rpow, mul_one]

private theorem stronglyMeasurable_observation_correction {d : ℕ} (M : ABKModel d)
    (z : Vec d) (m : ℤ) (ξ : Vec d) :
    haveI := neZero_of_model M
    StronglyMeasurable (fun ω : ℤ → ShellField d ↦
      solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0) := by
  classical
  let _ := neZero_of_model M
  refine stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos _ _ ?_ ?_ ?_ _ _ measurable_const
  · intro ω
    apply continuous_matrix
    intro i j
    rw [coeffField]
    split_ifs with h
    · exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
    · exact continuous_const
  · intro ω x
    rw [coeffField]
    split_ifs with h
    · exact Cutoff.symmPart_coefficientCutoff M.nu m ⟨ω, h⟩ x
    · rw [RegCoeffField.constRegCoeffField_apply, symmPart_eq_smul_add_transpose]
      change (1 / 2 : ℝ) • (M.nu • (1 : Mat d) + (M.nu • (1 : Mat d)).transpose) = _
      rw [Matrix.transpose_smul, Matrix.transpose_one, ← add_smul, smul_smul]
      congr 1
      ring
  · intro x _
    have hmeas : Measurable (coeffField (d := d) M.nu m) := by
      apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
      · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField M.nu m ω.val)
        have heq : (fun ω : Cutoff.CutoffSample d ↦ coeffField M.nu m ω.val) =
            Cutoff.coefficientCutoff M.nu m := by
          funext ω
          exact dite_eq_left ω.property
        rw [heq]
        exact Cutoff.measurable_coefficientCutoff M.nu m
      · have heq : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField M.nu m) =
            fun _ ↦ RegCoeffField.constRegCoeffField (M.nu • (1 : Mat d)) := by
          funext ω
          exact dite_eq_right ω.property
        rw [heq]
        exact measurable_const
    exact measurable_matrix_of_entries fun i j ↦ (measurable_apply_entry x i j).comp hmeas

private theorem observation_latticePoint_eq {d : ℕ} (n : ℤ) (j : Fin d → ℤ) :
    triadicLatticePoint n j = (3 : ℝ) ^ n • fun i ↦ (j i : ℝ) := rfl

private theorem observation_translated_cell_mem {d : ℕ} (n k : ℤ) (z : Vec d)
    {j : Fin d → ℤ} (hj : j ∈ cellIndex d n k) : z + triadicLatticePoint n j ∈ cube z k := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
  simpa only [observation_latticePoint_eq, vadd_eq_add, neg_add_cancel_left] using
    (show (3 : ℝ) ^ n • (fun i ↦ (j i : ℝ)) ∈ openCubeSet (originCube d k) from hj)

private theorem haar_average_lattice_observation {d : ℕ} {n m : ℤ}
    (h : n + 2 ≤ m) (z : Vec d)
    (f : Vec d → Matrix.orthogonalGroup (Fin d) ℝ → ℝ)
    (hf : ∀ y, Integrable (f y) (haarO d)) (hpos : ∀ y R, 0 ≤ f y R) :
    (∫⁻ R, ENNReal.ofReal (latticeAverage z n (m - 2) (fun y ↦ f y R)) ∂haarO d) =
      ENNReal.ofReal (latticeAverage z n (m - 2) (fun y ↦ ∫ R, f y R ∂haarO d)) := by
  classical
  have hc : (cellIndex d n (m - 2)).ncard ≠ 0 := by
    rw [Prelim.ncard_cellIndex (by omega : n ≤ m - 2)]
    positivity
  let _ : Fintype (cellIndex d n (m - 2)) := (Set.finite_of_ncard_ne_zero hc).fintype
  let g (j : cellIndex d n (m - 2)) := f (z + triadicLatticePoint n j.val)
  let c : ℝ := ((cellIndex d n (m - 2)).ncard : ℝ)⁻¹
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, div_eq_inv_mul]
  change (∫⁻ R, ENNReal.ofReal (c * ∑ j, g j R) ∂haarO d) =
    ENNReal.ofReal (c * ∑ j, ∫ R, g j R ∂haarO d)
  have hg (j : cellIndex d n (m - 2)) : Integrable (g j) (haarO d) := hf _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_finsetSum _ fun j _ ↦ hg j).const_mul c)
    (Filter.Eventually.of_forall fun R ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ hpos _ R)), integral_const_mul, integral_finsetSum _ fun j _ ↦ hg j]

private theorem lintegral_observation_stationary {Ω O : Type*}
    [MeasurableSpace Ω] [MeasurableSpace O] (μ : Measure Ω) (ν : Measure O)
    [SFinite μ] [SFinite ν]
    (B A₀ A : O → Ω → ℝ≥0∞)
    (hB : Measurable (fun t : Ω × O ↦ B t.2 t.1))
    (hA₀ : Measurable (fun t : Ω × O ↦ A₀ t.2 t.1))
    (hA : Measurable (fun t : Ω × O ↦ A t.2 t.1))
    (rotate : O → Ω → Ω) (translate : Ω → Ω)
    (hrotLaw : ∀ R, MeasurePreserving (rotate R) μ μ)
    (htransLaw : MeasurePreserving translate μ μ)
    (hrot : ∀ R ω, B R ω = A₀ R (rotate R ω))
    (htrans : ∀ R ω, A R ω = A₀ R (translate ω)) :
    (∫⁻ ω, ∫⁻ R, B R ω ∂ν ∂μ) = ∫⁻ ω, ∫⁻ R, A R ω ∂ν ∂μ := by
  calc
    _ = ∫⁻ R, ∫⁻ ω, B R ω ∂μ ∂ν := lintegral_lintegral_swap hB.aemeasurable
    _ = ∫⁻ R, ∫⁻ ω, A R ω ∂μ ∂ν := by
      apply lintegral_congr
      intro R
      simp_rw [hrot, htrans]
      have hslice : Measurable (A₀ R) := hA₀.comp measurable_prodMk_right
      exact ((hrotLaw R).lintegral_comp hslice).trans (htransLaw.lintegral_comp hslice).symm
    _ = _ := (lintegral_lintegral_swap hA.aemeasurable).symm

private theorem finite_observationCellIndex {d : ℕ} {n m : ℤ} (hm : n + 2 ≤ m) :
    (cellIndex d n (m - 2)).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [Prelim.ncard_cellIndex (by omega : n ≤ m - 2)]
  positivity

private noncomputable def projectedObservationLatticeMoment {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) : ℝ :=
  latticeAverage z n (m - 2) (fun y ↦
    |vecDot (observationVector M n e' none z m y ω) (matVecMul (matTranspose R.1) e)| ^ p)

private theorem measurable_projectedObservationLatticeMoment {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (hm : n + 2 ≤ m) (z e e' : Vec d) (p : ℝ) (hp : 1 ≤ p) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      projectedObservationLatticeMoment M n m z e e' p t.2 t.1) := by
  classical
  let _ := (finite_observationCellIndex (d := d) hm).fintype
  let O := Matrix.orthogonalGroup (Fin d) ℝ
  have hproj : Continuous (fun R : O ↦ matVecMul (matTranspose R.1) e) :=
    continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const
  have hpow : Continuous (fun t : ℝ ↦ |t| ^ p) :=
    (Real.continuous_rpow_const (by linarith only [hp])).comp continuous_abs
  simp only [projectedObservationLatticeMoment, latticeAverage, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, ← observation_latticePoint_eq]
  refine (Finset.measurable_sum _ fun j _ ↦ ?_).div_const _
  have hv : Measurable (observationVector M n e' none z m (z + triadicLatticePoint n j.val)) :=
    measurable_cellObservationVector_from_correction M z _ e'
      (observation_cube_subset hm (observation_translated_cell_mem n (m - 2) z j.property))
      inferInstance (stronglyMeasurable_observation_correction M z m)
  refine hpow.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact ((measurable_pi_apply i).comp (hv.comp measurable_fst)).mul
    ((measurable_pi_apply i).comp (hproj.measurable.comp measurable_snd))

section

variable {d : ℕ} (M : ABKModel d)
variable
  (e_inc_vector : ∀ (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))

include e_inc_vector in
private theorem cellMoment_eq_projectedObservationLatticeMoment
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    cellMoment M n e e' p m R ω =
      projectedObservationLatticeMoment M n m 0 e e' p R (rotateEnvironment R.1 ω) := by
  classical
  let _ := neZero_of_model M
  let _ := (finite_observationCellIndex (d := d) hm).fintype
  simp only [cellMoment, projectedObservationLatticeMoment, latticeAverage, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, zero_add, ← observation_latticePoint_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let y := triadicLatticePoint n j.val
  have hy : y ∈ cube (0 : Vec d) (m - 2) := by
    simpa only [zero_add] using observation_translated_cell_mem n (m - 2) (0 : Vec d) j.property
  have hz0 : ∃ k : Fin d → ℤ, (0 : Vec d) = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ) :=
    ⟨0, by ext i; simp⟩
  have hdot := e_inc_vector n m 0 y e' (matVecMul (matTranspose R.1) e)
    hm hz0 ⟨j.val, observation_latticePoint_eq n j.val⟩ hy none (by simp) (rotateEnvironment R.1 ω)
  rw [hdot, observationValue, rotCube,
    rotated_solutionGrad_average M hI R m (observation_cube_subset hm hy) e ω, rotation_vecDot R.2]
  rfl

include e_inc_vector in
private theorem projectedObservationLatticeMoment_translate
    (n m : ℤ) (hm : n + 2 ≤ m) (z e e' : Vec d) (p : ℝ)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    projectedObservationLatticeMoment M n m z e e' p R ω =
      projectedObservationLatticeMoment M n m 0 e e' p R (ShellField.translateSequence z ω) := by
  classical
  let _ := (finite_observationCellIndex (d := d) hm).fintype
  simp only [projectedObservationLatticeMoment, latticeAverage, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, zero_add, ← observation_latticePoint_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let y := triadicLatticePoint n j.val
  have hy : y ∈ cube (0 : Vec d) (m - 2) := by
    simpa only [zero_add] using observation_translated_cell_mem n (m - 2) (0 : Vec d) j.property
  have hgrid : ∃ k : Fin d → ℤ, z + y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ) := by
    obtain ⟨k, hk⟩ := hz
    have hg : z + y ∈ Set.range (triadicLatticePoint (d := d) n) := by
      rw [hk, ← Prelim.range_latticePoint_add_eq (by omega : n ≤ m - 2) k]
      exact ⟨j.val, rfl⟩
    obtain ⟨k', hk'⟩ := hg
    exact ⟨k', hk'.symm⟩
  have hz0 : ∃ k : Fin d → ℤ, (0 : Vec d) = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ) :=
    ⟨0, by ext i; simp⟩
  let ξ := matVecMul (matTranspose R.1) e
  have hdot₀ := e_inc_vector n m 0 y e' ξ hm hz0 ⟨j.val, observation_latticePoint_eq n j.val⟩
    hy none (by simp) (ShellField.translateSequence z ω)
  have hdot := e_inc_vector n m z (z + y) e' ξ hm hz hgrid
    (observation_translated_cell_mem n (m - 2) z j.property) none (by simp) ω
  rw [hdot, hdot₀, observationValue, observationValue,
    harmonicCubeGrad_average_translate M n m z y ξ (observation_cube_subset hm hy)]

include e_inc_vector in
private theorem lintegral_cellMoment_eq_observation
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hp : 1 ≤ p) :
    (∫⁻ ω, ∫⁻ R, ENNReal.ofReal (cellMoment M n e e' p m R ω) ∂haarO d ∂M.P.toMeasure) =
      ∫⁻ ω, ∫⁻ R, ENNReal.ofReal (projectedObservationLatticeMoment M n m z e e' p R ω)
        ∂haarO d ∂M.P.toMeasure := by
  let _ := isProbabilityMeasure_haarO (d := d)
  let O := Matrix.orthogonalGroup (Fin d) ℝ
  let Ω := ℤ → ShellField d
  let B (R : O) (ω : Ω) := ENNReal.ofReal (cellMoment M n e e' p m R ω)
  let F (z' : Vec d) (R : O) (ω : Ω) :=
    ENNReal.ofReal (projectedObservationLatticeMoment M n m z' e e' p R ω)
  have hB : Measurable (fun t : Ω × O ↦ B t.2 t.1) :=
    (measurable_cellMoment M n m e e' hm hp).ennreal_ofReal
  have hmeas (z' : Vec d) : Measurable (fun t : Ω × O ↦ F z' t.2 t.1) :=
    (measurable_projectedObservationLatticeMoment M n m hm z' e e' p hp).ennreal_ofReal
  have hrotLaw (R : O) : MeasurePreserving (rotateEnvironment R.1) M.P.toMeasure M.P.toMeasure :=
    (shellLaw_invariant M hI z R.1 R.2).2.1
  have htransLaw : MeasurePreserving (ShellField.translateSequence z) M.P.toMeasure M.P.toMeasure :=
    (shellLaw_invariant M hI z (1 : Mat d) (one_mem _)).1
  have hrot (R : O) (ω : Ω) : B R ω = F 0 R (rotateEnvironment R.1 ω) :=
    congrArg ENNReal.ofReal
      (cellMoment_eq_projectedObservationLatticeMoment M e_inc_vector n m hm e e' p hI R ω)
  have htrans (R : O) (ω : Ω) : F z R ω = F 0 R (ShellField.translateSequence z ω) :=
    congrArg ENNReal.ofReal
      (projectedObservationLatticeMoment_translate M e_inc_vector n m hm z e e' p hz R ω)
  exact lintegral_observation_stationary M.P.toMeasure (haarO d) B (F 0) (F z)
    hB (hmeas 0) (hmeas z) (fun R : O ↦ rotateEnvironment R.1) (ShellField.translateSequence z)
    hrotLaw htransLaw hrot htrans

end

/-- Equation (3.27) (rotation stationarity). Pullback and stationarity express the rotated moment as
the Haar average of the projection of the unrotated observation vector. -/
theorem cell_observation_moment_rotation_of_inputs {d : ℕ} (M : ABKModel d)
    (e_inc_vector : ∀ (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_he : vecNorm e = 1) (he' : e' ≠ 0) (hp : 1 ≤ p) :
    ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m =
      ENNReal.ofReal (kappa d p)⁻¹ * ∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2) (fun y ↦
        ∫ R : Matrix.orthogonalGroup (Fin d) ℝ,
          |vecDot (observationVector M n e' none z m y ω) (matVecMul (matTranspose R.1) e)| ^ p ∂haarO d))
        ∂M.P.toMeasure := by
  have hnorm : 0 < vecNorm e' := by
    rw [Book.Ch02.vecNorm, norm_pos_iff]
    exact fun h ↦ he' (WithLp.toLp_injective 2 h)
  have hk := (kappa_pos_le_one M.shellPrefix.dimension hp).1
  have hnormalize : ENNReal.ofReal (vecNorm e' ^ p) *
      ENNReal.ofReal ((kappa d p * vecNorm e' ^ p)⁻¹) = ENNReal.ofReal ((kappa d p)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (mul_pos hk (Real.rpow_pos_of_pos hnorm _)),
      ENNReal.ofReal_inv_of_pos hk, ENNReal.ofReal_mul hk.le,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      mul_left_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hnorm _)).ne'
        ENNReal.ofReal_ne_top, mul_one]
  let _ := isProbabilityMeasure_haarO (d := d)
  rw [structureFunction, normalization, ← mul_assoc, hnormalize,
    lintegral_cellMoment_eq_observation M e_inc_vector n m z e e' p hI hm hz hp]
  congr 1
  apply lintegral_congr
  intro ω
  unfold projectedObservationLatticeMoment
  apply haar_average_lattice_observation hm z
  · intro y
    simp_rw [dot_haar_projection]
    exact (Misc.integral_haarO_projected_moment M.shellPrefix.dimension hp e
      (observationVector M n e' none z m y ω)).1
  · intro y R
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- Equation (3.27). The cell moment is the expected power of the observation-vector norm. -/
theorem cell_observation_moment_eq_of_inputs {d : ℕ} (M : ABKModel d)
    (e_inc_vector : ∀ (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    (n m : ℤ) (z e e' : Vec d) (p : ℝ) (hI : IsRotationInvariant M)
    (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (he : vecNorm e = 1) (he' : e' ≠ 0) (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (m - 2)
      (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p)) ∂M.P.toMeasure) =
      ENNReal.ofReal (vecNorm e' ^ p) * structureFunction M n e e' p m := by
  have hd := M.shellPrefix.dimension
  have hk := (kappa_pos_le_one hd hp).1
  rw [cell_observation_moment_rotation_of_inputs M e_inc_vector n m z e e' p hI hm hz he he' hp]
  simp_rw [haar_projection hd hp _ e he]
  have heq (ω : ℤ → ShellField d) :
      latticeAverage z n (m - 2) (fun y ↦ kappa d p * vecNorm (observationVector M n e' none z m y ω) ^ p) =
        kappa d p * latticeAverage z n (m - 2) (fun y ↦ vecNorm (observationVector M n e' none z m y ω) ^ p) := by
    unfold latticeAverage
    simp_rw [mul_comm (kappa d p)]
    rw [← finsum_mem_mul]
    ring
  simp_rw [heq, ENNReal.ofReal_mul hk.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hk.le),
    inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]

end AZCondensed.Model
