module

public import SpontaneousStochasticity.Compare.Fields
import SpontaneousStochasticity.Compare.Radius
public import SpontaneousStochasticity.Blocks.FieldClass
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Blocks.RestrictionIndependence
import SpontaneousStochasticity.Blocks.ValueMoments
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Admission of the comparison field to the stationary cutoff class -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_frobenius_conjugation (R A : Mat d) (hR : IsSignedPermutationMatrix R) :
    matrixFrobeniusNorm (R.transpose * A * R) = matrixFrobeniusNorm A := by
  simp only [matrixFrobeniusNorm_eq_matNorm, matNorm, matNormSq_eq_trace_transpose_mul]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have orth : R * R.transpose = 1 := hR.mul_transpose_self
  calc
    Matrix.trace ((R.transpose * (A.transpose * R)) * (R.transpose * A * R)) =
        Matrix.trace (R.transpose * (A.transpose * ((R * R.transpose) * (A * R)))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (R.transpose * (A.transpose * (A * R))) := by
      rw [orth, Matrix.one_mul]
    _ = Matrix.trace (A.transpose * A) := by
      rw [Matrix.trace_mul_comm R.transpose]
      rw [← Matrix.mul_assoc A.transpose A R, Matrix.mul_assoc (A.transpose * A) R,
        orth, Matrix.mul_one]

private theorem comparison_frobenius_neg (A : Mat d) :
    matrixFrobeniusNorm (-A) = matrixFrobeniusNorm A := by
  simp only [matrixFrobeniusNorm, matrixFrobeniusNormSq, Matrix.neg_apply, neg_sq]

private theorem comparison_frobenius_scale (t : ℝ) (A : Mat d) :
    matrixFrobeniusNorm (t • A) = |t| * matrixFrobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [matrixFrobeniusNorm_eq_matNorm, matNorm_eq_norm, Real.norm_eq_abs] using
    (norm_smul t A)

private theorem comparison_law_postcomp {κ κ' : ShellSequence d → Vec d → Mat d}
    (hκ : @Measurable _ _ inferInstance MeasurableSpace.pi κ)
    (hκ' : @Measurable _ _ inferInstance MeasurableSpace.pi κ')
    (he : Blocks.skewFieldLaw P κ = Blocks.skewFieldLaw P κ')
    {g : Mat d → Mat d} (hg : Measurable g) :
    Blocks.skewFieldLaw P (fun j x => g (κ j x)) =
      Blocks.skewFieldLaw P (fun j x => g (κ' j x)) := by
  let : MeasurableSpace (Vec d → Mat d) := MeasurableSpace.pi
  let T (f : Vec d → Mat d) (x : Vec d) := g (f x)
  have hT : Measurable T := Measurable.of_eval fun x => hg.comp (measurable_pi_apply x)
  change Measure.map κ P.toMeasure = Measure.map κ' P.toMeasure at he
  change Measure.map (T ∘ κ) P.toMeasure = Measure.map (T ∘ κ') P.toMeasure
  rw [← Measure.map_map hT hκ, ← Measure.map_map hT hκ', he]

private theorem comparison_restriction_postcomp (κ : ShellSequence d → Vec d → Mat d)
    {g : Mat d → Mat d} (hg : Measurable g) (U : Set (Vec d)) :
    Blocks.skewRestrictionSigma (fun j x => g (κ j x)) U ≤ Blocks.skewRestrictionSigma κ U := by
  let T (f : U → Mat d) (x : U) := g (f x)
  have hT : @Measurable _ _ MeasurableSpace.pi MeasurableSpace.pi T :=
    Measurable.of_eval fun x => hg.comp (measurable_pi_apply x)
  change MeasurableSpace.comap (T ∘ fun j x => κ j x.1) MeasurableSpace.pi ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

private theorem comparison_bounded_cube_moment
    (f : ShellSequence d → Vec d → Mat d) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ j x, matrixOperatorNorm (f j x) ≤ M)
    (hc : ∀ j, Continuous (f j)) (hm : ∀ x, Measurable (fun j => f j x))
    (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun j => Blocks.skewSupNorm (openCube (0 : Vec d) 1) (f j))
      (ENNReal.ofReal p) P.toMeasure < ⊤ := by
  let U := openCube (0 : Vec d) 1
  have hU : (0 : Vec d) ∈ U := by simp [U, openCube]
  let : Nonempty U := ⟨⟨0, hU⟩⟩
  have hbound (j : ShellSequence d) : BddAbove (Set.range fun x : U =>
      matrixOperatorNorm (f j x)) := ⟨M, Set.forall_mem_range.mpr fun x => hf j x⟩
  have hle (j : ShellSequence d) : Blocks.skewSupNorm U (f j) ≤ M :=
    ciSup_le fun x => hf j x
  have hnonneg (j : ShellSequence d) : 0 ≤ Blocks.skewSupNorm U (f j) :=
    (matrixOperatorNorm_nonneg _).trans (le_ciSup (hbound j) ⟨0, hU⟩)
  have he : eLpNorm (fun _ : ShellSequence d => M) (ENNReal.ofReal p) P.toMeasure < ⊤ :=
    (eLpNorm_const_lt_top_iff (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).2
      (by simp)
  have hmeas : Measurable (fun j => Blocks.skewSupNorm U (f j)) := by
    simpa only [U, zpow_zero] using Blocks.skewSupNorm_measurable_of_continuous 0
      (0 : Vec d) hc hm
  refine (eLpNorm_mono_enorm (g := fun _ => M) hmeas.aestronglyMeasurable
    fun j => ?_).trans_lt he
  rw [Real.enorm_eq_ofReal (hnonneg j), Real.enorm_eq_ofReal hM]
  exact ENNReal.ofReal_le_ofReal (hle j)

private theorem comparison_stationarySkewField_postcomp
    {κ : ShellSequence d → Vec d → Mat d} {r : ℝ} (hκ : Blocks.IsStationarySkewField P κ r)
    {g : Mat d → Mat d} (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ A, matrixOperatorNorm (g A) ≤ M)
    (hskew : ∀ A : Mat d, A.transpose = -A → (g A).transpose = -g A)
    (hneg : ∀ A, g (-A) = -g A)
    (hrot : ∀ R : Mat d, IsSignedPermutationMatrix R → ∀ A,
      g (R.transpose * A * R) = R.transpose * g A * R) :
    Blocks.IsStationarySkewField P (fun j x => g (κ j x)) r := by
  let : MeasurableSpace (Vec d → Mat d) := MeasurableSpace.pi
  obtain ⟨hb, hbc, hbs, hbt, _, hbn, hbr, hbi⟩ := hκ
  have hm (x : Vec d) : Measurable (fun j => g (κ j x)) :=
    hg.measurable.comp ((measurable_pi_apply x).comp hb)
  have hc (j : ShellSequence d) : Continuous (fun x => g (κ j x)) := hg.comp (hbc j)
  refine ⟨Measurable.of_eval hm, hc, fun j x => hskew _ (hbs j x),
    fun y j x => congrArg g (hbt y j x), ?_, ?_, ?_, ?_⟩
  · exact comparison_bounded_cube_moment _ hM (fun j x => hnorm (κ j x)) hc hm
  · have hmneg : Measurable (fun j x => -κ j x) :=
      Measurable.of_eval fun x => ((measurable_pi_apply x).comp hb).neg
    convert comparison_law_postcomp hmneg hb hbn hg.measurable using 1
    apply congrArg (Blocks.skewFieldLaw P)
    exact funext fun j => funext fun x => (hneg (κ j x)).symm
  · intro R hR
    have hmrot : Measurable (fun j x => R.transpose * κ j (matVecMul R x) * R) := by
      apply Measurable.of_eval
      intro x
      exact ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
        ((measurable_pi_apply (matVecMul R x)).comp hb)
    convert comparison_law_postcomp hmrot hb (hbr R hR) hg.measurable using 1
    apply congrArg (Blocks.skewFieldLaw P)
    exact funext fun j => funext fun x => (hrot R hR (κ j (matVecMul R x))).symm
  · intro U V hU hV hsep
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hbi U V hU hV hsep)
        (comparison_restriction_postcomp κ hg.measurable U))
      (comparison_restriction_postcomp κ hg.measurable V)

private theorem comparisonClip_neg (psi : ℝ → ℝ) (rho : ℝ) (A : Mat d) :
    comparisonClip psi rho (-A) = -comparisonClip psi rho A := by
  simp only [comparisonClip, comparison_frobenius_neg, smul_neg]

private theorem comparisonScale_conjugation (q : ℝ) (R A : Mat d) :
    q • (R.transpose * A * R) = R.transpose * (q • A) * R := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem comparisonClip_conjugation (psi : ℝ → ℝ) (rho : ℝ)
    (R A : Mat d) (hR : IsSignedPermutationMatrix R) :
    comparisonClip psi rho (R.transpose * A * R) =
      R.transpose * comparisonClip psi rho A * R := by
  rw [comparisonClip, comparison_frobenius_conjugation _ _ hR]
  exact comparisonScale_conjugation _ _ _

private theorem comparison_scaledClip_skew (psi : ℝ → ℝ) (rho q t : ℝ) (A : Mat d)
    (hA : A.transpose = -A) :
    (t • comparisonClip psi rho (q • A)).transpose = -(t • comparisonClip psi rho (q • A)) := by
  have ht : (q • A).transpose = -(q • A) := by
    rw [Matrix.transpose_smul, hA, smul_neg]
  rw [Matrix.transpose_smul, comparisonClip_skew ht, smul_neg]

private theorem comparison_scaledClip_bound {psi : ℝ → ℝ}
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    {rho : ℝ} (hrho : 0 < rho) (q t : ℝ) (A : Mat d) :
    matrixOperatorNorm (t • comparisonClip psi rho (q • A)) ≤ |t| * rho := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans ?_
  rw [comparison_frobenius_scale]
  exact mul_le_mul_of_nonneg_left (comparisonClip_frobenius_le hrho hpsi hzero _) (abs_nonneg _)

private theorem comparison_scaledClip_continuous {psi : ℝ → ℝ} (hcont : Continuous psi)
    (rho q t : ℝ) : Continuous (fun A : Mat d => t • comparisonClip psi rho (q • A)) := by
  have hq : Continuous (fun A : Mat d => q • A) := continuous_id.const_smul q
  have hg := (continuous_comparisonClip (d := d) hcont rho).comp hq
  exact hg.const_smul t

private theorem comparison_scaledClip_rotate (psi : ℝ → ℝ) (rho q t : ℝ) (R A : Mat d)
    (hR : IsSignedPermutationMatrix R) :
    t • comparisonClip psi rho (q • (R.transpose * A * R)) =
      R.transpose * (t • comparisonClip psi rho (q • A)) * R := by
  rw [comparisonScale_conjugation q, comparisonClip_conjugation _ _ _ _ hR,
    comparisonScale_conjugation t]

private theorem comparison_stationarySkewField_clip
    {κ : ShellSequence d → Vec d → Mat d} {r : ℝ} (hκ : Blocks.IsStationarySkewField P κ r)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) {rho : ℝ} (hrho : 0 < rho) (q t : ℝ) :
    Blocks.IsStationarySkewField P (fun j x => t • comparisonClip psi rho (q • κ j x)) r := by
  exact comparison_stationarySkewField_postcomp hκ
    (comparison_scaledClip_continuous hcont rho q t) (mul_nonneg (abs_nonneg t) hrho.le)
    (comparison_scaledClip_bound hpsi hzero hrho q t) (comparison_scaledClip_skew psi rho q t)
    (fun A => by simp only [smul_neg, comparisonClip_neg])
    (fun R hR A => comparison_scaledClip_rotate psi rho q t R A hR)

/-- The clipped upper block remains in the stationary skew-field class
after multiplication by any scalar, in particular either signed cutoff diffusivity. -/
theorem clippedUpperBlock_isStationarySkewField (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh : h0 < h)
    (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (t : ℝ) :
    Blocks.IsStationarySkewField P
      (fun j x => t • clippedUpperBlock P hP nu m h h0 hd psi j x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
  have hab : m + h0 < m + h := add_lt_add_right hh m
  unfold clippedUpperBlock Blocks.normalizedUpperBlock
  exact comparison_stationarySkewField_clip
    (Blocks.finiteShellIncrement_isStationarySkewField hP _ _ _ hab le_rfl)
    hcont hpsi hzero (comparisonRadius_pos_of_dimension hd) _ t

/-- The pointwise bound on the clipped upper block holds on every sample. -/
theorem clippedUpperBlock_frobenius_le (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (hd : 2 ≤ d) {psi : ℝ → ℝ} (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (j : ShellSequence d) (x : Vec d) :
    matrixFrobeniusNorm (clippedUpperBlock P hP nu m h h0 hd psi j x) ≤ comparisonRadius hd :=
  comparisonClip_frobenius_le (comparisonRadius_pos_of_dimension hd) hpsi hzero _

/-- The first spatial derivative is Lipschitz on a neighborhood of each
point for every sample, in particular on the common regularity event. -/
theorem clippedUpperBlock_locally_lipschitz_fderiv (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hpsi : ContDiff ℝ 2 psi)
    (hone : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), psi t = 1)
    (j : ShellSequence d) (x : Vec d) :
    ∃ (K : NNReal) (U : Set (Vec d)), U ∈ nhds x ∧
      LipschitzOnWith K (fderiv ℝ (clippedUpperBlock P hP nu m h h0 hd psi j)) U := by
  have hc := clippedUpperBlock_contDiff_two hP nu m h h0 hd
    (comparison_euclideanProjection64_norm_pos hd) hpsi hone j
  have hdf : ContDiff ℝ 1 (fderiv ℝ (clippedUpperBlock P hP nu m h h0 hd psi j)) :=
    hc.fderiv_right (by norm_num)
  exact hdf.contDiffAt.exists_lipschitzOnWith

end SpontaneousStochasticity.Compare
