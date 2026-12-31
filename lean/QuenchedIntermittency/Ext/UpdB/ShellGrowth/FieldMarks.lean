module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ClipMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
import AnomalousScaling.Prelim.Defs.Rotation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The law of the marks

The mark of a point is the skew part of a uniform point of the Frobenius unit ball of the
matrices. Its law is invariant under the conjugations by orthogonal matrices and under the
negation, and it charges every neighbourhood of every skew matrix of Frobenius norm less than
one. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- Lebesgue measure on the matrices. -/
@[expose] noncomputable def matVolume (d : ℕ) : Measure (Mat d) :=
  (volume : Measure (Fin d → Fin d → ℝ))

/-- The Frobenius unit ball. -/
@[expose] def frobeniusBall (d : ℕ) : Set (Mat d) := {B | matrixFrobeniusNorm B ≤ 1}

private theorem isCompact_frobeniusBall : IsCompact (frobeniusBall d) := by
  have h : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.pi Set.univ fun _ : Fin d ↦
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine h.of_isClosed_subset (isClosed_le continuous_matrixFrobeniusNorm continuous_const)
    fun B hB a _ b _ ↦ abs_le.1 ((abs_entry_le_matrixFrobeniusNorm B a b).trans hB)

private theorem isOpen_ball : IsOpen {B : Mat d | matrixFrobeniusNorm B < 1} :=
  isOpen_lt continuous_matrixFrobeniusNorm continuous_const

private theorem matVolume_pos {U : Set (Mat d)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < matVolume d U :=
  IsOpen.measure_pos (volume : Measure (Fin d → Fin d → ℝ)) (U := U) hU hne

private theorem matVolume_ball_ne_zero : matVolume d (frobeniusBall d) ≠ 0 :=
  ((matVolume_pos isOpen_ball ⟨0, by simp [matrixFrobeniusNorm, matrixFrobeniusNormSq]⟩).trans_le
    (measure_mono fun _ (h : matrixFrobeniusNorm _ < 1) ↦ h.le)).ne'

private theorem matVolume_ball_ne_top : matVolume d (frobeniusBall d) ≠ ∞ := by
  let K : Set (Fin d → Fin d → ℝ) := frobeniusBall d
  have hK : IsCompact K := isCompact_frobeniusBall
  exact (hK.measure_lt_top (μ := volume)).ne

private theorem measurableSet_ball : MeasurableSet (frobeniusBall d) :=
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  isCompact_frobeniusBall.isClosed.measurableSet

theorem measurable_skewPart : Measurable (skewPart : Mat d → Mat d) :=
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  continuous_skewPart.measurable

/-- The law of the marks: the skew part of a uniform point of the Frobenius unit ball. -/
@[expose] noncomputable def markLaw (d : ℕ) : Measure (Mat d) :=
  (cond (matVolume d) (frobeniusBall d)).map skewPart

instance (d : ℕ) : IsProbabilityMeasure (markLaw d) := by
  have : IsProbabilityMeasure (cond (matVolume d) (frobeniusBall d)) :=
    cond_isProbabilityMeasure_of_finite matVolume_ball_ne_zero matVolume_ball_ne_top
  exact (Measure.isProbabilityMeasure_map_iff measurable_skewPart.aemeasurable).2 this

/-- A linear automorphism which preserves the ball and commutes with the skew part preserves the
law of the marks. -/
private theorem measurePreserving_markLaw (e : Mat d ≃ₗ[ℝ] Mat d)
    (hball : ∀ B, matrixFrobeniusNorm (e B) = matrixFrobeniusNorm B)
    (hskew : ∀ B, skewPart (e B) = e (skewPart B)) :
    MeasurePreserving e (markLaw d) (markLaw d) := by
  have hpre : e ⁻¹' frobeniusBall d = frobeniusBall d := by
    ext B
    simp only [frobeniusBall, Set.mem_preimage, Set.mem_ofPred_eq, hball]
  let f : (Fin d → Fin d → ℝ) →ₗ[ℝ] (Fin d → Fin d → ℝ) := (e : Mat d →ₗ[ℝ] Mat d)
  have hdet : LinearMap.det f ≠ 0 := (LinearEquiv.isUnit_det' e).ne_zero
  have hmap : (matVolume d).map e = ENNReal.ofReal |(LinearMap.det f)⁻¹| • matVolume d :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Fin d → Fin d → ℝ)) (f := f) hdet
  have hem : Measurable e :=
    have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
    (LinearMap.continuous_of_finiteDimensional (e : Mat d →ₗ[ℝ] Mat d)).measurable
  have hone : ENNReal.ofReal |(LinearMap.det f)⁻¹| = 1 := by
    have h := congrArg (fun μ : Measure (Mat d) ↦ μ (frobeniusBall d)) hmap
    simp only [Measure.map_apply hem measurableSet_ball, hpre, Measure.smul_apply,
      smul_eq_mul] at h
    exact ((ENNReal.mul_eq_right matVolume_ball_ne_zero matVolume_ball_ne_top).1 h.symm)
  have hvol : MeasurePreserving e (matVolume d) (matVolume d) :=
    ⟨hem, by rw [hmap, hone, one_smul]⟩
  have hcond : MeasurePreserving e (cond (matVolume d) (frobeniusBall d))
      (cond (matVolume d) (frobeniusBall d)) := by
    have h := (hvol.restrict_preimage measurableSet_ball).smul_measure
      (matVolume d (frobeniusBall d))⁻¹
    rwa [hpre] at h
  refine ⟨hem, ?_⟩
  rw [markLaw, Measure.map_map hem measurable_skewPart]
  conv_rhs => rw [← hcond.map_eq, Measure.map_map measurable_skewPart hem]
  exact congrArg (Measure.map · _) (funext fun B ↦ (hskew B).symm)

/-- The law of the marks is isotropic. -/
theorem measurePreserving_conj_markLaw {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (fun B : Mat d ↦ R * B * matTranspose R) (markLaw d) (markLaw d) := by
  have h1 := AnomalousScaling.orthogonal_transpose_mul hR
  have h2 := AnomalousScaling.orthogonal_mul_transpose hR
  let e : Mat d ≃ₗ[ℝ] Mat d :=
    { toFun := fun B ↦ R * B * matTranspose R
      map_add' := fun B B' ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c B ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      invFun := fun B ↦ matTranspose R * B * R
      left_inv := fun B ↦ by
        change matTranspose R * (R * B * matTranspose R) * R = B
        rw [Matrix.mul_assoc R, ← Matrix.mul_assoc (matTranspose R), h1, Matrix.one_mul,
          Matrix.mul_assoc, h1, Matrix.mul_one]
      right_inv := fun B ↦ by
        change R * (matTranspose R * B * R) * matTranspose R = B
        rw [Matrix.mul_assoc (matTranspose R), ← Matrix.mul_assoc R, h2, Matrix.one_mul,
          Matrix.mul_assoc, h2, Matrix.mul_one] }
  exact measurePreserving_markLaw e (matrixFrobeniusNorm_conj hR) (skewPart_conj R)

/-- The law of the marks is symmetric. -/
theorem measurePreserving_neg_markLaw :
    MeasurePreserving (fun B : Mat d ↦ -B) (markLaw d) (markLaw d) :=
  measurePreserving_markLaw (LinearEquiv.neg ℝ)
    (fun B ↦ by simpa using matrixFrobeniusNorm_smul (-1) B) skewPart_neg

/-- The marks charge every neighbourhood of every skew matrix in the open unit ball. -/
theorem markLaw_pos {U : Set (Mat d)} (hU : IsOpen U) {E : Mat d} (hE : E ∈ U)
    (hskew : ∀ a b, E a b = -E b a) (hnorm : matrixFrobeniusNorm E < 1) : 0 < markLaw d U := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  rw [markLaw, Measure.map_apply measurable_skewPart hU.measurableSet,
    cond_apply measurableSet_ball]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 matVolume_ball_ne_top) ?_
  refine ((matVolume_pos (isOpen_ball.inter (hU.preimage continuous_skewPart))
    ⟨E, hnorm, ?_⟩).trans_le (measure_mono (Set.inter_subset_inter_left _
      fun _ (h : matrixFrobeniusNorm _ < 1) ↦ h.le))).ne'
  rwa [Set.mem_preimage, skewPart_eq_self hskew]

end QuenchedIntermittency.ShellGrowth
