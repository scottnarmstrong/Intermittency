module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Response
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import AnomalousScaling.Prelim.Compare.Flux
import Homogenization.Sobolev.PotentialSolenoidalL2Recovery
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-!
# Pointwise control of the one-cube response

Step 1 of the proof of the modified-field estimate (AZ, §12, lines 324–326).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.CorrectionFieldData (integrableOn_vecDot_const_left_of_memVectorL2)
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
  (vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg)

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem patch_completeSquare (v f : Vec d) {a : ℝ} (ha : 0 < a) :
    -(1 / 2 : ℝ) * (a * vecNormSq v) + vecDot f v ≤ vecNormSq f / (2 * a) := by
  have h := vecNormSq_nonneg (a • v + (-f))
  simp only [vecNormSq, vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right,
    vecDot_neg_left, vecDot_neg_right, vecDot_comm v f] at h
  rw [le_div_iff₀ (by positivity)]
  unfold vecNormSq
  nlinarith only [h]

private theorem patch_responseIntegrand_le {U : Set (Vec d)} {b : CoeffField d}
    {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) {e x : Vec d} (he : vecNorm e = 1)
    {K : Mat d} (hK : matTranspose K = -K) (hb : b x = a • (1 : Mat d) + K)
    (u : AHarmonicFunction b U) :
    scalarResponseIntegrand U b ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) u x ≤
      ((σ - a) ^ 2 + matrixNorm K ^ 2) / (2 * σ * a) := by
  let v := u.toH1.grad x
  let w := (σ - a) • e + matVecMul K e
  have hs := Real.sqrt_pos.2 hσ
  have he' : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
  have hquad : ∀ y : Vec d, vecDot y (matVecMul (b x) y) = a * vecNormSq y := by
    intro y
    rw [hb, add_matVecMul, smul_matVecMul, show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec, vecDot_add_right, vecDot_smul_right,
      vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hK, add_zero, vecNormSq]
  have hlin : -vecDot ((Real.sqrt σ)⁻¹ • e) (matVecMul (b x) v) +
      vecDot (Real.sqrt σ • e) v = vecDot ((Real.sqrt σ)⁻¹ • w) v := by
    have hk : vecDot e (matVecMul K v) = -vecDot (matVecMul K e) v := by
      rw [← vecDot_matVecMul_transpose, hK, neg_matVecMul, vecDot_neg_right, neg_neg]
    simp only [hb, add_matVecMul, smul_matVecMul, show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec, vecDot_add_right, vecDot_smul_right,
      vecDot_smul_left, hk, w, vecDot_add_left]
    field_simp
    rw [Real.sq_sqrt hσ.le]
    ring
  have hw : vecNormSq w ≤ (σ - a) ^ 2 + matrixNorm K ^ 2 := by
    have hz := vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hK e
    have h := vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq K e
    rw [← matrixNorm_eq_matrixOperatorNorm, he', mul_one] at h
    change vecDot w w ≤ _
    simp only [w, vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_comm (matVecMul K e) e, hz, mul_zero, add_zero, zero_add]
    change (σ - a) * ((σ - a) * vecNormSq e) + vecNormSq (matVecMul K e) ≤ _
    rw [he']
    nlinarith only [h]
  unfold scalarResponseIntegrand
  change -(1 / 2 * vecDot v (matVecMul (symmPart (b x)) v)) - _ + _ ≤ _
  rw [vecDot_matVecMul_symmPart, hquad, sub_eq_add_neg, add_assoc, hlin]
  rw [← neg_mul]
  refine (patch_completeSquare v ((Real.sqrt σ)⁻¹ • w) ha).trans ?_
  rw [vecNormSq_smul, inv_pow, Real.sq_sqrt hσ.le]
  calc
    _ = vecNormSq w / (2 * σ * a) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hw (by positivity)

private theorem patch_responseJ_le {U : Set (Vec d)} (hU : MeasurableSet U)
    (hvol : (volume U).toReal ≠ 0) {b : CoeffField d} (hb : IsUniformlyElliptic U b)
    {σ B : ℝ} (hσ : 0 < σ) {e : Vec d} (he : vecNorm e = 1)
    {α : Vec d → ℝ} {K : CoeffField d}
    (hα : ∀ x ∈ U, 0 < α x)
    (hK : ∀ x ∈ U, matTranspose (K x) = -K x)
    (hfield : ∀ x ∈ U, b x = α x • (1 : Mat d) + K x)
    (hB : ∀ x ∈ U, ((σ - α x) ^ 2 + matrixNorm (K x) ^ 2) / (2 * σ * α x) ≤ B) :
    ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b ≤ B := by
  let p := (Real.sqrt σ)⁻¹ • e
  let q := Real.sqrt σ • e
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (fun h ↦ hvol (h ▸ ENNReal.toReal_top))
  apply csSup_le (responseJValueSet_nonempty U p q b)
  rintro _ ⟨u, rfl⟩
  have hg := u.toH1.grad_memVectorL2
  have hf := AnomalousScaling.compare_memVectorL2_flux hb hg
  have hint : IntegrableOn (scalarResponseIntegrand U b p q u) U := by
    have hE := integrableOn_vecDot_of_memVectorL2 hg hf
    have hp := integrableOn_vecDot_const_left_of_memVectorL2 p hf
    have hq := integrableOn_vecDot_const_left_of_memVectorL2 q hg
    unfold scalarResponseIntegrand
    simp_rw [vecDot_matVecMul_symmPart]
    exact (((hE.const_mul (1 / 2)).neg.sub hp).add hq)
  exact volumeAverage_le_of_le_on hU hint hvol fun x hx ↦
    (patch_responseIntegrand_le hσ (hα x hx) he (hK x hx) (hfield x hx) u).trans (hB x hx)

/-- The bound in AZ 12:326, expressed against any pointwise upper bound on the displayed quotient. -/
theorem modified_coarseJ_le_of_scalar_add_skew {U : Set (Vec d)} (hU : MeasurableSet U)
    (hvol : (volume U).toReal ≠ 0) {σ : ℝ} (hσ : 0 < σ) {b : CoeffField d}
    (hb : IsUniformlyElliptic U b) {α : Vec d → ℝ} {K : CoeffField d}
    (hα : ∀ x ∈ U, 0 < α x)
    (hK : ∀ x ∈ U, matTranspose (K x) = -K x)
    (hfield : ∀ x ∈ U, b x = α x • (1 : Mat d) + K x)
    {B : ℝ}
    (hB : ∀ x ∈ U, ((σ - α x) ^ 2 + matrixNorm (K x) ^ 2) / (2 * σ * α x) ≤ B) :
    coarseJ U b σ ≤ B := by
  unfold coarseJ
  by_cases hn : (coarseJValueSet U b σ).Nonempty
  · apply csSup_le hn
    rintro _ ⟨e, he, rfl⟩
    refine max_le (patch_responseJ_le hU hvol hb hσ he hα hK hfield hB) ?_
    apply patch_responseJ_le hU hvol (compare_isUniformlyElliptic_adjoint hb) hσ he
      (K := fun x ↦ -K x) hα
    · intro x hx
      change (-K x).transpose = -(-K x)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (hK x hx)
    · intro x hx
      change (b x).transpose = _
      rw [hfield x hx, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      exact congrArg (fun A ↦ α x • (1 : Mat d) + A) (hK x hx)
    · intro x hx
      have hneg : matrixNorm (-K x) = matrixNorm (K x) := by
        open scoped Matrix.Norms.L2Operator in
        rw [matrixNorm_eq_matrixOperatorNorm, matrixNorm_eq_matrixOperatorNorm,
          matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm, norm_neg]
      simpa only [hneg] using hB x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr
      (fun he ↦ hvol (by rw [he, measure_empty, ENNReal.toReal_zero]))
    obtain ⟨x, hx⟩ := hne
    have := hα x hx
    exact (by positivity : 0 ≤ ((σ - α x) ^ 2 + matrixNorm (K x) ^ 2) /
      (2 * σ * α x)).trans (hB x hx)

end AnomalousScaling.LocalStability
