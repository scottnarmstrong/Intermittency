module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Defs.Size
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Finiteness of the weighted error for a uniformly elliptic field

A bound on the scalar response integrand supplies a common majorant on
all contained rotated cubes, so the weighted series is summable.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_responseJ_le_of_ae_bounds {Q : Set (Vec d)} {a : CoeffField d}
    {lam M : ℝ} (hlam : 0 < lam) (hvol : 0 < (volume Q).toReal)
    (h : ∀ᵐ x ∂volume.restrict Q,
      (∀ v, lam * vecNormSq v ≤ vecDot v (matVecMul (a x) v)) ∧
        ∀ p v, |vecDot p (matVecMul (a x) v)| ≤ vecNorm p * M * vecNorm v)
    (p q : Vec d) :
    ResponseJ Q p q a ≤ (vecNorm p * M + vecNorm q) ^ 2 / (2 * lam) := by
  let C := (vecNorm p * M + vecNorm q) ^ 2 / (2 * lam)
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (by positivity)
  refine Real.sSup_le ?_ hC
  rintro _ ⟨u, rfl⟩
  let f := scalarResponseIntegrand Q a p q u
  have hf : ∀ᵐ x ∂volume.restrict Q, f x ≤ C := by
    filter_upwards [h] with x hx
    let v := u.toH1.grad x
    have hlin := (neg_le_abs _).trans (hx.2 p v)
    have hq := (le_abs_self _).trans (abs_vecDot_le_vecNorm_mul_vecNorm q v)
    have he := hx.1 v
    rw [← vecDot_matVecMul_symmPart, ← vecNorm_sq_eq_vecNormSq] at he
    change -(1 / 2 * vecDot v (matVecMul (symmPart (a x)) v)) -
      vecDot p (matVecMul (a x) v) + vecDot q v ≤ C
    have hy : (vecNorm p * M + vecNorm q) * vecNorm v - lam / 2 * vecNorm v ^ 2 ≤ C := by
      dsimp only [C]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (lam * vecNorm v - (vecNorm p * M + vecNorm q))]
    linarith only [hlin, hq, he, hy]
  by_cases hi : Integrable f (volume.restrict Q)
  · let : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.2 (fun ht ↦ by simp [ht] at hvol)
    have hI := integral_mono_ae hi (integrable_const C) hf
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, measureReal_def] at hI
    exact (inv_mul_le_iff₀ hvol).2 (hI.trans_eq (by ring))
  · change (volume Q).toReal⁻¹ * ∫ x in Q, f x ≤ C
    rw [integral_undef hi, mul_zero]
    exact hC

/-- Uniform ellipticity on the ambient domain guarantees summability for
every weighted family of contained cubes. -/
theorem perturb_familyError_summable {U : Set (Vec d)} {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ} (hA : IsWeightedFamily A w)
    (hsub : ∀ k, ∀ Q ∈ A k, Q ⊆ U) {σ : ℝ} (_hσ : 0 < σ) :
    Summable fun k ↦ w k * sSup ((fun Q ↦ coarseJ Q a σ) '' A k) := by
  obtain ⟨hm, lam, hlam, hco⟩ := ha
  let B (i j : Fin d) := (eLpNorm (fun x ↦ a x i j) ∞ (volume.restrict U)).toReal
  let M := ∑ i, ∑ j, B i j
  have hentry (i j : Fin d) : ∀ᵐ x ∂volume.restrict U, |a x i j| ≤ B i j := by
    dsimp only [B]
    rw [eLpNorm_exponent_top (hm i j).aestronglyMeasurable]
    have hfin : eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U) ≠ ∞ := by
      rw [← eLpNorm_exponent_top (hm i j).aestronglyMeasurable]
      exact (hm i j).eLpNorm_ne_top
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U)] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  have hb : ∀ᵐ x ∂volume.restrict U, ∀ p v, |vecDot p (matVecMul (a x) v)| ≤
      vecNorm p * M * vecNorm v := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hentry i j] with x hx
    have hN : matrixOperatorNorm (a x) ≤ M :=
      (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans ((matrixFrobeniusNorm_le_sum_abs_entries _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hx i j))
    intro p v
    refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right hN (vecNorm_nonneg _))) (vecNorm_nonneg _)
  let C := ((Real.sqrt σ)⁻¹ * M + Real.sqrt σ) ^ 2 / (2 * lam)
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (by positivity)
  have hj (k : ℤ) (Q : Set (Vec d)) (hQ : Q ∈ A k) : coarseJ Q a σ ≤ C := by
    obtain ⟨R, hR, x, rfl⟩ := hA.2.2.1 k Q hQ
    have hvol : 0 < (volume (rotCube R x k)).toReal := by rw [volume_toReal_rotCube hR]; positivity
    have h := ae_restrict_of_ae_restrict_of_subset (hsub k _ hQ) (hco.and hb)
    have h' : ∀ᵐ y ∂volume.restrict (rotCube R x k),
        (∀ v, lam * vecNormSq v ≤ vecDot v (matVecMul (adjointCoeffField a y) v)) ∧
          ∀ p v, |vecDot p (matVecMul (adjointCoeffField a y) v)| ≤ vecNorm p * M * vecNorm v := by
      filter_upwards [h] with y hy
      change _ ∧ ∀ p v, |vecDot p (matVecMul (matTranspose (a y)) v)| ≤ vecNorm p * M * vecNorm v
      constructor
      · intro v
        change lam * vecNormSq v ≤ vecDot v (matVecMul (matTranspose (a y)) v)
        rw [vecDot_matVecMul_transpose, vecDot_comm]
        exact hy.1 v
      · intro p v
        rw [vecDot_matVecMul_transpose, vecDot_comm]
        exact (hy.2 v p).trans_eq (by ring)
    refine Real.sSup_le ?_ hC
    rintro _ ⟨e, he, rfl⟩
    have heq : ∀ c : ℝ, 0 ≤ c → vecNorm (c • e) = c := by
      intro c hc
      have hsquare := vecNorm_sq_eq_vecNormSq (c • e)
      rw [vecNormSq_smul, ← vecNorm_sq_eq_vecNormSq, he, one_pow, mul_one] at hsquare
      exact (sq_eq_sq₀ (vecNorm_nonneg _) hc).1 hsquare
    have hp := heq (Real.sqrt σ)⁻¹ (inv_nonneg.2 (Real.sqrt_nonneg _))
    have hq := heq (Real.sqrt σ) (Real.sqrt_nonneg _)
    apply max_le
    · exact (perturb_responseJ_le_of_ae_bounds hlam hvol h _ _).trans_eq (by rw [hp, hq])
    · exact (perturb_responseJ_le_of_ae_bounds hlam hvol h' _ _).trans_eq (by rw [hp, hq])
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hA.2.2.2.1 k)
    (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q a σ)) (fun k ↦ ?_)
    (hA.2.2.2.2.mul_right C)
  exact mul_le_mul_of_nonneg_left (Real.sSup_le (by rintro _ ⟨Q, hQ, rfl⟩; exact hj k Q hQ) hC)
    (hA.2.2.2.1 k)

end AnomalousScaling
