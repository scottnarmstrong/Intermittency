module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Haar identity on `O(d)`

AZ, §5 (before the proof of Lemma 3.4): `∫ |v · Rᵗe|^p dR = κ_{d,p} |v|^p` for every `v` and every
unit vector `e`. It is stated for any left-invariant probability measure on `O(d)`, with
`κ_{d,p} = ∫ |Rf · f|^p dR` for an arbitrary unit vector `f`; AZ takes `f = e₁` in (1.4).

Right invariance of the measure is not used: Fubini's theorem exchanges the two vectors.
The `σ`-algebra on `O(d)` is any one for which `O(d)` is a Borel space.
-/

public section

namespace AnomalousScaling.Fresh

open Homogenization Homogenization.Book.Ch02 Matrix MeasureTheory

variable {d : ℕ}

/-- **The Haar identity.** -/
theorem integral_abs_vecDot_orthogonalGroup_rpow
    [MeasurableSpace (Matrix.orthogonalGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin d) ℝ)]
    (μ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {p : ℝ} (hp : 0 ≤ p) (v : Vec d) {e f : Vec d} (he : vecNorm e = 1)
    (hf : vecNorm f = 1) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin d) ℝ =>
        |vecDot v (matVecMul (matTranspose R.1) e)| ^ p) μ ∧
      ∫ R, |vecDot v (matVecMul (matTranspose R.1) e)| ^ p ∂μ =
        (∫ R, |vecDot (matVecMul R.1 f) f| ^ p ∂μ) * vecNorm v ^ p := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin d) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hsq : ∀ x : Vec d, vecNorm x ^ 2 = x ⬝ᵥ x := fun x => by
    rw [vecNorm, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq (x i)
  have hunit : ∀ x : Vec d, vecNorm x = 1 → x ⬝ᵥ x = 1 := fun x hx => by
    rw [← hsq, hx, one_pow]
  have horth : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (y z : Vec d),
      (R.1 *ᵥ y) ⬝ᵥ (R.1 *ᵥ z) = y ⬝ᵥ z := fun R y z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2, one_mulVec]
  have hflip : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      vecDot v (matVecMul (matTranspose R.1) e) = e ⬝ᵥ (R.1 *ᵥ v) := fun R => by
    change v ⬝ᵥ (R.1ᵀ *ᵥ e) = e ⬝ᵥ (R.1 *ᵥ v)
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  -- the integrals `g x y = ∫ |x · Ry|^p dR`
  set g : Vec d → Vec d → ℝ := fun x y =>
    ∫ R : Matrix.orthogonalGroup (Fin d) ℝ, |x ⬝ᵥ (R.1 *ᵥ y)| ^ p ∂μ with hg
  have hbound : ∀ x y : Vec d, ‖|x ⬝ᵥ y| ^ p‖ ≤ Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ^ p := by
    intro x y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) (Real.abs_le_sqrt ?_) hp
    simpa only [vecDot, vecNormSq, dotProduct] using sq_vecDot_le_vecNormSq_mul_vecNormSq x y
  have hint : ∀ x y : Vec d, Integrable
      (fun R : Matrix.orthogonalGroup (Fin d) ℝ => |x ⬝ᵥ (R.1 *ᵥ y)| ^ p) μ := by
    intro x y
    refine Integrable.of_bound ?_ (Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ^ p)
      (.of_forall fun R => by simpa only [horth] using hbound x (R.1 *ᵥ y))
    exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp).aestronglyMeasurable
  -- left invariance moves the first vector over its sphere
  have hleft : ∀ x z y : Vec d, x ⬝ᵥ x = z ⬝ᵥ z → g x y = g z y := by
    intro x z y h
    obtain ⟨S, hS⟩ := exists_orthogonalGroup_mulVec_eq x z h
    change _ = ∫ R : Matrix.orthogonalGroup (Fin d) ℝ, |z ⬝ᵥ (R.1 *ᵥ y)| ^ p ∂μ
    rw [← integral_mul_left_eq_self (μ := μ) _ S]
    simp only [Submonoid.coe_mul, ← mulVec_mulVec, ← hS, horth, hg]
  -- Fubini exchanges the two vectors
  have hswap : ∀ x y : Vec d, x ⬝ᵥ x = 1 → g x y = g y x := by
    intro x y hx
    have hprod : Integrable (Function.uncurry fun S R : Matrix.orthogonalGroup (Fin d) ℝ =>
        |(S.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ y)| ^ p) (μ.prod μ) := by
      refine Integrable.of_bound ?_ (Real.sqrt (1 * (y ⬝ᵥ y)) ^ p) (.of_forall fun z => by
        have := hbound (z.1.1 *ᵥ x) (z.2.1 *ᵥ y)
        rwa [horth, horth, hx] at this)
      exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp).aestronglyMeasurable
    calc g x y = ∫ S : Matrix.orthogonalGroup (Fin d) ℝ, g (S.1 *ᵥ x) y ∂μ := by
          have : ∀ S : Matrix.orthogonalGroup (Fin d) ℝ, g (S.1 *ᵥ x) y = g x y :=
            fun S => hleft _ _ _ (horth S x x)
          simp [this]
      _ = ∫ R : Matrix.orthogonalGroup (Fin d) ℝ, ∫ S : Matrix.orthogonalGroup (Fin d) ℝ,
            |(S.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ y)| ^ p ∂μ ∂μ := integral_integral_swap hprod
      _ = ∫ _ : Matrix.orthogonalGroup (Fin d) ℝ, g y x ∂μ := by
          refine integral_congr_ae (.of_forall fun R => ?_)
          change ∫ S : Matrix.orthogonalGroup (Fin d) ℝ, |(S.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ y)| ^ p ∂μ = _
          rw [← integral_mul_left_eq_self (μ := μ) _ R]
          simp only [Submonoid.coe_mul, ← mulVec_mulVec, horth, dotProduct_comm _ y, hg]
      _ = g y x := by simp
  -- `v` is its length times a unit vector
  obtain ⟨x, hx, hvx⟩ : ∃ x : Vec d, x ⬝ᵥ x = 1 ∧ v = vecNorm v • x := by
    rcases eq_or_ne (vecNorm v) 0 with h0 | h0
    · refine ⟨f, hunit f hf, ?_⟩
      have : v ⬝ᵥ v = 0 := by rw [← hsq, h0, zero_pow two_ne_zero]
      rw [h0, zero_smul]
      exact dotProduct_self_eq_zero.1 this
    · refine ⟨(vecNorm v)⁻¹ • v, ?_, (smul_inv_smul₀ h0 v).symm⟩
      rw [smul_dotProduct, dotProduct_smul, ← hsq, smul_eq_mul, smul_eq_mul]
      field_simp
  have hscale : g v e = vecNorm v ^ p * g x e := by
    have hn : 0 ≤ vecNorm v := norm_nonneg _
    have hv : ∀ w : Vec d, v ⬝ᵥ w = vecNorm v * (x ⬝ᵥ w) := fun w => by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hvx]
    simp only [hg, hv (_ *ᵥ e), abs_mul, abs_of_nonneg hn, Real.mul_rpow hn (abs_nonneg _),
      integral_const_mul]
  have he' := hunit e he
  have hf' := hunit f hf
  have hκ : (∫ R : Matrix.orthogonalGroup (Fin d) ℝ, |vecDot (matVecMul R.1 f) f| ^ p ∂μ)
      = g f f := by
    refine integral_congr_ae (.of_forall fun R => ?_)
    change |(R.1 *ᵥ f) ⬝ᵥ f| ^ p = |f ⬝ᵥ (R.1 *ᵥ f)| ^ p
    rw [dotProduct_comm]
  simp only [hflip]
  refine ⟨hint e v, ?_⟩
  change g e v = _
  rw [hκ, hswap e v he', hscale, hleft x f e (hx.trans hf'.symm), hswap f e hf',
    hleft e f f (he'.trans hf'.symm), mul_comm]

end AnomalousScaling.Fresh
