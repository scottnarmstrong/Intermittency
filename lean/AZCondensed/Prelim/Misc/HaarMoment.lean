module

public import AZCondensed.Frozen.Defs.kappa
public import AZCondensed.Frozen.Defs.haarO
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Prelim.Haar.SphereLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Haar projected moment

Adapted from `AnomalousScaling/Prelim/Shared/OrthogonalHaar.lean`.
The orbit law already proved in `SphereLaw` gives the scaling in either vector.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Matrix
open scoped ENNReal

namespace AZCondensed.Misc

variable {d : ℕ}

/-- Equation (3.30).
The Haar projected moment factors as the spherical first-coordinate moment times both
vector lengths to the power `p`, and the spherical moment is in `(0,1]`. -/
theorem integral_haarO_projected_moment (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (ξ ξ' : Vec d) :
    Integrable (fun R : Matrix.orthogonalGroup (Fin d) ℝ =>
      |vecDot (matVecMul R.1 ξ') ξ| ^ p) (haarO d) ∧
    (∫ R, |vecDot (matVecMul R.1 ξ') ξ| ^ p ∂haarO d) =
      kappa d p * vecNorm ξ' ^ p * vecNorm ξ ^ p ∧
    0 < kappa d p ∧ kappa d p ≤ 1 ∧
    (∫ R, |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p ∂haarO d) =
      kappa d p := by
  let : NeZero d := ⟨by omega⟩
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Matrix.orthogonalGroup (Fin d) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let := isProbabilityMeasure_haarO (d := d)
  let : (haarO d).IsMulLeftInvariant := by unfold haarO; infer_instance
  have hp0 : 0 ≤ p := by linarith
  let I (x y : Vec d) : ℝ :=
    ∫ R : Matrix.orthogonalGroup (Fin d) ℝ, |(R.1 *ᵥ x) ⬝ᵥ y| ^ p ∂haarO d
  have horth (R : Matrix.orthogonalGroup (Fin d) ℝ) (x y : Vec d) :
      (R.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2, one_mulVec]
  have hleft (x y : Vec d) (S : Matrix.orthogonalGroup (Fin d) ℝ) :
      I x (S.1 *ᵥ y) = I x y := by
    dsimp only [I]
    rw [← integral_mul_left_eq_self (μ := haarO d)
      (fun R => |(R.1 *ᵥ x) ⬝ᵥ (S.1 *ᵥ y)| ^ p) S]
    simp only [Submonoid.coe_mul, ← mulVec_mulVec, horth]
  have hsymm (x y : Vec d) : I x y = I y x := by
    have hc : Continuous (fun z : Matrix.orthogonalGroup (Fin d) ℝ ×
        Matrix.orthogonalGroup (Fin d) ℝ => |(z.2.1 *ᵥ x) ⬝ᵥ (z.1.1 *ᵥ y)| ^ p) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
    calc
      I x y = ∫ S : Matrix.orthogonalGroup (Fin d) ℝ, I x (S.1 *ᵥ y) ∂haarO d := by
        simp [hleft]
      _ = ∫ R : Matrix.orthogonalGroup (Fin d) ℝ,
          ∫ S : Matrix.orthogonalGroup (Fin d) ℝ,
            |(R.1 *ᵥ x) ⬝ᵥ (S.1 *ᵥ y)| ^ p ∂haarO d ∂haarO d :=
        integral_integral_swap (hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      _ = I y x := by
        simp only [dotProduct_comm (_ *ᵥ x)]
        change (∫ R : Matrix.orthogonalGroup (Fin d) ℝ, I y (R.1 *ᵥ x) ∂haarO d) = I y x
        simp [hleft]
  let e := firstCoordVec d
  have he : vecNorm e = 1 := by
    have h : e = Pi.single (0 : Fin d) 1 := by
      funext i
      simp only [e, firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    rw [vecNorm, h, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hscale (x y : Vec d) : I x y = vecNorm x ^ p * I e y := by
    let τ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let σ := (τ Set.univ)⁻¹ • τ
    let f : Vec d → ℝ := fun w => |w ⬝ᵥ y| ^ p
    have hf : Continuous f := Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
    have horbit (v : Vec d) : I v y =
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (vecNorm v • θ.1.ofLp) ∂σ := by
      calc
        I v y = ∫ w, f w ∂(haarO d).map (fun R => R.1 *ᵥ v) :=
          (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
        _ = _ := by
          rw [map_haarO_eq_sphere hd, integral_map (by fun_prop) hf.aestronglyMeasurable]
    rw [horbit x, horbit e, he]
    simp only [f, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_nonneg (vecNorm_nonneg x),
      Real.mul_rpow (vecNorm_nonneg x) (abs_nonneg _), integral_const_mul, one_smul]
  have hc : Continuous (fun R : Matrix.orthogonalGroup (Fin d) ℝ =>
      |(R.1 *ᵥ ξ') ⬝ᵥ ξ| ^ p) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_,
    (kappa_pos_le_one hd hp).1, (kappa_pos_le_one hd hp).2, integral_haarO_firstCoord_eq_kappa hd hp⟩
  change I ξ' ξ = _
  calc
    I ξ' ξ = vecNorm ξ' ^ p * I e ξ := hscale ξ' ξ
    _ = vecNorm ξ' ^ p * I ξ e := by rw [hsymm e ξ]
    _ = vecNorm ξ' ^ p * (vecNorm ξ ^ p * I e e) := by rw [hscale ξ e]
    _ = _ := by
      rw [show I e e = kappa d p from integral_haarO_firstCoord_eq_kappa hd hp]
      ring

end AZCondensed.Misc
