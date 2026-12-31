module

public import SpontaneousStochasticity.Cellpair.H1Projection
import SpontaneousStochasticity.Cellpair.ProjectionPairing

/-! # The unnormalized pairing and projection error of two test fields -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization MeasureTheory
open Cellpair

/-- The unnormalized Euclidean `L²` norm of two vector fields. -/
@[expose] noncomputable def currentPairL2Norm {d : ℕ} (U : Set (Vec d))
    (F G : Vec d → Vec d) : ℝ :=
  Real.sqrt (∫ x in U, ‖HilbertBlockVec.ofBlockVec (F x, G x)‖ ^ 2)

/-- The squared unnormalized Frobenius gradient norm of two vector fields
given componentwise in `H¹`. -/
@[expose] noncomputable def currentTestGradientSq {d : ℕ} {U : Set (Vec d)}
    (V W : Fin d → H1Function U) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, ∫ x in U, ((V i).grad x j) ^ 2) +
    ∑ i : Fin d, ∑ j : Fin d, ∫ x in U, ((W i).grad x j) ^ 2

private theorem abs_pairSum_le {a b c e : ℝ} :
    a * c + b * e ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + e ^ 2) := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (a * e - b * c)]

private theorem integral_norm_pair_sq {d : ℕ} {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemVectorL2 U F) (hG : MemVectorL2 U G) :
    (∫ x in U, ‖HilbertBlockVec.ofBlockVec (F x, G x)‖ ^ 2) =
      ‖toHilbertVectorL2OfVecField hF‖ ^ 2 + ‖toHilbertVectorL2OfVecField hG‖ ^ 2 := by
  rw [cellpair_vector_L2_sq_eq hF, cellpair_vector_L2_sq_eq hG]
  have h (x : Vec d) : ‖HilbertBlockVec.ofBlockVec (F x, G x)‖ ^ 2 =
      ‖HilbertVec.ofVec (F x)‖ ^ 2 + ‖HilbertVec.ofVec (G x)‖ ^ 2 := by
    rw [HilbertBlockVec.norm_sq_eq_components, HilbertBlockVec.potential_ofBlockVec,
      HilbertBlockVec.flux_ofBlockVec]
  simp_rw [h]
  exact integral_add
    ((HilbertVec.ofVecL d).comp_memLp' hF |>.integrable_norm_pow (by norm_num))
    ((HilbertVec.ofVecL d).comp_memLp' hG |>.integrable_norm_pow (by norm_num))

/-- The Cauchy–Schwarz estimate for the split current pairing has constant one. -/
theorem abs_integral_cellprob_pair_le {d : ℕ} {U : Set (Vec d)} {F G V W : Vec d → Vec d}
    (hF : MemVectorL2 U F) (hG : MemVectorL2 U G)
    (hV : MemVectorL2 U V) (hW : MemVectorL2 U W) :
    |(∫ x in U, vecDot (F x) (V x)) + ∫ x in U, vecDot (G x) (W x)| ≤
      currentPairL2Norm U F G * currentPairL2Norm U V W := by
  rw [currentPairL2Norm, currentPairL2Norm, integral_norm_pair_sq hF hG, integral_norm_pair_sq hV hW]
  exact (abs_add_le ..).trans ((add_le_add (abs_integral_cellpair_vecDot_le hF hV)
    (abs_integral_cellpair_vecDot_le hG hW)).trans
      abs_pairSum_le)

/-- The Poincaré residual estimate for the two test fields with the same
dimension constant as for one. -/
theorem currentPairL2Norm_projection_error_le {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ)
    (V W : Fin d → H1Function (openCubeSet Q)) :
    let F (x : Vec d) (i : Fin d) := (V i).toFun x
    let G (x : Vec d) (i : Fin d) := (W i).toFun x
    let r := cubeScaleFactor Q / (3 : ℝ) ^ n
    currentPairL2Norm (openCubeSet Q)
      (fun x => F x - cubeProjectionVec Q n F x) (fun x => G x - cubeProjectionVec Q n G x) ≤
      Real.sqrt (d : ℝ) * (r / Real.pi) * Real.sqrt (currentTestGradientSq V W) := by
  intro F G r
  have hF : MemVectorL2 (openCubeSet Q) F := MemLp.of_eval (fun i => (V i).memL2)
  have hG : MemVectorL2 (openCubeSet Q) G := MemLp.of_eval (fun i => (W i).memL2)
  have h₁ := hF.sub (memVectorL2_cellpair_projection Q n F)
  have h₂ := hG.sub (memVectorL2_cellpair_projection Q n G)
  have H := add_le_add (integral_cellpair_projection_error_sq_le Q n V)
    (integral_cellpair_projection_error_sq_le Q n W)
  dsimp only at H
  rw [← mul_add] at H
  have hr : 0 ≤ r := by dsimp [r, cubeScaleFactor]; positivity
  have hs : Real.sqrt ((d : ℝ) * (r / Real.pi) ^ 2) =
      Real.sqrt (d : ℝ) * (r / Real.pi) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (div_nonneg hr Real.pi_pos.le)]
  change currentPairL2Norm (openCubeSet Q) (F - cubeProjectionVec Q n F)
    (G - cubeProjectionVec Q n G) ≤ _
  rw [currentPairL2Norm, integral_norm_pair_sq h₁ h₂,
    cellpair_vector_L2_sq_eq h₁, cellpair_vector_L2_sq_eq h₂, ← hs,
    ← Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) * (r / Real.pi) ^ 2)]
  exact Real.sqrt_le_sqrt H

end SpontaneousStochasticity.Cellprob
