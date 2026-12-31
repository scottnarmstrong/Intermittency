module

public import AnomalousScaling.Frozen.Defs.IsWeakSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Shifting the field by a multiple of the identity in a weak Dirichlet equation

If `b = a + c I` and `w` solves the weak problem for `b` with forcing `g`, then `w` solves the weak
problem for `a` with forcing `g + c (ξ + ∇w)`. This is the algebra behind
`L_t - L_{t'} = -(t - t') Δ` in the Step 1 of 07:71. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form

namespace IntermittentField

variable {d : ℕ} {U : Set (Vec d)}

private theorem ivderiv_memLp_coord (f : VectorL2 U) (i : Fin d) :
    MemLp (fun x ↦ f x i) 2 (volumeMeasureOn U) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' (Lp.memLp f)

private theorem ivderiv_integrable_dot [IsFiniteMeasure (volumeMeasureOn U)] (f h : VectorL2 U) :
    Integrable (fun x ↦ vecDot (f x) (h x)) (volumeMeasureOn U) :=
  integrable_finsetSum _ fun i _ ↦
    (ivderiv_memLp_coord f i).integrable_mul (ivderiv_memLp_coord h i)

private theorem ivderiv_integrable_flux [IsFiniteMeasure (volumeMeasureOn U)] {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) (f h : VectorL2 U) :
    Integrable (fun x ↦ vecDot (matVecMul (a x) (f x)) (h x)) (volumeMeasureOn U) :=
  integrable_finsetSum _ fun i _ ↦ by
    have hj (j : Fin d) : MemLp (fun x ↦ a x i j * f x j) 2 (volumeMeasureOn U) :=
      (ha i j).fun_mul (ivderiv_memLp_coord f j)
    exact (memLp_finsetSum _ fun j _ ↦ hj j).integrable_mul (ivderiv_memLp_coord h i)

private theorem ivderiv_vecDot_add_smul (u y z : Vec d) (c : ℝ) :
    vecDot (u + c • y) z = vecDot u z + c * vecDot y z := by
  simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

private theorem ivderiv_matVecMul_add_smul (A : Mat d) (c : ℝ) (y : Vec d) :
    matVecMul (A + c • (1 : Mat d)) y = matVecMul A y + c • y := by
  ext i
  simp [matVecMul, mul_add, Finset.sum_add_distrib, Matrix.one_apply, mul_comm]

/-- The shift of the field by `c I`: if `b = a + c I` and `w` solves the weak problem for `b` with
forcing `g`, then `w` solves the weak problem for `a` with forcing `g + c (ξ + ∇w)`. -/
theorem ivderiv_shift [IsFiniteMeasure (volumeMeasureOn U)] {a b : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) (c : ℝ)
    (hab : ∀ x, b x = a x + c • (1 : Mat d)) {ξ : Vec d} {g : VectorL2 U}
    {w : ZeroTraceSobolev U} (hw : IsWeakSolution U b ξ g w) :
    IsWeakSolution U a ξ (g + c • hilbertVectorL2ToVectorL2
      (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient w)) w := by
  intro φ
  set H : VectorL2 U := hilbertVectorL2ToVectorL2
    (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient w) with hHdef
  set Gφ := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) with hGφ
  have hH : ∀ᵐ x ∂volumeMeasureOn U,
      H x = ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2
        (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ) + ZeroTraceSobolev.gradient w),
      Lp.coeFn_add (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ))
        (ZeroTraceSobolev.gradient w),
      Lp.coeFn_const (p := 2) (μ := volumeMeasureOn U) (HilbertVec.ofVec ξ),
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    rfl
  have hA := ivderiv_integrable_flux ha H Gφ
  have hB := ivderiv_integrable_dot H Gφ
  have e1 : (∫ x in U, vecDot (matVecMul (a x)
      (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)) (Gφ x)) =
      ∫ x in U, vecDot (matVecMul (a x) (H x)) (Gφ x) :=
    integral_congr_ae (by filter_upwards [hH] with x hx; rw [hx])
  have e2 : (∫ x in U, vecDot (matVecMul (b x)
      (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x)) (Gφ x)) =
      (∫ x in U, vecDot (matVecMul (a x) (H x)) (Gφ x)) + c * ∫ x in U, vecDot (H x) (Gφ x) := by
    rw [← integral_const_mul, ← integral_add hA (hB.const_mul c)]
    exact integral_congr_ae (by
      filter_upwards [hH] with x hx
      rw [← hx, hab, ivderiv_matVecMul_add_smul, ivderiv_vecDot_add_smul])
  have e3 : (∫ x in U, vecDot ((g + c • H) x) (Gφ x)) =
      (∫ x in U, vecDot (g x) (Gφ x)) + c * ∫ x in U, vecDot (H x) (Gφ x) := by
    rw [← integral_const_mul, ← integral_add (ivderiv_integrable_dot g Gφ) (hB.const_mul c)]
    exact integral_congr_ae (by
      filter_upwards [Lp.coeFn_add g (c • H), Lp.coeFn_smul c H] with x h1 h2
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, ivderiv_vecDot_add_smul])
  have := hw φ
  rw [e2] at this
  rw [e1, e3]
  linarith only [this]

end IntermittentField
