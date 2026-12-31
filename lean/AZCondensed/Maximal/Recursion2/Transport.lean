module

public import AZCondensed.Model.Series.Dirichlet
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import AZCondensed.Model.Solution.Poincare
import AZCondensed.Prelim.DirichletMap.Boundary
import AZCondensed.Prelim.Dirichlet.LiftStability

/-! Transport of fixed Sobolev trace and forcing on a bounded open set. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Section4.Support
open scoped ENNReal Topology Matrix.Norms.Elementwise RealInnerProductSpace

namespace AZCondensed.Maximal

variable {d : ℕ} {U : Set (Vec d)}

theorem exists_zeroTrace_forced_solution [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (g : VectorL2 U) :
    ∃ w : H10Function U,
      w.toH1Function.toScalarL2 = ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha 0 g) ∧
      IsDivFormWeakSolutionOn a U w.toH1Function g := by
  let z := solutionZeroTrace U hU a ha 0 g
  obtain ⟨w, hw, hwg⟩ := Model.exists_h10Function_of_isOpen hU.1 z
  have hgrad (v : H10Function U) :
      hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2
        =ᵐ[volume.restrict U] v.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  refine ⟨w, hw, fun φ ↦ ?_⟩
  have he := (eq_solution_iff U hU a ha 0 g z).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function, ← hwg] at he
  refine (integral_congr_ae ?_).trans (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hgrad w, hgrad φ] with x hx hy
    rw [zero_add, hx, hy]
  · filter_upwards [hgrad φ] with x hx
    rw [hx]

private theorem exists_coefficient_correction [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a b : CoeffField d}
    (ha : IsUniformlyElliptic U a) (hb : IsUniformlyElliptic U b)
    {u : H1Function U} {g : VectorL2 U} (hu : IsDivFormWeakSolutionOn a U u g) :
    ∃ w : H10Function U, IsDivFormWeakSolutionOn b U (u + w.toH1Function) g := by
  let A (x : Vec d) := matVecMul (a x) (u.grad x)
  let B (x : Vec d) := matVecMul (b x) (u.grad x)
  have hA : MemVectorL2 U A := DirichletMap.memVectorL2_coeff_mul ha u.grad_memVectorL2
  have hB : MemVectorL2 U B := DirichletMap.memVectorL2_coeff_mul hb u.grad_memVectorL2
  let F : VectorL2 U := (hB.sub hA).toLp (B - A)
  obtain ⟨w, _, hw⟩ := exists_zeroTrace_forced_solution hU hb F
  refine ⟨w, fun φ ↦ ?_⟩
  have hW := DirichletMap.memVectorL2_coeff_mul hb w.toH1Function.grad_memVectorL2
  have hφ := φ.toH1Function.grad_memVectorL2
  have heF : (fun x ↦ vecDot (F x) (φ.toH1Function.grad x)) =ᵐ[volume.restrict U]
      fun x ↦ vecDot (B x) (φ.toH1Function.grad x) - vecDot (A x) (φ.toH1Function.grad x) := by
    filter_upwards [(hB.sub hA).coeFn_toLp] with x hx
    change F x = _ at hx
    rw [hx, Pi.sub_apply]
    exact sub_dotProduct _ _ _
  have hwφ := hw φ
  rw [integral_congr_ae heF, integral_sub
    (integrableOn_vecDot_of_memVectorL2 hB hφ)
    (integrableOn_vecDot_of_memVectorL2 hA hφ)] at hwφ
  simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hB hφ)
    (integrableOn_vecDot_of_memVectorL2 hW hφ), hwφ]
  convert hu φ using 1
  abel

/-- Solutions with prescribed Sobolev trace and fixed forcing can be transported
along a sequence of coefficients in one elliptic stratum, with convergence in H¹. -/
theorem exists_tendsto_transported_pair [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U) (hne : U.Nonempty)
    {J : ℝ} (hJ : 1 ≤ J) {a : Lp (Mat d) 2 (volumeMeasureOn U)}
    {b : ℕ → Lp (Mat d) 2 (volumeMeasureOn U)}
    (ha : IsUniformlyElliptic U a) (hb : ∀ k, IsUniformlyElliptic U (b k))
    (haJ : a ∈ Model.dirichletStratum U J)
    (hbJ : ∀ k, b k ∈ Model.dirichletStratum U J)
    (hab : Tendsto b atTop (𝓝 a)) {u : H1Function U} {g : VectorL2 U}
    (hu : IsDivFormWeakSolutionOn a U u g) :
    ∃ v : ℕ → H1Function U,
      (∀ k, IsDivFormWeakSolutionOn (b k) U (v k) g) ∧
      Tendsto (fun k ↦ (v k).toScalarL2) atTop (𝓝 u.toScalarL2) ∧
      Tendsto (fun k ↦ (v k).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) := by
  choose w hw using fun k ↦ exists_coefficient_correction hU ha (hb k) hu
  let v (k : ℕ) := u + (w k).toH1Function
  have hg : MemVectorL2 U (fun x ↦ g x) := Lp.memLp g
  have hw' (k : ℕ) : (w k).toH1Function = v k - u - 0 := by
    dsimp [v]
    abel
  have hcoeff : Tendsto (fun k ↦ eLpNorm (fun x ↦ b k x - a x) 2 (volumeMeasureOn U))
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hab
  have hzero : Tendsto (fun _ : ℕ ↦ ‖(0 : H1Function U).toScalarL2‖ +
      ‖(0 : H1Function U).gradToHilbertVectorL2‖) atTop (𝓝 0) := by
    simpa only [H1Function.toScalarL2_zero, H1Function.gradToHilbertVectorL2_zero, norm_zero,
      add_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  change ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a x)‖ ≤ J ∧
    ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ) at haJ
  change ∀ k, ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (b k x)‖ ≤ J ∧
    ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (b k x) ζ) at hbJ
  have ht := ((Prelim.dirichlet_lift_stability hJ a (fun k ↦ (b k : CoeffField d)) ha hb
    (haJ.mono fun _ h ↦ h.1) (fun k ↦ (hbJ k).mono fun _ h ↦ h.1)
    (haJ.mono fun _ h ↦ h.2) (fun k ↦ (hbJ k).mono fun _ h ↦ h.2)
    u v (fun _ ↦ 0) w g (fun _ ↦ g) hg (fun _ ↦ hg) hu hw hw').2
      hcoeff tendsto_const_nhds hzero).2
  have hav (k : ℕ) :
      Real.sqrt (volumeAverage U (fun x ↦ vecNormSq ((w k).toH1Function.grad x))) =
        Real.sqrt (volume U).toReal⁻¹ * ‖(w k).toH1Function.gradToHilbertVectorL2‖ := by
    let h := (w k).toH1Function.grad_memVectorL2
    have he := inner_toHilbertVectorL2OfVecField_eq_integral h h
    rw [real_inner_self_eq_norm_sq] at he
    unfold volumeAverage vecNormSq
    rw [← he, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hc : 0 < Real.sqrt (volume U).toReal⁻¹ :=
    Real.sqrt_pos.2 (inv_pos.2 (ENNReal.toReal_pos (hU.1.measure_pos volume hne).ne'
      hU.2.measure_lt_top.ne))
  simp_rw [hav] at ht
  have hgrad : Tendsto (fun k ↦ ‖(w k).toH1Function.gradToHilbertVectorL2‖) atTop (𝓝 0) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_zero] using ht.const_mul (Real.sqrt (volume U).toReal⁻¹)⁻¹
  obtain ⟨C, _, hP⟩ := Model.exists_poincare_zeroTraceSobolev hU.1 hU.2
  have hval : Tendsto (fun k ↦ ‖(w k).toH1Function.toScalarL2‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ C * ‖(w k).toH1Function.gradToHilbertVectorL2‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · simpa only [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function]
        using hP (ZeroTraceSobolev.ofH10Function (w k))
    · simpa only [mul_zero] using hgrad.const_mul C
  refine ⟨v, hw, ?_, ?_⟩
  · simp only [v, H1Function.toScalarL2_add]
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.2 hval)
  · simp only [v, H1Function.gradToHilbertVectorL2_add]
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.2 hgrad)

end AZCondensed.Maximal
