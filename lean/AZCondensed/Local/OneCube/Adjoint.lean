module

public import AZCondensed.Prelim.DirichletMap.Boundary
public import AZCondensed.Prelim.Cubes.Geometry
public import AZCondensed.Frozen.Defs.solutionGrad
public import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.Ambient.BlockMatrix
import AZCondensed.Frozen.eq_solution_iff
import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.PDE.DirichletRHS
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # Primal and adjoint harmonic replacements and their weak tests -/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open AZCondensed.DirichletMap AZCondensed.Prelim

namespace AZCondensed.Local.OneCube

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d}

theorem isUniformlyElliptic_transpose (ha : IsUniformlyElliptic U a) :
    IsUniformlyElliptic U (fun x ↦ matTranspose (a x)) := by
  refine ⟨fun i j ↦ ha.1 j i, ?_⟩
  obtain ⟨lam, hlam, h⟩ := ha.2
  refine ⟨lam, hlam, ?_⟩
  filter_upwards [h] with x hx p
  rw [vecDot_matVecMul_transpose, vecDot_comm]
  exact hx p

private theorem identity_elliptic (U : Set (Vec d)) [IsFiniteMeasure (volume.restrict U)] :
    IsUniformlyElliptic U (fun _ ↦ (1 : Mat d)) := by
  refine ⟨fun i j ↦ memLp_const _, 1, one_pos, ?_⟩
  exact Filter.Eventually.of_forall fun x p ↦ by
    rw [one_mul, show matVecMul (1 : Mat d) p = p from Matrix.one_mulVec p]
    rfl

private theorem energy_integral (a : CoeffField d) {ν : ℝ}
    (hs : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d))
    (v : H1Function U) :
    (∫ x in U, vecDot (matVecMul (a x) (v.grad x)) (v.grad x)) =
      ν * ∫ x in U, vecNormSq (v.grad x) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [vecDot_comm, ← vecDot_matVecMul_symmPart, hx, smul_matVecMul,
    show matVecMul (1 : Mat d) (v.grad x) = v.grad x from Matrix.one_mulVec _,
    vecDot_smul_right, vecNormSq]

/-- Primal and adjoint harmonic functions with the same trace have equal
normalized gradient energies when the symmetric coefficient is scalar. -/
theorem harmonic_adjoint_energy (ha : IsUniformlyElliptic U a)
    {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d))
    (w : AHarmonicFunction a U) (v : AStarHarmonicFunction U a)
    (p : H10Function U) (hp : p.toH1Function = w.toH1 - v.toH1) :
    Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (w.toH1.grad x))) =
      Real.sqrt (volumeAverage U (fun x ↦ vecNormSq (v.toH1.grad x))) := by
  have hw := w.isHarmonic.2 p
  have hv := v.isHarmonic.2 p
  have hwL := memVectorL2_coeff_mul ha w.toH1.grad_memVectorL2
  have hvL := memVectorL2_coeff_mul (isUniformlyElliptic_transpose ha) v.toH1.grad_memVectorL2
  have hpt (x : Vec d) : p.toH1Function.grad x = w.toH1.grad x - v.toH1.grad x := by
    rw [hp, H1Function.sub_grad]
  change (∫ x in U, vecDot (matVecMul (a x) (w.toH1.grad x))
    (p.toH1Function.grad x)) = 0 at hw
  change (∫ x in U, vecDot (matVecMul (matTranspose (a x)) (v.toH1.grad x))
    (p.toH1Function.grad x)) = 0 at hv
  simp_rw [hpt, sub_eq_add_neg, vecDot_add_right, vecDot_neg_right, ← sub_eq_add_neg] at hw hv
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2 hwL w.toH1.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hwL v.toH1.grad_memVectorL2),
    sub_eq_zero] at hw
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2 hvL w.toH1.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hvL v.toH1.grad_memVectorL2),
    sub_eq_zero] at hv
  have hcross : (∫ x in U, vecDot (matVecMul (a x) (w.toH1.grad x)) (v.toH1.grad x)) =
      ∫ x in U, vecDot (matVecMul (matTranspose (a x)) (v.toH1.grad x)) (w.toH1.grad x) := by
    congr 1
    funext x
    rw [vecDot_comm (matVecMul (matTranspose (a x)) (v.toH1.grad x)),
      vecDot_matVecMul_transpose]
  have hs' : ∀ᵐ x ∂volume.restrict U, symmPart (matTranspose (a x)) = ν • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    rw [show symmPart (matTranspose (a x)) = symmPart (a x) by
      ext i j
      simp [symmPart, matTranspose, add_comm]]
    exact hx
  have h := hw.trans (hcross.trans hv)
  rw [energy_integral a hs w.toH1, energy_integral _ hs' v.toH1] at h
  unfold volumeAverage
  rw [mul_left_cancel₀ hν.ne' h]

/-- Lemma 3.6 (adjoint replacements). The primal and adjoint harmonic replacements with the same
boundary data have equal gradient energy and share a harmonic replacement. -/
theorem exists_adjoint_replacements [NeZero d] (z : Vec d) (n : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z n) a)
    (ν : ℝ) (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d))
    (u : H1Function (cube z n)) :
    let Q := cube z n
    ∃ (w : AHarmonicFunction a Q) (v : AStarHarmonicFunction Q a)
      (w₀ : AHarmonicFunction (fun _ ↦ (1 : Mat d)) Q),
      (∃ p : H10Function Q, w.toH1 = u + p.toH1Function) ∧
      (∃ p : H10Function Q, v.toH1 = u + p.toH1Function) ∧
      (∃ p : H10Function Q, w.toH1 = w₀.toH1 + p.toH1Function) ∧
      (∃ p : H10Function Q, v.toH1 = w₀.toH1 + p.toH1Function) ∧
      Real.sqrt (volumeAverage Q (fun x ↦ vecNormSq (w.toH1.grad x))) =
        Real.sqrt (volumeAverage Q (fun x ↦ vecNormSq (v.toH1.grad x))) := by
  intro Q
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube z n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨w, ⟨p, hp⟩, _⟩ := exists_harmonic_boundary_correction hQ ha u
  obtain ⟨v, ⟨q, hq⟩, _⟩ := exists_harmonic_boundary_correction hQ (isUniformlyElliptic_transpose ha) u
  obtain ⟨w₀, ⟨r, hr⟩, _⟩ := exists_harmonic_boundary_correction hQ (identity_elliptic Q) u
  refine ⟨w, v, w₀, ⟨p, hp⟩, ⟨q, hq⟩, ⟨p-r, ?_⟩, ⟨q-r, ?_⟩, ?_⟩
  · rw [hp, hr]
    change u + p.toH1Function = u + r.toH1Function + (p.toH1Function - r.toH1Function)
    abel
  · rw [hq, hr]
    change u + q.toH1Function = u + r.toH1Function + (q.toH1Function - r.toH1Function)
    abel
  · apply harmonic_adjoint_energy ha hν hs w v (p-q)
    rw [hp, hq]
    change p.toH1Function - q.toH1Function = (u + p.toH1Function) - (u + q.toH1Function)
    abel

/-- The solution with affine trace and zero forcing has a harmonic H¹ representative, with a
zero-trace correction and the prescribed weak gradient. -/
theorem affine_solution_harmonic [NeZero d] (hU : IsOpenBoundedConvexDomain U)
    [IsFiniteMeasure (volumeMeasureOn U)] (a : CoeffField d) (ha : IsUniformlyElliptic U a) (e : Vec d) :
    let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.1, hU.isBoundedDomain.isBounded⟩
    ∃ (f : AHarmonicFunction a U) (p : H10Function U),
      f.toH1 = H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain e +
        p.toH1Function ∧
      f.toH1.grad =ᵐ[volume.restrict U] solutionGrad U hD a ha e 0 := by
  intro hD
  let z := solutionZeroTrace U hD a ha e 0
  obtain ⟨p, _, hp⟩ := ZeroTraceSobolev.exists_h10Function hU z
  let f := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain e + p.toH1Function
  have hp' : p.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    rw [← hp]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 p.toH1Function.gradToHilbertVectorL2,
      p.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  have hf : f.grad =ᵐ[volume.restrict U] solutionGrad U hD a ha e 0 := by
    filter_upwards [hp'] with x hx
    simp only [f, H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad,
      solutionGrad]
    exact congrArg (e + ·) hx
  have hh : IsAHarmonicGradient a U f.grad := by
    refine ⟨f.isPotentialOn, ?_⟩
    intro v
    have hv : v.toH1Function.grad =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
        v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
      rw [hx, hy]
      rfl
    have h := (eq_solution_iff U hD a ha e 0 z).1 rfl (ZeroTraceSobolev.ofH10Function v)
    have hzero : (∫ x in U, vecDot ((0 : VectorL2 U) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict U)] with x hx
      rw [hx]
      simp [vecDot]
    rw [hzero, neg_zero] at h
    change (∫ x in U, vecDot (matVecMul (a x) (f.grad x)) (v.toH1Function.grad x)) = 0
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hf, hv] with x hx hy
    rw [hx, hy]
    rfl
  exact ⟨⟨f, hh⟩, p, rfl, hf⟩

/-- Equation (3.43). The mean flux of the zero-trace forcing defect is the forcing paired with the
correction of the adjoint affine cell. -/
theorem adjoint_cell_flux_identity [NeZero d] (z : Vec d) (n : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z n) a)
    (u : H1Function (cube z n)) (w : AHarmonicFunction a (cube z n))
    (p : H10Function (cube z n)) (hp : u = w.toH1 + p.toH1Function)
    (g : Vec d → Vec d) (_hg : MemVectorL2 (cube z n) g)
    (hu : IsDivFormWeakSolutionOn a (cube z n) u g)
    (e : Vec d) (_he : vecNormSq e = 1) :
    let Q := cube z n
    ∀ hD : IsOpen Q ∧ Bornology.IsBounded Q,
    vecDot e (volumeAverageVec Q (fun x ↦ matVecMul (a x - 1) (u.grad x - w.toH1.grad x))) =
      volumeAverage Q (fun x ↦ vecDot (g x)
        (solutionGrad Q hD (fun x ↦ matTranspose (a x)) (isUniformlyElliptic_transpose ha) e 0 x - e)) := by
  intro Q hD
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (cube z n)
    rw [cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨f, q, hq, hf⟩ := affine_solution_harmonic hQ _ (isUniformlyElliptic_transpose ha) e
  have hpg (x : Vec d) : u.grad x - w.toH1.grad x = p.toH1Function.grad x := by
    rw [hp, H1Function.add_grad, add_sub_cancel_left]
  have hfg (x : Vec d) : f.toH1.grad x = e + q.toH1Function.grad x := by
    simp only [hq, H1Function.add_grad, H1Function.affineOnIsSobolevRegularDomain_grad]
  let F := fun x ↦ matVecMul (a x) (p.toH1Function.grad x)
  have hFL : MemVectorL2 Q F := memVectorL2_coeff_mul ha p.toH1Function.grad_memVectorL2
  have hdef (x : Vec d) : matVecMul (a x - 1) (u.grad x - w.toH1.grad x) =
      F x - p.toH1Function.grad x := by
    rw [hpg, sub_matVecMul, show matVecMul (1 : Mat d) (p.toH1Function.grad x) =
      p.toH1Function.grad x from Matrix.one_mulVec _]
  have hfL : MemVectorL2 Q (fun x ↦ F x - p.toH1Function.grad x) :=
    hFL.sub p.toH1Function.grad_memVectorL2
  have htest := f.isHarmonic.2 p
  change (∫ x in Q, vecDot (matVecMul (matTranspose (a x)) (f.toH1.grad x))
    (p.toH1Function.grad x)) = 0 at htest
  have htest' : (∫ x in Q, vecDot (F x) (e + q.toH1Function.grad x)) = 0 := by
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans htest
    rw [← hfg, vecDot_comm, vecDot_comm (matVecMul (matTranspose (a x)) (f.toH1.grad x)),
      vecDot_matVecMul_transpose]
    exact vecDot_comm _ _
  have hpair := hu q
  have hw := w.isHarmonic.2 q
  change (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (q.toH1Function.grad x)) =
    -(∫ x in Q, vecDot (g x) (q.toH1Function.grad x)) at hpair
  change (∫ x in Q, vecDot (matVecMul (a x) (w.toH1.grad x)) (q.toH1Function.grad x)) = 0 at hw
  simp_rw [hp, H1Function.add_grad, matVecMul_add, vecDot_add_left] at hpair
  rw [integral_add (integrableOn_vecDot_of_memVectorL2
    (memVectorL2_coeff_mul ha w.toH1.grad_memVectorL2) q.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hFL q.toH1Function.grad_memVectorL2), hw, zero_add] at hpair
  simp_rw [vecDot_add_right] at htest'
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hFL (memLp_const e))
    (integrableOn_vecDot_of_memVectorL2 hFL q.toH1Function.grad_memVectorL2), hpair,
    add_neg_eq_zero] at htest'
  simp_rw [hdef]
  change vecDot e (fun i ↦ volumeAverage Q (fun x ↦ (F x - p.toH1Function.grad x) i)) = _
  rw [← volumeAverage_vecDot_left e _ (fun i ↦ (hfL.eval i).integrable one_le_two)]
  unfold volumeAverage
  congr 1
  simp_rw [sub_eq_add_neg, vecDot_add_right, vecDot_neg_right, ← sub_eq_add_neg]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2 (memLp_const e) hFL)
    (integrableOn_vecDot_of_memVectorL2 (memLp_const e) p.toH1Function.grad_memVectorL2),
    integral_vecDot_const_zeroTraceGrad_eq_zero p e, sub_zero]
  have hswap : (∫ x in Q, vecDot e (F x)) = ∫ x in Q, vecDot (F x) e := by
    congr 1
    funext x
    exact vecDot_comm _ _
  rw [hswap, htest']
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [← hx, hfg, vecDot_add_right, add_sub_cancel_left]

end AZCondensed.Local.OneCube
