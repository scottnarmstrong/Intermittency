module

public import AZCondensed.Frozen.Defs.solutionFun
public import Homogenization.PDE.Harmonic
public import Homogenization.Geometry.ConvexDomain
import AZCondensed.Frozen.eq_solution_iff
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.Foundations.CoerciveH1

/-! # Harmonic correction of Sobolev boundary data -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.DirichletMap

variable {d : ℕ} {Q : Set (Vec d)}

/-- Multiplication by a bounded measurable coefficient field preserves vector L². -/
theorem memVectorL2_coeff_mul {b : CoeffField d} (hb : IsUniformlyElliptic Q b)
    {G : Vec d → Vec d} (hG : MemVectorL2 Q G) :
    MemVectorL2 Q (fun x ↦ matVecMul (b x) (G x)) := by
  apply (memLp_pi_iff).2
  intro i
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hb.1 i j).fun_mul (r := 2) ((memLp_pi_iff.mp hG) j)

/-- Lemma 3.4 (boundary correction). For Sobolev data on a bounded open convex domain (in particular
the cube Q), the correction `f + F(Q,0,b∇f,b)` is b-harmonic with boundary data f. -/
theorem exists_harmonic_boundary_correction [NeZero d]
    (hQ : IsOpenBoundedConvexDomain Q) {b : CoeffField d}
    (hb : IsUniformlyElliptic Q b) (f : H1Function Q) :
    let hD : IsOpen Q ∧ Bornology.IsBounded Q := ⟨hQ.1, hQ.isBoundedDomain.isBounded⟩
    let g : VectorL2 Q := (memVectorL2_coeff_mul hb f.grad_memVectorL2).toLp _
    ∃ u : AHarmonicFunction b Q, (∃ w : H10Function Q, u.toH1 = f + w.toH1Function) ∧
      u.toH1.toFun =ᵐ[volume.restrict Q] fun x ↦ f x + solutionFun Q hD b hb 0 g x := by
  intro hD g
  let z := solutionZeroTrace Q hD b hb 0 g
  obtain ⟨w, hw₁, hw₂⟩ := ZeroTraceSobolev.exists_h10Function hQ z
  have hw : w.toH1Function.grad =ᵐ[volume.restrict Q]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) := by
    rw [← hw₂]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 w.toH1Function.gradToHilbertVectorL2,
      w.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    rfl
  have hg : g =ᵐ[volume.restrict Q] fun x ↦ matVecMul (b x) (f.grad x) :=
    (memVectorL2_coeff_mul hb f.grad_memVectorL2).coeFn_toLp
  have hh : IsAHarmonicGradient b Q (f + w.toH1Function).grad := by
    refine ⟨(f + w.toH1Function).isPotentialOn, ?_⟩
    intro v
    have hv : v.toH1Function.grad =ᵐ[volume.restrict Q]
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) := by
      rw [ZeroTraceSobolev.gradient_ofH10Function]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
        v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
      rw [hx, hx']
      rfl
    have h := (eq_solution_iff Q hD b hb 0 g z).1 rfl (ZeroTraceSobolev.ofH10Function v)
    have hleft : (∫ x in Q, vecDot (matVecMul (b x) (w.toH1Function.grad x))
          (v.toH1Function.grad x)) =
        ∫ x in Q, vecDot (matVecMul (b x)
          (0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) x) := by
      apply integral_congr_ae
      filter_upwards [hw, hv] with x hx hx'
      rw [hx, hx', zero_add]
    have hright : (∫ x in Q, vecDot (matVecMul (b x) (f.grad x)) (v.toH1Function.grad x)) =
        ∫ x in Q, vecDot (g x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v)) x) := by
      apply integral_congr_ae
      filter_upwards [hg, hv] with x hx hx'
      rw [hx, hx']
    change (∫ x in Q, vecDot (matVecMul (b x) ((f + w.toH1Function).grad x))
      (v.toH1Function.grad x)) = 0
    simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left]
    rw [integral_add
      (integrableOn_vecDot_of_memVectorL2 (memVectorL2_coeff_mul hb f.grad_memVectorL2)
        v.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 (memVectorL2_coeff_mul hb w.toH1Function.grad_memVectorL2)
        v.toH1Function.grad_memVectorL2), hright, hleft, h, add_neg_cancel]
  refine ⟨⟨f + w.toH1Function, hh⟩, ⟨w, rfl⟩, ?_⟩
  filter_upwards [w.toH1Function.coeFn_toScalarL2] with x hx
  rw [H1Function.add_toFun, solutionFun, ← hw₁, hx]
  simp [vecDot]

end AZCondensed.DirichletMap
