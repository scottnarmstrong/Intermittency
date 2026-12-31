module

public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.PDE.Harmonic
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Prelim.DirichletMap.Boundary
import Homogenization.Ambient.BlockMatrix
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift
import Homogenization.PDE.DirichletRHS
import Homogenization.Sobolev.Foundations.CoerciveH1

/-! # The forcing identity for the harmonic replacement energy -/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support AZCondensed.DirichletMap

namespace AZCondensed.Local.OneCube

/-- Pair the difference between the primal and adjoint harmonic replacements
with the forcing, using the zero-trace corrections as tests. -/
theorem adjoint_replacement_pairing_eq {d : ℕ} {Q : Set (Vec d)}
    {a : CoeffField d} (ha : IsUniformlyElliptic Q a) {ν : ℝ}
    (hs : ∀ᵐ x ∂volume.restrict Q,
      a x + matTranspose (a x) = (2 * ν) • (1 : Mat d))
    (u : H1Function Q) (w : AHarmonicFunction a Q) (w' : AStarHarmonicFunction Q a)
    (p p' : H10Function Q)
    (hp : w.toH1 = u + p.toH1Function) (hp' : w'.toH1 = u + p'.toH1Function)
    (g : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn a Q u g) :
    2 * ν * volumeAverage Q (fun x ↦ vecDot (w.toH1.grad x) (p.grad x)) =
      volumeAverage Q (fun x ↦ vecDot (g x) (w.toH1.grad x - w'.toH1.grad x)) := by
  let G := fun v : H1Function Q ↦ v.grad
  let A := fun v : H1Function Q ↦ fun x ↦ matVecMul (a x) (G v x)
  let T := fun v : H1Function Q ↦ fun x ↦ matVecMul (matTranspose (a x)) (G v x)
  have hA (v : H1Function Q) : MemVectorL2 Q (A v) := memVectorL2_coeff_mul ha v.grad_memVectorL2
  have hT (v : H1Function Q) : MemVectorL2 Q (T v) :=
    memVectorL2_coeff_mul (isUniformlyElliptic_transpose ha) v.grad_memVectorL2
  have hG (v : H1Function Q) : MemVectorL2 Q (G v) := v.grad_memVectorL2
  have hgrad (x : Vec d) : p.grad x = G w.toH1 x - G u x := by
    change p.grad x = w.toH1.grad x - u.grad x
    rw [hp, H1Function.add_grad, add_sub_cancel_left]
  have hdiff (x : Vec d) : (p - p').grad x = G w.toH1 x - G w'.toH1 x := by
    change (p - p').toH1Function.grad x = w.toH1.grad x - w'.toH1.grad x
    change (p.toH1Function - p'.toH1Function).grad x = _
    rw [H1Function.sub_grad, hp, hp', H1Function.add_grad, H1Function.add_grad]
    exact (add_sub_add_left_eq_sub _ _ _).symm
  have hplus (x : Vec d) (hx : a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) :
      A w.toH1 x + T w.toH1 x = (2 * ν) • G w.toH1 x := by
    change matVecMul (a x) _ + matVecMul (matTranspose (a x)) _ = _
    rw [← add_matVecMul, hx, smul_matVecMul,
      show matVecMul 1 (G w.toH1 x) = G w.toH1 x from Matrix.one_mulVec _]
  have hw := w.isHarmonic.2 p
  change (∫ x in Q, vecDot (A w.toH1 x) (p.grad x)) = 0 at hw
  have hw' := w'.isHarmonic.2 p
  change (∫ x in Q, vecDot (T w'.toH1 x) (p.grad x)) = 0 at hw'
  have haTest := w.isHarmonic.2 (p - p')
  change (∫ x in Q, vecDot (A w.toH1 x) ((p - p').grad x)) = 0 at haTest
  have huTest := hu (p - p')
  change (∫ x in Q, vecDot (A u x) ((p - p').grad x)) =
    -∫ x in Q, vecDot (g x) ((p - p').grad x) at huTest
  have hreal :
      (2 * ν) * (∫ x in Q, vecDot (G w.toH1 x) (p.grad x)) =
        ∫ x in Q, vecDot (g x) (G w.toH1 x - G w'.toH1 x) := by
    calc
      _ = ∫ x in Q, vecDot (A w.toH1 x + T w.toH1 x) (p.grad x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hs] with x hx
        rw [hplus x hx, vecDot_smul_left]
      _ = ∫ x in Q, vecDot (T w.toH1 x) (p.grad x) := by
        simp_rw [vecDot_add_left]
        rw [integral_add
          (integrableOn_vecDot_of_memVectorL2 (hA _) p.toH1Function.grad_memVectorL2)
          (integrableOn_vecDot_of_memVectorL2 (hT _) p.toH1Function.grad_memVectorL2), hw, zero_add]
      _ = (∫ x in Q, vecDot (T w.toH1 x) (p.grad x)) -
          ∫ x in Q, vecDot (T w'.toH1 x) (p.grad x) := by rw [hw', sub_zero]
      _ = ∫ x in Q, vecDot (A w.toH1 x - A u x) ((p - p').grad x) := by
        rw [← integral_sub
          (integrableOn_vecDot_of_memVectorL2 (hT _) p.toH1Function.grad_memVectorL2)
          (integrableOn_vecDot_of_memVectorL2 (hT _) p.toH1Function.grad_memVectorL2)]
        congr 1
        funext x
        rw [hgrad, hdiff, show A w.toH1 x - A u x = matVecMul (a x) (G w.toH1 x - G u x)
          from (Matrix.mulVec_sub _ _ _).symm]
        have htranspose (v : H1Function Q) : vecDot (T v x) (G w.toH1 x - G u x) =
            vecDot (matVecMul (a x) (G w.toH1 x - G u x)) (G v x) := by
          rw [vecDot_comm]
          exact vecDot_matVecMul_transpose _ _ _
        rw [htranspose, htranspose, Algsuperdiff.Section4.Provider.ExcessDecay.vecDot_sub_right]
      _ = _ := by
        have hsub (x : Vec d) :
            vecDot (A w.toH1 x - A u x) ((p - p').grad x) =
            vecDot (A w.toH1 x) ((p - p').grad x) -
              vecDot (A u x) ((p - p').grad x) := by
          rw [sub_eq_add_neg (A w.toH1 x) (A u x), vecDot_add_left, vecDot_neg_left,
            ← sub_eq_add_neg]
        simp_rw [hsub]
        rw [integral_sub
          (integrableOn_vecDot_of_memVectorL2 (hA _) (hG (p-p').toH1Function))
          (integrableOn_vecDot_of_memVectorL2 (hA _) (hG (p-p').toH1Function)),
          haTest, huTest, sub_neg_eq_add, zero_add]
        simp_rw [hdiff]
  unfold volumeAverage
  rw [mul_left_comm, hreal]

end AZCondensed.Local.OneCube
