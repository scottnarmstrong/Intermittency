module

public import SpontaneousStochasticity.Cellpair.CubeSineDensity
public import SpontaneousStochasticity.Brown.Dirichlet
import SpontaneousStochasticity.Cellpair.SmoothDirichletPoisson
import AnomalousScaling.Exports.HomogenizationP3
import SpontaneousStochasticity.Localexit.PoissonComparison
import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-! # The discounted Laplacian resolvent on the Dirichlet sine modes

The zero-trace weak equation gives the resolvent multiplier of each
product sine mode and orders its iterates below the undiscounted Poisson
solution for a nonnegative load. -/

public section

open MeasureTheory Filter Homogenization
open SpontaneousStochasticity SpontaneousStochasticity.Resolvent SpontaneousStochasticity.Cellpair
open DivergenceFormProcess.Form
open scoped ENNReal InnerProductSpace

namespace LagrangianIntermittency

variable {d : ℕ} [NeZero d]

/-- A single discounted step multiplies a product sine mode by
`(1 + eigₖ)⁻¹`. -/
theorem floor_killedResolvent_sineMode (Q : TriadicCube d) (k : CellpairSineIndex d) :
    let hQ := isOpenBoundedConvexDomain_openCubeSet Q
    let hE := Brown.brownianScalar_elliptic hQ.isOpen.measurableSet (sigma := 1) zero_lt_one
    let R := killedResolventL2 hQ zero_lt_one (lam := 1) zero_le_one hE
    R (cellpairSineLp Q k) =
      (1 + cellpairDirichletEigenvalue (cubeScaleFactor Q) k.1)⁻¹ • cellpairSineLp Q k := by
  intro hQ hE R
  let z := cubeCenter Q
  let r := cubeScaleFactor Q
  let e := cellpairSineLp Q k
  let a := cellpairDirichletSine z r k.1
  let eig : ℝ := cellpairDirichletEigenvalue r k.1
  have hr : 0 < r := by
    dsimp only [r]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact mul_pos (by norm_num) (cubeRadius_pos Q)
  have hEig : 0 ≤ eig := by
    unfold eig cellpairDirichletEigenvalue
    positivity
  have ha := contDiff_cellpair_dirichlet_sine z r k.1
  have hrad : r / 2 = cubeRadius Q := by
    dsimp only [r]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    ring
  have hl (i : Fin d) (x : Vec d) : a (cubeLowerFaceProjection Q i x) = 0 := by
    apply cellpair_dirichlet_sine_eq_zero_of_face z hr k.1 _ i
    left
    simp [cubeLowerFaceProjection, cubeLowerFaceCoord_eq_cubeCenter_sub_cubeRadius, z, hrad]
  have hu (i : Fin d) (x : Vec d) : a (cubeUpperFaceProjection Q i x) = 0 := by
    apply cellpair_dirichlet_sine_eq_zero_of_face z hr k.1 _ i
    right
    simp [cubeUpperFaceProjection, cubeUpperFaceCoord_eq_cubeCenter_add_cubeRadius, z, hrad]
  let w := H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact Q ha hl hu
  have hw : w.toH1Function.toFun =ᵐ[volume.restrict (openCubeSet Q)] a :=
    H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact_toFun_ae Q ha hl hu
  have hwe : w.toH1Function.toScalarL2 = e := by
    apply Lp.ext
    exact (w.toH1Function.coeFn_toScalarL2.trans hw).trans (cellpairSineLp_ae_eq Q k).symm
  have ha₂ : ContDiff ℝ 2 a := ha.of_le (by simp)
  have ha₁ : ContDiff ℝ 1 a := ha₂.of_le (by norm_num)
  let v := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ ha₁
  have hgrad : w.toH1Function.grad =ᵐ[volume.restrict (openCubeSet Q)] v.grad :=
    h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen hw
  have hweak : IsScalarForcedWeakSolution
      (fun _ => (1 : ℝ) • (1 : Mat d)) (openCubeSet Q) (fun x => ((1 + eig) • e) x - 1 * w.toH1Function x)
      w.toH1Function := by
    have hs := Localexit.localexit_smooth_poisson hQ ha₂
    have hf : (fun x => ((1 + eig) • e) x - 1 * w.toH1Function x) =ᵐ[volume.restrict (openCubeSet Q)]
        fun x => -Algsuperdiff.Section5.Support.vecFieldDiv
          (fun y i => fderiv ℝ a y (basisVec i)) x := by
      filter_upwards [Lp.coeFn_smul (1 + eig) e, cellpairSineLp_ae_eq Q k, hw]
        with x he hx hvar
      rw [he, Pi.smul_apply, smul_eq_mul, hx, hvar, one_mul]
      change (1 + eig) * a x - a x = -euclideanCoordLaplacian a x
      rw [neg_laplacian_cellpair_dirichlet_sine]
      dsimp only [eig]
      ring
    refine ⟨hs.1.ae_eq hf.symm, fun φ => ?_⟩
    simp only [one_smul]
    calc
      _ = ∫ x in openCubeSet Q, vecDot (matVecMul (1 : Mat d) (v.grad x))
          (φ.toH1Function.grad x) := integral_congr_ae (hgrad.mono fun x hx => by rw [hx])
      _ = _ := (hs.2 φ).trans (integral_congr_ae (hf.symm.mono fun x hx => congrArg (· * φ.toH1Function x) hx))
  have hres := (killedResolventLinear_weak_iff hQ zero_lt_one zero_le_one hE
    ((1 + eig) • e) (ZeroTraceSobolev.ofH10Function w)).1
      ((killed_weak_lift_iff hQ ((1 + eig) • e) w).2 hweak)
  have he : R ((1 + eig) • e) = e := by
    exact (congrArg (fun u => ZeroTraceSobolev.toL2 u) hres).symm.trans
      ((ZeroTraceSobolev.toL2_ofH10Function w).trans hwe)
  rw [map_smul] at he
  change R e = (1 + eig)⁻¹ • e
  calc
    R e = (1 + eig)⁻¹ • ((1 + eig) • R e) := by
      rw [smul_smul, inv_mul_cancel₀ (by linarith : 1 + eig ≠ 0), one_smul]
    _ = _ := by rw [he]

/-- Iterates of the discount-one scalar resolvent, starting at its first
application to a nonnegative load, are bounded by the undiscounted Poisson
solution. -/
theorem floor_killedResolvent_iterate_le_poisson (Q : TriadicCube d)
    (f : ScalarL2 (openCubeSet Q)) (hf : ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ f x)
    (w : H10Function (openCubeSet Q))
    (hw : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCubeSet Q) f w.toH1Function)
    (n : ℕ) :
    let hQ := isOpenBoundedConvexDomain_openCubeSet Q
    let hE := Brown.brownianScalar_elliptic hQ.isOpen.measurableSet (sigma := 1) zero_lt_one
    let R := killedResolventL2 hQ zero_lt_one (lam := 1) zero_le_one hE
    ∀ᵐ x ∂volume.restrict (openCubeSet Q), (R ^ (n + 1)) f x ≤ w.toH1Function x := by
  intro hQ hE R
  let U := openCubeSet Q
  let v := w.toH1Function.toScalarL2
  have hpos (g : ScalarL2 U) (hg : ∀ᵐ x ∂volume.restrict U, 0 ≤ g x) :
      ∀ᵐ x ∂volume.restrict U, 0 ≤ R g x := by
    have he : (fun _ => (1 : ℝ) • (1 : Mat d) + (0 : Mat d)) =
        (fun _ : Vec d => (1 : ℝ) • (1 : Mat d)) := by simp
    simpa only [he] using
      killedResolventL2_nonneg (k := fun _ => 0) hQ zero_lt_one zero_le_one
        (by simp [matTranspose]) (he.symm ▸ hE) g hg
  have hnonneg : ∀ᵐ x ∂volume.restrict U, 0 ≤ w.toH1Function x := by
    apply killedWeak_nonneg (k := fun _ => 0) (lam := 0) hQ zero_lt_one le_rfl
      (by simp [matTranspose]) w ?_ hf
    simpa only [one_smul, add_zero, zero_mul, sub_zero] using hw
  have hRv : R (f + v) = v := by
    have heq : (fun x => (f + v) x - 1 * w.toH1Function x) =ᵐ[volume.restrict U] f := by
      filter_upwards [Lp.coeFn_add f v, w.toH1Function.coeFn_toScalarL2] with x hx hv
      change v x = w.toH1Function x at hv
      simp only [hx, Pi.add_apply, hv, one_mul, add_sub_cancel_right]
    have hs : IsScalarForcedWeakSolution (fun _ => (1 : ℝ) • (1 : Mat d)) U
        (fun x => (f + v) x - 1 * w.toH1Function x) w.toH1Function :=
      ⟨hw.1.ae_eq heq.symm, fun φ => by
        simpa only [one_smul] using (hw.2 φ).trans
          (integral_congr_ae (heq.symm.mono fun x hx => congrArg (· * φ.toH1Function x) hx))⟩
    have h := (killedResolventLinear_weak_iff hQ zero_lt_one zero_le_one hE
      (f + v) (ZeroTraceSobolev.ofH10Function w)).1
        ((killed_weak_lift_iff hQ (f + v) w).2 hs)
    exact (congrArg (fun u => ZeroTraceSobolev.toL2 u) h).symm.trans
      (ZeroTraceSobolev.toL2_ofH10Function w)
  have hmono {g g' : ScalarL2 U} (hh : ∀ᵐ x ∂volume.restrict U, g x ≤ g' x) :
      ∀ᵐ x ∂volume.restrict U, R g x ≤ R g' x := by
    have hp := hpos (g' - g) (by
      filter_upwards [Lp.coeFn_sub g' g, hh] with x hx h
      rw [hx, Pi.sub_apply]
      exact sub_nonneg.mpr h)
    rw [map_sub] at hp
    filter_upwards [hp, Lp.coeFn_sub (R g') (R g)] with x hx he
    rw [he, Pi.sub_apply] at hx
    exact sub_nonneg.mp hx
  have hRv_le : ∀ᵐ x ∂volume.restrict U, R v x ≤ v x := by
    have h := hmono (g := v) (g' := f + v) (by
      filter_upwards [Lp.coeFn_add f v, hf] with x hx h
      rw [hx, Pi.add_apply]
      linarith only [h])
    rwa [hRv] at h
  have hRf_le : ∀ᵐ x ∂volume.restrict U, R f x ≤ v x := by
    rw [← hRv]
    apply hmono
    filter_upwards [Lp.coeFn_add f v, w.toH1Function.coeFn_toScalarL2, hnonneg] with x hx hv h
    rw [hx, Pi.add_apply, hv]
    linarith only [h]
  have hn : ∀ᵐ x ∂volume.restrict U, (R ^ (n + 1)) f x ≤ v x := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one] using hRf_le
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [hmono ih, hRv_le] with x hx hx'
      exact hx.trans hx'
  filter_upwards [hn, w.toH1Function.coeFn_toScalarL2] with x hx hv
  exact hx.trans_eq hv

end LagrangianIntermittency
