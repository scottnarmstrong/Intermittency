module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Weighted.Defs.Maximal
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section5.Support.SkewTransfer
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import AnomalousScaling.LocalStability.Exact.Adjoint

/-!
# Local skew transfer

In AZ 08:664 the skew perturbation is only defined on a neighbourhood
of the parent window. A smooth cutoff allows the global (C^1) skew-transfer
identity to be applied on a child.
-/

public section

open MeasureTheory Homogenization
open DivergenceFormProcess.Decay
open Algsuperdiff.Section5.Support
open Algsuperdiff.Section4.Support AnomalousScaling.LocalStability
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

/-- A weak solution with a skew perturbation solves the unperturbed equation
with forcing given by the skew divergence times the solution minus a constant. -/
theorem leaf_skew_forcing {d : ℕ} {W O : Set (Vec d)}
    (hW : IsOpenBoundedConvexDomain W) (hO : IsOpen O) (hWO : closure W ⊆ O)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty O K)
    {a : CoeffField d} (ha : IsUniformlyElliptic W a)
    {u : H1Function W} (hu : IsDivFormWeakSolutionOn (fun x ↦ a x + K x) W u (fun _ ↦ 0))
    (c : ℝ) :
    let g := fun x ↦ (u.toFun x - c) • skewFieldDiv K x
    MemVectorL2 W g ∧ IsDivFormWeakSolutionOn a W u g := by
  intro g
  obtain ⟨skew, diff, L, lip⟩ := hK
  obtain ⟨η, hη, _, hη1, hηO⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hW.isBoundedDomain.isBounded.isCompact_closure hWO hO
  let k : Vec d → Mat d := fun x ↦ η x • K x
  have hcK : ContDiffOn ℝ 1 K O := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen hO, contDiffOn_zero]
    exact ⟨fun x hx ↦ (diff x hx).differentiableWithinAt, by simp, lip.continuousOn⟩
  have hkc : ContDiff ℝ 1 k := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ O
    · exact (hη.contDiffAt.of_le (by norm_num)).smul
        ((hcK x hx).contDiffAt (hO.mem_nhds hx))
    · have hnot : x ∉ tsupport η := fun h ↦ hx (hηO h)
      have hz : η =ᶠ[𝓝 x] 0 := by
        have hn := (isClosed_tsupport η).isOpen_compl.mem_nhds (show x ∈ (tsupport η)ᶜ from hnot)
        filter_upwards [hn] with y hy
        exact Function.notMem_support.1 (fun h ↦ hy (subset_closure h))
      exact (contDiffAt_const (c := (0 : Mat d))).congr_of_eventuallyEq (f₁ := k) (by
        filter_upwards [hz] with y hy
        simp only [k, hy, Pi.zero_apply, zero_smul])
  have hks (x : Vec d) : matTranspose (k x) = -k x := by
    by_cases hx : x ∈ O
    · rw [show k x = η x • K x from rfl, matTranspose, Matrix.transpose_smul]
      rw [show (K x).transpose = -K x from skew x hx, smul_neg]
    · have hz : η x = 0 := Function.notMem_support.1
        (fun h ↦ hx (hηO (subset_closure h)))
      simp [k, hz, matTranspose]
  let u₀ := u - H1Function.ofContDiffOnIsOpenBoundedConvexDomain hW (contDiff_const (c := c))
  have hu₀ (x : Vec d) : u₀.grad x = u.grad x := by
    rw [show u₀.grad = _ from H1Function.sub_grad ..]
    change u.grad x - (fun i ↦ fderiv ℝ (fun _ : Vec d ↦ c) x (basisVec i)) = u.grad x
    simp only [fderiv_fun_const]
    exact sub_zero _
  have hke (x : Vec d) (hx : x ∈ W) : k =ᶠ[𝓝 x] K := by
    filter_upwards [hW.isOpen.mem_nhds hx] with y hy
    change η y • K y = _
    rw [hη1 (subset_closure hy), Pi.one_apply, one_smul]
  have hdiv (x : Vec d) (hx : x ∈ W) : matFieldDiv k x = skewFieldDiv K x := by
    funext j
    rw [matFieldDiv_apply, skewFieldDiv_apply]
    apply Finset.sum_congr rfl
    intro i _
    have he : (fun y ↦ k y i j) =ᶠ[𝓝 x] fun y ↦ K y i j :=
      (hke x hx).mono fun y hy ↦ congrFun₂ hy i j
    exact DFunLike.congr_fun he.fderiv_eq _
  have hentry (i j : Fin d) : ContDiff ℝ 1 (fun x ↦ k x i j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i).contDiff).comp hkc))
  have hWm := hW.isOpen.measurableSet
  have hWb := hW.isBoundedDomain.isBounded
  have : IsFiniteMeasure (volume.restrict W) := hW.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hbounded {f : Vec d → ℝ} (hf : Continuous f) : MemLp f ⊤ (volume.restrict W) := by
    obtain ⟨C, hC⟩ := hWb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hWm).mono fun x hx ↦ hC x (subset_closure hx))
  have hkLp (i j : Fin d) : MemLp (fun x ↦ K x i j) ⊤ (volume.restrict W) :=
    (hbounded (hentry i j).continuous).ae_eq
      ((ae_restrict_mem hWm).mono fun x hx ↦ congrFun₂ (hke x hx).eq_of_nhds i j)
  refine ⟨memLp_pi_iff.2 fun j ↦ ?_, fun φ ↦ ?_⟩
  · have H := (u.memL2.sub (memLp_const c)).fun_mul
      (hbounded (continuous_matFieldDiv_apply (k := k) hentry j)) (r := 2)
    exact H.ae_eq ((ae_restrict_mem hWm).mono fun x hx ↦ by
      change (u.toFun x - c) * matFieldDiv k x j = (u.toFun x - c) * skewFieldDiv K x j
      rw [hdiv x hx])
  have hid := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hW
    (k := k) hentry hks u₀ φ
  have hflux : (∫ x in W, vecDot (matVecMul (K x) (u.grad x)) (φ.toH1Function.grad x)) =
      ∫ x in W, vecDot (g x) (φ.toH1Function.grad x) := calc
    _ = ∫ x in W, vecDot (matVecMul (k x) (u₀.grad x)) (φ.toH1Function.grad x) := by
      exact setIntegral_congr_fun hWm fun x hx ↦ by rw [(hke x hx).eq_of_nhds, hu₀]
    _ = _ := hid.symm.trans (setIntegral_congr_fun hWm fun x hx ↦ by
      rw [hdiv x hx, congrFun (H1Function.sub_toFun ..) x]
      rfl)
  have hgrad : MemVectorL2 W u.grad := memLp_pi_iff.2 u.gradMemL2
  have hφ : MemVectorL2 W φ.toH1Function.grad := memLp_pi_iff.2 φ.toH1Function.gradMemL2
  have hz := hu φ
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, neg_zero] at hz
  change _ = -∫ x in W, vecDot (g x) (φ.toH1Function.grad x)
  rw [← hflux]
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (integrable_vecDot_matVecMul ha.1 hgrad hφ)
    (integrable_vecDot_matVecMul hkLp hgrad hφ)]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hz
  rw [show matVecMul (a x + K x) (u.grad x) =
    matVecMul (a x) (u.grad x) + matVecMul (K x) (u.grad x) from Matrix.add_mulVec _ _ _]
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

end AnomalousScaling.Weighted
