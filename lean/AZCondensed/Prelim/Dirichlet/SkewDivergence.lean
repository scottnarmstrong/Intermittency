module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.ConvexDomain
public import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.WeakIBP
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.QuantCutoffLowerH1

/-! # Distributional divergence identities for a Lipschitz skew field.

Adapted from `AnomalousScaling/TwoLevel/Defs/Skew.lean`. The weak integration by parts here admits
Lipschitz coefficients. -/

public section

open MeasureTheory Filter Homogenization
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound
open scoped ENNReal NNReal Topology

namespace AZCondensed.Prelim

variable {d : ℕ} {U : Set (Vec d)}

private theorem lipschitz_weakDerivative (hU : IsOpen U) {f : Vec d → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f U) (i : Fin d) :
    MemLp (fun x ↦ lineDeriv ℝ f x (basisVec i)) ⊤ (volumeMeasureOn U) ∧
      HasWeakPartialDerivOn U i f (fun x ↦ lineDeriv ℝ f x (basisVec i)) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have he' : ∀ x ∈ U, lineDeriv ℝ f x (basisVec i) = lineDeriv ℝ g x (basisVec i) :=
    fun x hx ↦ (show f =ᶠ[𝓝 x] g from Filter.mem_of_superset (hU.mem_nhds hx) he).lineDeriv_eq
  have hder : MemLp (fun x ↦ lineDeriv ℝ g x (basisVec i)) ⊤ (volumeMeasureOn U) :=
    (hg.memLp_lineDeriv (μ := volume) (basisVec i)).restrict U
  refine ⟨MemLp.ae_eq ((ae_restrict_mem hU.measurableSet).mono fun x hx ↦ (he' x hx).symm) hder, ?_⟩
  intro φ hφ hφc hφU
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have hibp := hg.integral_lineDeriv_mul_eq (μ := volume) hC hφc (basisVec i)
  have hφd (x : Vec d) : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
  simp_rw [(hφd _).lineDeriv_eq_fderiv, map_neg, neg_mul] at hibp
  rw [integral_neg] at hibp
  have h1 : (∫ x in U, f x * fderiv ℝ φ x (basisVec i)) =
      ∫ x, fderiv ℝ φ x (basisVec i) * g x := by
    calc
      _ = ∫ x in U, fderiv ℝ φ x (basisVec i) * g x := by
        apply setIntegral_congr_fun hU.measurableSet
        intro x hx
        change f x * _ = _ * g x
        rw [he hx, mul_comm]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hφU h)), zero_apply,
          zero_mul]
  have h2 : (∫ x in U, lineDeriv ℝ f x (basisVec i) * φ x) =
      ∫ x, lineDeriv ℝ g x (basisVec i) * φ x := by
    calc
      _ = ∫ x in U, lineDeriv ℝ g x (basisVec i) * φ x := by
        apply setIntegral_congr_fun hU.measurableSet
        intro x hx
        change lineDeriv ℝ f x (basisVec i) * φ x = _
        rw [he' x hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφU h)), mul_zero]
  rw [h1, h2, hibp, neg_neg]

private theorem lipschitz_memLp_top (hU : IsOpenBoundedConvexDomain U)
    {f : Vec d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f U) :
    MemLp f ⊤ (volumeMeasureOn U) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hm : MemLp g ⊤ (volumeMeasureOn U) := by
    refine memLp_top_of_bound hg.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  exact MemLp.ae_eq ((ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx ↦ (he hx).symm) hm

private theorem exists_skew_cutoff (hU : IsOpenBoundedConvexDomain U)
    {S : Set (Vec d)} (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ S, χ x = 1 ∧ fderiv ℝ χ x = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU.isOpen hSU
  obtain ⟨χ, hχ, _, hχone, hχU⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset (hS.cthickening : IsCompact (Metric.cthickening δ S))
      hδU hU.isOpen
  have hχc : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hU.isBoundedDomain.isBounded.subset hχU)
  refine ⟨χ, hχ, hχc, hχU, fun x hx ↦ ?_⟩
  have hnear : χ =ᶠ[𝓝 x] fun _ ↦ 1 :=
    Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ S hx))
      fun _ hy ↦ hχone (Metric.thickening_subset_cthickening δ S hy)
  exact ⟨hnear.eq_of_nhds, by rw [hnear.fderiv_eq, fderiv_fun_const]; rfl⟩

/-- Equation (3.14). For a Lipschitz skew coefficient, the two expressions for the divergence of its
gradient flux coincide in distributions. The column divergence is represented by the coordinate line
derivatives, which are weak partial derivatives on the open domain. -/
theorem skew_divergence (hU : IsOpenBoundedConvexDomain U) (hUne : U.Nonempty)
    (K : Vec d → Mat d) (hK : ∀ i j, ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ K x i j) U)
    (hskew : ∀ x ∈ U, matTranspose (K x) = -K x)
    (v : H1Function U) (a : ℝ) :
    let D := fun x j ↦ ∑ i, lineDeriv ℝ (fun y ↦ K y i j) x (basisVec i)
    ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, vecDot (euclideanGradient φ x) (matVecMul (K x) (v.grad x))) =
        -(∫ x in U, φ x * vecDot (D x) (v.grad x)) ∧
      -(∫ x in U, φ x * vecDot (D x) (v.grad x)) =
        ∫ x in U, (v x - a) * vecDot (D x) (euclideanGradient φ x) := by
  let Dh : Fin d → Vec d → Mat d := fun k x i j ↦ lineDeriv ℝ (fun y ↦ K y i j) x (basisVec k)
  change ∀ φ : Vec d → ℝ, _ → _ → _ → _ = -(∫ x in U, φ x * vecDot (matWeakDiv Dh x) (v.grad x)) ∧
    _ = _
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hmem : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U) :=
    fun i j ↦ lipschitz_memLp_top hU (hK i j).choose_spec
  have hder : ∀ k i j, MemLp (fun x ↦ Dh k x i j) ⊤ (volumeMeasureOn U) :=
    fun k i j ↦ (lipschitz_weakDerivative hU.isOpen (hK i j).choose_spec k).1
  have hweak : ∀ k i j, HasWeakPartialDerivOn U k (fun x ↦ K x i j) (fun x ↦ Dh k x i j) :=
    fun k i j ↦ (lipschitz_weakDerivative hU.isOpen (hK i j).choose_spec k).2
  have hs : ∀ᵐ x ∂volumeMeasureOn U, symmPart (K x) = 0 := by
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    rw [symmPart_eq_smul_add_transpose, hskew x hx, add_neg_cancel, smul_zero]
  intro φ hφ hφc hφU
  have hfirst := integral_euclideanGradient_dot_matVecMul_grad_eq_neg hU hUne hs
    (fun i j ↦ (hmem i j).mono_exponent le_top)
    (fun k i j ↦ (hder k i j).mono_exponent le_top) hweak hφ hφc hφU v
  refine ⟨hfirst, ?_⟩
  obtain ⟨χ, hχ, hχc, hχU, hχone⟩ := exists_skew_cutoff hU hφc hφU
  let v₀ := v - H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (contDiff_const (c := a))
  have hv₀ (x : Vec d) : v₀ x = v x - a := congrFun (H1Function.sub_toFun _ _) x
  have hv₀grad (x : Vec d) : v₀.grad x = v.grad x := by
    change (v - _).grad x = v.grad x
    rw [H1Function.sub_grad]
    ext i
    change v.grad x i - fderiv ℝ (fun _ : Vec d ↦ a) x (basisVec i) = v.grad x i
    simp
  let w := v₀.mulContDiffHasCompactSupportToH10 hU hχ hχc hχU
  have hw := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae v₀ hU hχ hχc hχU
  have hwlocal : ∀ᵐ x ∂volumeMeasureOn U, x ∈ tsupport φ → w.toH1Function.grad x = v.grad x := by
    filter_upwards [hw] with x hx hxs
    change w.toH1Function.grad x = _ at hx
    rw [hx, hv₀grad, (hχone x hxs).1, (hχone x hxs).2]
    ext i
    simp
  let p := H1Function.ofContDiff hU.isOpen (hφ.of_le (by simp)) hφc
  have hibp := integral_grad_dot_matVecMul_grad_eq_neg_of_hasWeakDeriv hU hUne hs hmem hder hweak w p
  have hflux : (∫ x in U, vecDot (w.toH1Function.grad x) (matVecMul (K x) (p.grad x))) =
      -(∫ x in U, vecDot (euclideanGradient φ x) (matVecMul (K x) (v.grad x))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hwlocal, ae_restrict_mem hU.isOpen.measurableSet] with x hx hxu
    change vecDot (w.toH1Function.grad x) (matVecMul (K x) (euclideanGradient φ x)) = _
    by_cases h : x ∈ tsupport φ
    · rw [hx h, vecDot_comm (v.grad x), ← vecDot_matVecMul_transpose, hskew x hxu]
      simp [matVecMul, vecDot, Finset.sum_neg_distrib]
    · have hzero : euclideanGradient φ x = 0 := by
        ext i
        simp [euclideanGradient, euclideanCoordDeriv, fderiv_of_notMem_tsupport ℝ h]
      simp [hzero, matVecMul, vecDot]
  have hright : (∫ x in U, w.toH1Function.toFun x * vecDot (matWeakDiv Dh x) (p.grad x)) =
      ∫ x in U, (v x - a) * vecDot (matWeakDiv Dh x) (euclideanGradient φ x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    change w.toH1Function.toFun x * vecDot (matWeakDiv Dh x) (euclideanGradient φ x) = _
    rw [show w.toH1Function.toFun x = χ x * v₀ x from
      congrFun (H1Function.mulContDiffHasCompactSupportToH10_toFun v₀ hU hχ hχc hχU) x, hv₀]
    by_cases h : x ∈ tsupport φ
    · rw [(hχone x h).1, one_mul]
    · have hzero : euclideanGradient φ x = 0 := by
        ext i
        simp [euclideanGradient, euclideanCoordDeriv, fderiv_of_notMem_tsupport ℝ h]
      simp [hzero, vecDot_zero_right]
  rw [hflux, hright, hfirst] at hibp
  exact neg_injective hibp

end AZCondensed.Prelim
