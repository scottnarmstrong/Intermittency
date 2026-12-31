module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.Algebra.Membership
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Algsuperdiff.Section5.Support.SkewTransfer
import SpontaneousStochasticity.Perturb.SkewDivergence
import Mathlib.Tactic.Ring

/-! # Localizing the skew flux against an arbitrary potential -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Filter Interfaces.Blocksetup
open Algsuperdiff.Section5.Support
open scoped ENNReal

private theorem reinsertion_load_cutoff_around {d : ℕ} {S U : Set (Vec d)}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      ∀ x ∈ S, η x = 1 ∧ fderiv ℝ η x = 0 := by
  obtain ⟨O, hO, hSO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hS hU hSU
  obtain ⟨V, hV, hOV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hOc hU hOU
  obtain ⟨η, hη, _, hone, hsupp⟩ := exists_contDiff_one_on_compact_tsupport_subset hOc hOV hV
  have hc : HasCompactSupport η := hVc.of_isClosed_subset (isClosed_tsupport η)
    (hsupp.trans subset_closure)
  refine ⟨η, hη, hc, hsupp.trans (subset_closure.trans hVU), ?_⟩
  intro x hx
  have he : η =ᶠ[nhds x] Function.const (Vec d) (1 : ℝ) :=
    Filter.Eventually.mono (hO.mem_nhds (hSO hx)) fun y hy => hone (subset_closure hy)
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq, fderiv_const]; rfl⟩

private theorem reinsertion_flux_product_divergence {d : ℕ} (χ : Vec d → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (K : CoeffField d)
    (hK : ∀ i j, ContDiff ℝ 1 (fun x => K x i j)) (x : Vec d) :
    blockColumnDivergence (fun y => χ y • K y) x =
      χ x • blockColumnDivergence K x +
        matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)) := by
  funext j
  change (∑ i : Fin d, (fderiv ℝ (fun y => χ y * K y i j) x) (basisVec i)) =
    χ x * (∑ i : Fin d, (fderiv ℝ (fun y => K y i j) x) (basisVec i)) +
      ∑ i : Fin d, K x i j * (fderiv ℝ χ x) (basisVec i)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hχ' := (hχ.differentiable (by simp) x).hasFDerivAt
  have hK' := ((hK i j).differentiable (by simp) x).hasFDerivAt
  have hm : HasFDerivAt (fun y => χ y * K y i j) _ x := hχ'.mul hK'
  rw [hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- The pathwise skew integration by parts in sections/05-contraction.tex:358–360.
The test potential is localized by a smooth cutoff equal to one on a
neighborhood of the support of `χ`. The output load contains the transpose
in the derivative-of-cutoff term. -/
theorem reinsertion_localized_skew_flux {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u v : H1Function U) (c : ℝ)
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (K : CoeffField d)
    (hK : ∀ i j, ContDiff ℝ 1 (fun x => K x i j))
    (hKs : ∀ x, (K x).transpose = -K x) :
    (∫ x in U, χ x * vecDot (matVecMul (K x) (u.grad x)) (v.grad x)) =
      ∫ x in U, vecDot ((u x - c) • (χ x • blockColumnDivergence K x +
        matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))) (v.grad x) := by
  let : IsFiniteMeasure (volume.restrict U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨η, hη, hηc, hηU, hone⟩ := reinsertion_load_cutoff_around hU.isOpen hχc hχU
  let ψ := v.mulContDiffHasCompactSupport hη hηc
  obtain ⟨φ, hφ⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hη hηc hηU v.memH1
  have he : φ.toH1Function.toFun = ψ.toFun :=
    hφ.trans (v.mulContDiffHasCompactSupport_toFun hη hηc).symm
  have hgrad (i : Fin d) : (fun x => φ.toH1Function.grad x i) =ᵐ[volume.restrict U]
      fun x => ψ.grad x i := by
    apply HasWeakPartialDerivOn.ae_eq hU.isOpen
      (IntegrableOn.locallyIntegrableOn ((φ.toH1Function.grad_memL2 i).integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn ((ψ.grad_memL2 i).integrable one_le_two))
      (φ.toH1Function.hasWeakGradient i)
    rw [he]
    exact ψ.hasWeakGradient i
  have hgrad' : ∀ᵐ x ∂volume.restrict U, φ.toH1Function.grad x = ψ.grad x := by
    filter_upwards [ae_all_iff.2 hgrad] with x hx using funext hx
  have hψ (x : Vec d) (hx : x ∈ tsupport χ) : ψ.grad x = v.grad x := by
    obtain ⟨hηx, hDη⟩ := hone x hx
    funext j
    simp [ψ, H1Function.mulContDiffHasCompactSupport_grad, hηx, hDη]
  let H : CoeffField d := fun x => χ x • K x
  have hH (i j : Fin d) : ContDiff ℝ 1 (fun x => H x i j) :=
    (hχ.of_le (by simp)).mul (hK i j)
  let W (i j : Fin d) : W1pFunction U ∞ :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU (hH i j)
  have hW (x : Vec d) : (show Mat d from fun i j => W i j x) = H x := by
    funext i j
    rfl
  have hWs : ∀ᵐ x ∂volume.restrict U,
      matTranspose (fun i j => W i j x) = -(show Mat d from fun i j => W i j x) := by
    filter_upwards with x
    rw [hW, show matTranspose (H x) = (H x).transpose from rfl, Matrix.transpose_smul,
      hKs, smul_neg]
  have hWdiv (x : Vec d) : (fun j => ∑ i, (W i j).grad x i) = blockColumnDivergence H x := rfl
  have hw := Perturb.perturb_skew_divergence_integral hU.isOpen hU.isBoundedDomain.isBounded
    W hWs c u φ
  simp only [hW, hWdiv, ← vecDot_smul_left] at hw
  have hleft :
      (∫ x in U, vecDot (matVecMul (H x) (u.grad x)) (φ.toH1Function.grad x)) =
        ∫ x in U, χ x * vecDot (matVecMul (K x) (u.grad x)) (v.grad x) := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx, show H x = χ x • K x from rfl, smul_matVecMul, vecDot_smul_left]
    by_cases h : x ∈ tsupport χ
    · rw [hψ x h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hright :
      (∫ x in U, vecDot ((u x - c) • blockColumnDivergence H x) (φ.toH1Function.grad x)) =
        ∫ x in U, vecDot ((u x - c) • (χ x • blockColumnDivergence K x +
          matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))) (v.grad x) := by
    apply integral_congr_ae
    filter_upwards [hgrad'] with x hx
    rw [hx, show blockColumnDivergence H x = _ from reinsertion_flux_product_divergence χ hχ K hK x]
    by_cases h : x ∈ tsupport χ
    · rw [hψ x h]
    · have hzero : (fun i => (fderiv ℝ χ x) (basisVec i)) = (0 : Vec d) := by
        rw [fderiv_of_notMem_tsupport ℝ h]
        rfl
      simp [image_eq_zero_of_notMem_tsupport h, hzero, matVecMul_zero, vecDot]
  rwa [hleft, hright] at hw

end SpontaneousStochasticity.Reinsert
