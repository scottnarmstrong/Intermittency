module

public import AnomalousScaling.Prelim.Shell.Solution
public import AnomalousScaling.Prelim.ShellDecay.Estimate
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Continuous gradient of a localized AZ Dirichlet solution

Apply the deterministic cell estimate to Sobolev representatives of AZ's
identity-coefficient solution, using the weak-solution characterization.
-/

public section

open Homogenization MeasureTheory DivergenceFormProcess.Form
open scoped ENNReal RealInnerProductSpace

namespace AnomalousScaling.Prelim.Shell

theorem solutionGrad_from_cellRepresentative {d : ℕ} [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U)
    (hdom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (aId : IsUniformlyElliptic U (fun _ ↦ 1))
    (f : HilbertVectorL2 U) (F : Vec d → Vec d)
    (hf : f =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (F x)) :
    ∃ v : H10Function U,
      solutionGrad U hdom (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)
        =ᵐ[volume.restrict U] v.grad ∧
      ∀ φ : H10Function U,
        ∫ x in U, vecDot (v.grad x) (φ.grad x) =
          -(∫ x in U, vecDot (F x) (φ.grad x)) := by
  let w := solutionZeroTrace U hdom (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)
  obtain ⟨v, _, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hU w
  have hv : ZeroTraceSobolev.gradient w =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (v.grad x) := by
    rw [← hgrad]
    exact v.toH1Function.coeFn_gradToHilbertVectorL2
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hv, coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)] with x hx h'
    change 0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x = v.grad x
    rw [zero_add, h', hx, HilbertVec.toVec_ofVec]
  · intro φ
    have h := solutionZeroTrace_id_inner hdom aId f (ZeroTraceSobolev.ofH10Function φ)
    rw [ZeroTraceSobolev.gradient_ofH10Function] at h
    change ⟪ZeroTraceSobolev.gradient w, φ.toH1Function.gradToHilbertVectorL2⟫ =
      -⟪f, φ.toH1Function.gradToHilbertVectorL2⟫ at h
    simp only [L2.inner_def] at h
    have hφ := φ.toH1Function.coeFn_gradToHilbertVectorL2
    have equiv (a : HilbertVectorL2 U) (G : Vec d → Vec d)
        (ha : a =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (G x)) :
        (∫ x in U, vecDot (G x) (φ.grad x)) =
          ∫ x in U, ⟪a x, φ.toH1Function.gradToHilbertVectorL2 x⟫ := by
      apply integral_congr_ae
      filter_upwards [ha, hφ] with x hx hφx
      rw [hx, hφx, HilbertVec.inner_def, HilbertVec.toVec_ofVec, hilbertifyVecField,
        HilbertVec.toVec_ofVec]
    rw [equiv _ _ hv, equiv _ _ hf]
    exact h

/-- The continuous representative of the AZ solution gradient for a localized
datum, with both deterministic decay bounds from the proof of Lemma 5.9(a). -/
theorem exists_solutionGrad_id_cellDecay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (b z : Vec d) (S : ℝ), 0 < S →
      let U := axisCube b S
      ∀ (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (aId : IsUniformlyElliptic U (fun _ ↦ 1))
        (f : HilbertVectorL2 U) (G : Fin d → W1pFunction U ∞) (B : ℝ), 0 ≤ B →
      let F : Vec d → Vec d := fun x i ↦ (G i).toFun x
      (f =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (F x)) →
      (∀ᵐ x ∂volume.restrict U, x ∉ cube z 1 → F x = 0) →
      (∀ᵐ x ∂volume.restrict U, ‖HilbertVec.ofVec (F x)‖ +
        ‖matToHilbertOperator d (fun i j ↦ (G i).grad x j)‖ ≤ B) →
      ∃ V : Vec d → Vec d, ContinuousOn V U ∧
        V =ᵐ[volume.restrict U]
          solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f) ∧
        ∀ x ∈ U, ‖HilbertVec.ofVec (V x)‖ ≤ C * B * (1 + euclideanDist x z) ^ (-(d : ℝ)) ∧
          ∀ y ∈ U, let r := euclideanDist x y
            0 < r → r ≤ 1 → ‖HilbertVec.ofVec (V x - V y)‖ ≤
              C * B * (1 + euclideanDist x z) ^ (-(1 + (d : ℝ))) * r * (1 + Real.log r⁻¹) := by
  obtain ⟨C, hC, h⟩ := AnomalousScaling.Prelim.ShellDecay.exists_dirichletShellDecay d
  refine ⟨C, hC, ?_⟩
  intro b z S hS U hU aId f G B hB F hf hloc hsize
  obtain ⟨v, hv, heq⟩ := solutionGrad_from_cellRepresentative
    (isOpenBoundedConvexDomain_axisCube b S) hU aId f F hf
  obtain ⟨V, hc, hae, hb⟩ := h b z S hS v G hloc heq
  refine ⟨V, hc, hae.trans hv.symm, ?_⟩
  have hsize' :
      (eLpNormEssSup (fun x ↦ ‖HilbertVec.ofVec (F x)‖ +
        ‖matToHilbertOperator d (fun i j ↦ (G i).grad x j)‖) (volume.restrict U)).toReal ≤ B := by
    have hle := eLpNormEssSup_le_of_ae_bound (hsize.mono fun _ hx ↦
      (Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_le hx)
    exact ENNReal.toReal_ofReal hB ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  intro x hx
  obtain ⟨hp, hi⟩ := hb x hx
  have hk : ∀ q : ℝ, 0 ≤ (1 + euclideanDist x z) ^ q := fun q ↦
    Real.rpow_nonneg (add_nonneg zero_le_one (euclideanDist_nonneg _ _)) q
  refine ⟨hp.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hC.le) (hk _)
  · intro y hy r hr hr'
    have hl : 0 ≤ Real.log r⁻¹ := Real.log_nonneg (one_le_inv₀ hr |>.2 hr')
    exact (hi y hy hr hr').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hC.le) (hk _)) hr.le)
      (add_nonneg zero_le_one hl))

end AnomalousScaling.Prelim.Shell
