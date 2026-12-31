module

public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.FluctuationTail
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Shell.CellSolution
import AnomalousScaling.Prelim.Shell.Solution
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit

/-! # The solution with the fluctuation as forcing

Section 11, Step 6c. The Dirichlet solution `ψ` of `-σ Δψ = ∇·(∑ (ω_k - m_k) ξ)` on the cube of the block has
the gradient `σ⁻¹ ∑ (Ψ_k - Ψ(m_k)) ξ`. If the normalized `L²` norms of the columns of this sum are at most `t`
on `□_l` and `□_v`, then the oscillation of `ψ` on `□_l`, its slope on `□_v` and its excess there are at most
`C t |ξ| / σ`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The Cauchy–Schwarz inequality for the columns of a matrix. -/
theorem vecNormSq_matVecMul_le (B : Mat d) (ξ : Vec d) :
    vecNormSq (matVecMul B ξ) ≤ vecNormSq ξ * ∑ a, vecNormSq (matVecMul B (Pi.single a 1)) := by
  have h1 (a : Fin d) : vecNormSq (matVecMul B (Pi.single a 1)) = ∑ i, B i a ^ 2 := by
    have h : matVecMul B (Pi.single a 1) = fun i ↦ B i a := Matrix.mulVec_single_one B a
    rw [h]
    simp only [vecNormSq, vecDot, sq]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  change ∑ i, matVecMul B ξ i * matVecMul B ξ i ≤ _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ B i a) (fun a ↦ ξ a)
  have h3 : vecNormSq ξ = ∑ a, ξ a ^ 2 := by simp only [vecNormSq, vecDot, sq]
  rw [h3, mul_comm (∑ a, ξ a ^ 2)]
  simpa only [matVecMul, sq] using h2

/-- The gradient of the Dirichlet solution with the fluctuation as forcing. -/
theorem grad_eq_blockFluctuation {l : ℤ} {s : Finset ℤ} {m ω : ℤ → ShellField d} {ξ : Vec d} {σ : ℝ}
    (hσ : 0 < σ) (ψ : H10Function (cube (0 : Vec d) l))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
      fun x ↦ matVecMul (∑ k ∈ s, (ω k x - m k x)) ξ) :
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) l),
      ψ.toH1Function.grad x = σ⁻¹ • matVecMul (blockFluctuation l s m ω x) ξ := by
  have hU := cube_isDomain (0 : Vec d) l
  let F (x : Vec d) : Vec d := matVecMul (∑ k ∈ s, (ω k x - m k x)) ξ
  have hFx (x : Vec d) : F x = ∑ k ∈ s, (matVecMul (ω k x) ξ - matVecMul (m k x) ξ) := by
    change Matrix.mulVec _ _ = _
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ Matrix.sub_mulVec _ _ _
  let f : HilbertVectorL2 (cube (0 : Vec d) l) :=
    ∑ k ∈ s, (oneShellForcing hU.2.1 (ω k) ξ - oneShellForcing hU.2.1 (m k) ξ)
  have hf : f =ᵐ[volume.restrict (cube (0 : Vec d) l)] fun x ↦ HilbertVec.ofVec (F x) := by
    have h1 (k : ℤ) := (Lp.coeFn_sub (oneShellForcing hU.2.1 (ω k) ξ)
      (oneShellForcing hU.2.1 (m k) ξ)).trans ((coeFn_oneShellForcing hU.2.1 (ω k) ξ).sub
        (coeFn_oneShellForcing hU.2.1 (m k) ξ))
    filter_upwards [Lp.coeFn_finsetSum s fun k ↦ oneShellForcing hU.2.1 (ω k) ξ -
      oneShellForcing hU.2.1 (m k) ξ, ae_all_iff.2 h1] with x h2 h3
    refine h2.trans ?_
    rw [Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ h3 k]
    rw [hFx]
    refine Eq.trans ?_ (map_sum (HilbertVec.ofVecL d) _ s).symm
    exact Finset.sum_congr rfl fun k _ ↦ ((HilbertVec.ofVecL d).map_sub _ _).symm
  obtain ⟨T, -, hT⟩ := AnomalousScaling.Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hU
    (isUniformlyElliptic_one _)
  have hTf : T f = ∑ k ∈ s, (oneShellGrad hU (ω k) ξ - oneShellGrad hU (m k) ξ) := by
    simp only [f, map_sum, map_sub]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· - ·) (hT _) (hT _)
  obtain ⟨v, hv, hw⟩ := AnomalousScaling.Prelim.Shell.solutionGrad_from_cellRepresentative
    (compare_cube_domain (0 : Vec d) l).1 hU (isUniformlyElliptic_one _) f F hf
  have hvB : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) l), v.toH1Function.grad x =
      matVecMul (blockFluctuation l s m ω x) ξ := by
    have h1 := blockFluctuation_mulVec_ae l s m ω ξ
    rw [← hTf, hT] at h1
    filter_upwards [hv, coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (solutionZeroTrace _ hU (fun _ ↦ 1) (isUniformlyElliptic_one _) 0
        (hilbertVectorL2ToVectorL2 f))), h1] with x h2 h3 h4
    rw [h4, HilbertVec.toVec_ofVec] at h3
    rw [← h3]
    refine h2.symm.trans ?_
    exact zero_add _
  have hF : MemVectorL2 (cube (0 : Vec d) l) F := by
    have h : F = fun x ↦ ∑ k ∈ s, (matVecMul (ω k x) ξ - matVecMul (m k x) ξ) := funext hFx
    rw [h]
    exact memLp_finsetSum _ fun k _ ↦ (memVectorL2_oneShellForcing hU.2.1 (ω k) ξ).sub
      (memVectorL2_oneShellForcing hU.2.1 (m k) ξ)
  let w : H10Function (cube (0 : Vec d) l) := σ • ψ + (-1 : ℝ) • v
  have hw0 : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) (cube (0 : Vec d) l)
      (σ • ψ.toH1Function + (-1 : ℝ) • v.toH1Function) (F + (-1 : ℝ) • F) := by
    refine laplacian_add hF (hF.const_smul (-1 : ℝ)) (fun φ ↦ ?_) fun φ ↦ ?_
    · have h := hψ φ
      rw [laplacian_pairing] at h ⊢
      rw [one_mul, ← h, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact vecDot_smul_left _ _ _
    · rw [laplacian_pairing, one_mul]
      have h1 (V W : Vec d → Vec d) : (∫ x in cube (0 : Vec d) l, vecDot ((-1 : ℝ) • V x) (W x)) =
          -1 * ∫ x in cube (0 : Vec d) l, vecDot (V x) (W x) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ vecDot_smul_left _ _ _)
      refine (h1 _ _).trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg (h1 F φ.toH1Function.grad)).symm
      rw [hw φ]
      ring
  have h0 := dirichlet_grad_bound one_pos (hF.add (hF.const_smul (-1 : ℝ))) w hw0
  have hwz : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) l), w.toH1Function.grad x = 0 := by
    have hz : (fun x ↦ vecNorm ((F + (-1 : ℝ) • F) x)) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, neg_one_smul, add_neg_cancel]
      have h := Algsuperdiff.Section5.Support.vecNorm_smul (0 : ℝ) (0 : Vec d)
      rwa [zero_smul, abs_zero, zero_mul] at h
    have h1 : normalizedL2On (cube (0 : Vec d) l) (fun x ↦ vecNorm (w.toH1Function.grad x)) = 0 := by
      refine le_antisymm (h0.trans_eq ?_) (normalizedL2On_nonneg _ _)
      rw [hz]
      simp [normalizedL2On, volumeAverage]
    have hvol := (isBox_cube (0 : Vec d) l).volume_toReal_pos
    have hm : MemLp (fun x ↦ vecNorm (w.toH1Function.grad x)) 2
        (volume.restrict (cube (0 : Vec d) l)) :=
      (memHilbertVectorL2_hilbertifyVecField w.toH1Function.grad_memVectorL2).norm
    have h2 : ∫ x in cube (0 : Vec d) l, vecNorm (w.toH1Function.grad x) ^ 2 = 0 := by
      have h3 := (Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.2 hvol.le)
        (integral_nonneg fun x ↦ sq_nonneg _))).1 h1
      exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero hvol.ne')
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hm.integrable_sq).1 h2]
      with x hx
    have h3 := (pow_eq_zero_iff two_ne_zero).1 hx
    funext i
    exact abs_nonpos_iff.1 ((compare_abs_le_vecNorm _ i).trans_eq h3)
  filter_upwards [hwz, hvB] with x h1 h2
  have h3 : σ • ψ.toH1Function.grad x + (-1 : ℝ) • v.toH1Function.grad x = 0 := h1
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
  rw [← h2, ← h3, inv_smul_smul₀ hσ.ne']

/-- The averaged square of the columns of the fluctuation is finite. -/
theorem integrable_blockFluctuation (l : ℤ) (s : Finset ℤ) (m ω : ℤ → ShellField d) (ξ : Vec d) :
    Integrable (fun x ↦ vecNormSq (matVecMul (blockFluctuation l s m ω x) ξ))
      (volume.restrict (cube (0 : Vec d) l)) := by
  have h := ((Lp.memLp _).ae_eq (blockFluctuation_mulVec_ae l s m ω ξ)).integrable_norm_pow two_ne_zero
  refine h.congr (.of_forall fun x ↦ ?_)
  change ‖HilbertVec.ofVec (matVecMul (blockFluctuation l s m ω x) ξ)‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  rfl

/-- The averaged square of the gradient of the solution, from those of the columns. -/
theorem normalizedL2On_grad_le {l : ℤ} {s : Finset ℤ} {m ω : ℤ → ShellField d} {ξ : Vec d} {σ : ℝ}
    (hσ : 0 < σ) (ψ : H10Function (cube (0 : Vec d) l))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
      fun x ↦ matVecMul (∑ k ∈ s, (ω k x - m k x)) ξ) {D : Set (Vec d)} (hD : D ⊆ cube (0 : Vec d) l)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ a, Real.sqrt (volumeAverage D fun x ↦
      vecNormSq (matVecMul (blockFluctuation l s m ω x) (Pi.single a 1))) ≤ t) :
    normalizedL2On D (fun x ↦ vecNorm (ψ.toH1Function.grad x)) ≤ σ⁻¹ * (d * t * vecNorm ξ) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hi (a : Fin d) := (integrable_blockFluctuation l s m ω (Pi.single a 1)).mono_measure
    (Measure.restrict_mono hD le_rfl)
  have hsq (a : Fin d) : volumeAverage D (fun x ↦
      vecNormSq (matVecMul (blockFluctuation l s m ω x) (Pi.single a 1))) ≤ t ^ 2 :=
    (Real.sqrt_le_left ht).1 (h a)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (inv_nonneg.2 hσ.le)
    (mul_nonneg (by positivity) (vecNorm_nonneg _)), ?_⟩
  have hae := ae_restrict_of_ae_restrict_of_subset hD (grad_eq_blockFluctuation hσ ψ hψ)
  have hle : volumeAverage D (fun x ↦ vecNorm (ψ.toH1Function.grad x) ^ 2) ≤
      (σ⁻¹ ^ 2 * vecNormSq ξ) * ∑ a, volumeAverage D (fun x ↦
        vecNormSq (matVecMul (blockFluctuation l s m ω x) (Pi.single a 1))) := by
    simp only [volumeAverage]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun a _ ↦ hi a, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_of_le_of_eq (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_finsetSum _ fun a _ ↦ hi a).const_mul _) (hae.mono fun x hx ↦ ?_))
      (integral_const_mul _ _)) (inv_nonneg.2 ENNReal.toReal_nonneg)
    change vecNorm (ψ.toH1Function.grad x) ^ 2 ≤ _
    rw [hx, Algsuperdiff.Section5.Support.vecNorm_smul, mul_pow, sq_abs, vecNorm_sq_eq_vecNormSq]
    refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
    exact mul_le_mul_of_nonneg_left (vecNormSq_matVecMul_le _ _) (sq_nonneg _)
  refine hle.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hsq a)
    (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← vecNorm_sq_eq_vecNormSq]
  have h1 : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ hd two_ne_zero
  have h2 : 0 ≤ σ⁻¹ ^ 2 * vecNorm ξ ^ 2 * t ^ 2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h1 h2]

/-- **The deterministic part of the fluctuation estimate.** Small columns of the fluctuation on
`□_l` and `□_v` give a small oscillation of the solution on `□_l` and a small slope and excess on
`□_v`. -/
theorem exists_fluctuation_solution_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l v : ℤ) (hv : v ≤ l) (s : Finset ℤ) (m ω : ℤ → ShellField d) (σ t : ℝ),
      0 < σ → 0 ≤ t → (∀ a, ∀ D ∈ ({cube (0 : Vec d) l, cube (0 : Vec d) v} : Set (Set (Vec d))),
        Real.sqrt (volumeAverage D fun x ↦
          vecNormSq (matVecMul (blockFluctuation l s m ω x) (Pi.single a 1))) ≤ t) →
      ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) l)),
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
          (fun x ↦ matVecMul (∑ k ∈ s, (ω k x - m k x)) ξ) →
        let u := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1
          (chainA_cube_subset (0 : Vec d) hv)
        cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun +
          vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
            (u.memL2.toLp u.toFun)) +
          affineExcessScaled v (cube (0 : Vec d) v) u.toFun ≤ C * (σ⁻¹ * t * vecNorm ξ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_cubeOscillation_le_grad d
  obtain ⟨C₂, hC₂, h₂⟩ := exists_affineFit_le_grad d
  refine ⟨(C₁ + C₂) * d, by positivity, fun l v hv s m ω σ t hσ ht h ξ ψ hψ ↦ ?_⟩
  intro u
  have g₁ := normalizedL2On_grad_le hσ ψ hψ subset_rfl ht fun a ↦ h a _ (.inl rfl)
  have g₂ := normalizedL2On_grad_le hσ ψ hψ (chainA_cube_subset (0 : Vec d) hv) ht
    fun a ↦ h a _ (.inr rfl)
  have e₁ := (h₁ 0 l ψ.toH1Function).trans (mul_le_mul_of_nonneg_left g₁ hC₁)
  have e₂ := (h₂ 0 v u).trans (mul_le_mul_of_nonneg_left g₂ hC₂)
  rw [add_assoc]
  refine (add_le_add e₁ e₂).trans_eq ?_
  ring

end QuenchedIntermittency.OrderTiltEvent
