module

public import AZCondensed.Prelim.Necas.SineTrace
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Sine basis of the zero-trace Sobolev graph

The scalar sine basis is also complete for the value-gradient graph, after
normalization by the graph norm. The eigenfunction identity follows by testing
against the compactly supported approximants of a zero-trace function.

Adapted from `AnomalousScaling/Prelim/Shared/SineH2.lean`. -/

public section

open MeasureTheory Homogenization Real Set Filter DivergenceFormProcess.Form
open scoped InnerProductSpace Topology Pointwise

namespace AZCondensed.Necas

variable {d : ℕ} {a : Vec d} {L : ℝ}

@[expose] noncomputable def sineLambda (L : ℝ) (k : Fin d → ℕ) : ℝ :=
  ∑ i, sineFreq L k i ^ 2

theorem sineLambda_nonneg (L : ℝ) (k : Fin d → ℕ) : 0 ≤ sineLambda L k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sineLambda_pos [NeZero d] (hL : 0 < L) (k : Fin d → ℕ) : 0 < sineLambda L k := by
  have hw : ∀ i, 0 < sineFreq L k i := fun i => by unfold sineFreq; positivity
  exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hw i)) ⟨0, Finset.mem_univ _⟩

private theorem tendsto_integral_mul_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {F₀ g : α → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hF₀ : MemLp F₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - F₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * F₀ x ∂μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF F₀ hF₀).2 h
  simpa only [inner_toLp_eq_integral_mul] using
    (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℝ) hLp

theorem sineMode_twice (k : Fin d → ℕ) (j : Fin d) (x : Vec d) :
    sineMode a L (Pi.single j 1 + Pi.single j 1) k x = -sineMode a L 0 k x := by
  simp only [sineMode]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← neg_mul]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Nat.cast_zero, zero_mul, add_zero,
      ← sin_add_pi]
    congr 1
    push_cast
    ring
  · exact Finset.prod_congr rfl fun i hi => by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]

/-- The eigenvalue relation for each differentiated sine coordinate. -/
theorem integral_sineMode_mul_grad (u : H10Function (axisCube a L)) (k : Fin d → ℕ) (j : Fin d) :
    ∫ x in axisCube a L, sineMode a L (Pi.single j 1) k x * u.grad x j =
      sineFreq L k j * ∫ x in axisCube a L, sineMode a L 0 k x * u.toFun x := by
  set G : Vec d → ℝ := sineMode a L (Pi.single j 1) k with hG
  have hGsm : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_sineMode a L _ k
  have hGD : ∀ x, fderiv ℝ G x (basisVec j) = -(sineFreq L k j * sineMode a L 0 k x) := by
    intro x
    rw [hG, fderiv_sineMode, sineMode_twice, mul_neg]
  have happ : ∀ n, ∫ x in axisCube a L, G x * fderiv ℝ (u.approx n) x (basisVec j) =
      ∫ x in axisCube a L, (sineFreq L k j * sineMode a L 0 k x) * u.approx n x := by
    intro n
    have h := HasWeakGradientOn.of_contDiff (U := axisCube a L) (hGsm.of_le (by simp)) j
      (u.approx n) (u.approx_smooth n) (u.approx_hasCompactSupport n) (u.approx_support_subset n)
    rw [h, ← integral_neg]
    simp only [hGD, neg_mul, neg_neg]
  have hGmem : MemLp G 2 (volume.restrict (axisCube a L)) := memLp_sineMode a L _ k
  have hlim₁ := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n => ((((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((u.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basisVec j))).restrict _)
    (u.toH1Function.gradMemL2 j) hGmem (u.tendsto_approx_grad j)
  have hlim₂ := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n => ((u.approx_smooth n).continuous.memLp_of_hasCompactSupport
      (u.approx_hasCompactSupport n)).restrict _)
    u.toH1Function.memL2 ((memLp_sineMode a L 0 k).const_mul (sineFreq L k j)) u.tendsto_approx
  simp only [happ] at hlim₁
  rw [hG, tendsto_nhds_unique hlim₁ hlim₂]
  simp only [mul_assoc, integral_const_mul]

@[expose] noncomputable def sineGraphMode (hL : 0 < L) (k : Fin d → ℕ) :
    ZeroTraceSobolev (axisCube a L) := ZeroTraceSobolev.ofH10Function (sineH10 hL k)

private theorem inner_sineGraphMode (hL : 0 < L) (k : Fin d → ℕ) (u : H10Function (axisCube a L)) :
    ⟪sineGraphMode hL k, ZeroTraceSobolev.ofH10Function u⟫_ℝ =
      (1 + sineLambda L k) * ∫ x in axisCube a L, sineMode a L 0 k x * u.toFun x := by
  let w := sineH10 (a := a) hL k
  change ⟪(ZeroTraceSobolev.ofH10Function w).1, (ZeroTraceSobolev.ofH10Function u).1⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  change ⟪w.toH1Function.toScalarL2, u.toH1Function.toScalarL2⟫_ℝ +
    ⟪w.toH1Function.gradToHilbertVectorL2, u.toH1Function.gradToHilbertVectorL2⟫_ℝ = _
  rw [H1Function.toScalarL2, H1Function.toScalarL2, Homogenization.toScalarL2,
    Homogenization.toScalarL2, inner_toLp_eq_integral_mul, H1Function.gradToHilbertVectorL2,
    H1Function.gradToHilbertVectorL2, inner_toHilbertVectorL2OfVecField_eq_integral]
  simp only [w, sineH10_toFun, sineH10_grad, vecDot]
  rw [integral_finsetSum]
  · have hs : ∑ j, ∫ x in axisCube a L,
        sineFreq L k j * sineMode a L (Pi.single j 1) k x * u.grad x j =
        ∑ j, sineFreq L k j ^ 2 * ∫ x in axisCube a L, sineMode a L 0 k x * u.toFun x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_assoc, integral_const_mul, integral_sineMode_mul_grad]
      ring
    rw [hs, ← Finset.sum_mul, sineLambda]
    ring
  · intro j _
    exact ((memLp_sineMode a L (Pi.single j 1) k).const_mul _).integrable_mul (u.gradMemL2 j)

/-- A graph-normalized sine eigenfunction. -/
@[expose] noncomputable def sineGraphUnit (hL : 0 < L) (k : Fin d → ℕ) :
    ZeroTraceSobolev (axisCube a L) :=
  (√((L / 2) ^ d * (1 + sineLambda L k)))⁻¹ • sineGraphMode hL k

private theorem sineGraphUnit_orthonormal (hL : 0 < L) :
    Orthonormal ℝ (sineGraphUnit (a := a) hL) := by
  classical
  rw [orthonormal_iff_ite]
  intro k k'
  simp only [sineGraphUnit, real_inner_smul_left, real_inner_smul_right]
  rw [show sineGraphMode (a := a) hL k' = ZeroTraceSobolev.ofH10Function (sineH10 hL k') from rfl,
    inner_sineGraphMode, sineH10_toFun,
    integral_sineMode_mul_sineMode a L hL]
  by_cases h : k = k'
  · subst k'
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hp : 0 < (L / 2) ^ d * (1 + sineLambda L k) := by
      exact mul_pos (pow_pos (half_pos hL) _) (by linarith [sineLambda_nonneg L k])
    rw [← mul_assoc, ← mul_inv, mul_self_sqrt hp.le, mul_comm (1 + sineLambda L k)]
    exact inv_mul_cancel₀ hp.ne'
  · simp [h]

/-- The Dirichlet sine modes form a Hilbert basis for the value-gradient graph. -/
noncomputable def sineGraphBasis [NeZero d] (hL : 0 < L) :
    HilbertBasis (Fin d → ℕ) ℝ (ZeroTraceSobolev (axisCube a L)) :=
  HilbertBasis.mkOfOrthogonalEqBot (sineGraphUnit_orthonormal hL) <| by
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨v, hv, hg⟩ := u.exists_h10Function (isOpenBoundedConvexDomain_axisCube a L)
    have he : ZeroTraceSobolev.ofH10Function v = u := ZeroTraceSobolev.ext hv hg
    have h : ∀ k, ∫ x in axisCube a L, sineMode a L 0 k x * v.toFun x = 0 := by
      intro k
      have hk : ⟪sineGraphUnit hL k, u⟫_ℝ = 0 :=
        hu _ (Submodule.subset_span (mem_range_self k))
      rw [← he, sineGraphUnit, real_inner_smul_left, inner_sineGraphMode] at hk
      have hp : 0 < 1 + sineLambda L k := by linarith [sineLambda_nonneg L k]
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left
        (inv_ne_zero (sqrt_ne_zero'.2 (mul_pos (pow_pos (half_pos hL) _) hp))))).resolve_left hp.ne'
    have hval : v.toH1Function.toScalarL2 = 0 := by
      apply (sineHilbertBasis a L hL).repr.injective
      ext k
      simp only [HilbertBasis.repr_apply_apply, coe_sineHilbertBasis, inner_zero_right]
      rw [H1Function.toScalarL2, Homogenization.toScalarL2, inner_sineLp_toLp, h k, mul_zero]
    have hv0 : v.toFun =ᵐ[volume.restrict (axisCube a L)] 0 := by
      have hx := v.toH1Function.coeFn_toScalarL2
      rw [hval] at hx
      exact hx.symm.trans (Lp.coeFn_zero _ _ _)
    have hg0 := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq (isOpen_axisCube a L)
      (v := (0 : H1Function (axisCube a L))) hv0
    apply ZeroTraceSobolev.ext
    · simpa only [map_zero, ← hv] using hval
    · rw [map_zero, ← hg]
      apply Lp.ext
      filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2, hg0,
        Lp.coeFn_zero (HilbertVec d) 2 (volumeMeasureOn (axisCube a L))] with x hx hxe hz
      rw [hx, hz]
      simpa [hilbertifyVecField] using congrArg HilbertVec.ofVec hxe

@[simp] theorem coe_sineGraphBasis [NeZero d] (hL : 0 < L) :
    ⇑(sineGraphBasis (a := a) hL) = sineGraphUnit hL :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end AZCondensed.Necas
