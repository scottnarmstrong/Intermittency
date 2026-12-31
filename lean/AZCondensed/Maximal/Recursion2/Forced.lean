module

public import AZCondensed.Maximal.Recursion2.Transport
public import AZCondensed.Frozen.Defs.solutionFun
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import AZCondensed.Maximal.Recursion2.Homogeneous
import AZCondensed.Prelim.DirichletMap.Boundary
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Separating the zero-trace forcing from the homogeneous trace component. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed.Maximal

variable {d : ℕ} {U : Set (Vec d)}

private theorem fixedForcing_homogeneous_sub {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {u v : H1Function U} {g : VectorL2 U}
    (hu : IsDivFormWeakSolutionOn a U u g) (hv : IsDivFormWeakSolutionOn a U v g) :
    IsDivFormWeakSolutionOn a U (u - v) (0 : Vec d → Vec d) := by
  intro φ
  have hφ := φ.toH1Function.grad_memVectorL2
  have hi (w : H1Function U) :
      Integrable (fun x ↦ vecDot (matVecMul (a x) (w.grad x)) (φ.toH1Function.grad x))
        (volume.restrict U) :=
    integrableOn_vecDot_of_memVectorL2 (DirichletMap.memVectorL2_coeff_mul ha w.grad_memVectorL2) hφ
  have he (x : Vec d) :
      vecDot (matVecMul (a x) ((u - v).grad x)) (φ.toH1Function.grad x) =
        vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) -
          vecDot (matVecMul (a x) (v.grad x)) (φ.toH1Function.grad x) := by
    rw [H1Function.sub_grad]
    change (a x).mulVec (u.grad x - v.grad x) ⬝ᵥ _ = _
    rw [Matrix.mulVec_sub, sub_dotProduct]
    rfl
  simp only [he, integral_sub (hi u) (hi v), hu φ, hv φ, sub_self, Pi.zero_apply, vecDot_zero_left,
    integral_zero, neg_zero]

theorem matrixOperatorNorm_eq_applyMat (A : Mat d) :
    Book.Ch02.matrixOperatorNorm A = ‖HilbertVec.applyMat A‖ := by
  rw [Book.Ch02.matrixOperatorNorm]
  congr 1

private theorem fixedForcing_solution_value_tendsto [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U)
    {J : ℝ} (hJ : 1 ≤ J) {a : Lp (Mat d) 2 (volumeMeasureOn U)}
    {b : ℕ → Lp (Mat d) 2 (volumeMeasureOn U)}
    (ha : IsUniformlyElliptic U a) (hb : ∀ k, IsUniformlyElliptic U (b k))
    (haJ : a ∈ Model.dirichletStratum U J)
    (hbJ : ∀ k, b k ∈ Model.dirichletStratum U J)
    (hab : Tendsto b atTop (𝓝 a)) (g : VectorL2 U) :
    Tendsto (fun k ↦ ZeroTraceSobolev.toL2 (solutionZeroTrace U hU (b k) (hb k) 0 g)) atTop
      (𝓝 (ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha 0 g))) := by
  let q : Model.DirichletData U := (0, g, ⟨a, ha⟩)
  let p (k : ℕ) : Model.DirichletData U := (0, g, ⟨b k, hb k⟩)
  let S := {q : Model.DirichletData U | q.2.2.val ∈ Model.dirichletStratum U J}
  have hp : Tendsto p atTop (𝓝 q) := tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2 hab))
  have hp' : Tendsto p atTop (𝓝[S] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp (Eventually.of_forall hbJ)
  have hc := ((Model.dirichlet_map_borel hU).1 J hJ).2
  have ht := ((hc q haJ).tendsto.comp hp')
  have hv := (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  change Tendsto (fun k ↦ (Model.dirichletAffine hU 0).toScalarL2 +
    ZeroTraceSobolev.toL2 (solutionZeroTrace U hU (b k) (hb k) 0 g)) atTop
    (𝓝 ((Model.dirichletAffine hU 0).toScalarL2 +
      ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha 0 g))) at hv
  simpa only [add_sub_cancel_left] using hv.sub_const (Model.dirichletAffine hU 0).toScalarL2

/-- An H¹-convergent sequence with fixed bounded forcing has representatives
converging at every interior point, even when the common trace is nonaffine. -/
theorem exists_tendsto_forced_representatives_of_inputs [NeZero d]
    (interior :
      ∀ [NeZero d] (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U)
      (j : ℝ) (_hj : 1 ≤ j) (a : CoeffField d) (b : ℕ → CoeffField d)
      (ha : IsUniformlyElliptic U a) (hb : ∀ n, IsUniformlyElliptic U (b n))
      (_haJ : ∀ᵐ x ∂volume.restrict U, Book.Ch02.matrixOperatorNorm (a x) ≤ j ∧
        ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ))
      (_hbJ : ∀ n, ∀ᵐ x ∂volume.restrict U, Book.Ch02.matrixOperatorNorm (b n x) ≤ j ∧
        ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (b n x) ζ))
      (g : VectorL2 U) (_hg : MemLp (fun x ↦ g x) ⊤ (volume.restrict U))
      (ξ : Vec d) (ξ' : ℕ → Vec d) (_hξ : Tendsto ξ' atTop (𝓝 ξ))
      (_hba : Tendsto (fun n ↦ eLpNorm (fun x ↦ Book.Ch02.matrixOperatorNorm (b n x - a x))
        2 (volume.restrict U)) atTop (𝓝 0)),
      let u := solutionFun U hU a ha ξ g
      let u' := fun n ↦ solutionFun U hU (b n) (hb n) (ξ' n) g
      let v := shrinkingAverageLimit u
      let v' := fun n ↦ shrinkingAverageLimit (u' n)
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
        (∀ n, ContinuousOn (v' n) U ∧ v' n =ᵐ[volume.restrict U] u' n) ∧
        TendstoLocallyUniformlyOn v' v atTop U)
    (hU : IsOpen U ∧ Bornology.IsBounded U) (hd : 2 ≤ d)
    {J : ℝ} (hJ : 1 ≤ J) {a : Lp (Mat d) 2 (volumeMeasureOn U)}
    {b : ℕ → Lp (Mat d) 2 (volumeMeasureOn U)}
    (ha : IsUniformlyElliptic U a) (hb : ∀ k, IsUniformlyElliptic U (b k))
    (haJ : a ∈ Model.dirichletStratum U J)
    (hbJ : ∀ k, b k ∈ Model.dirichletStratum U J)
    (hab : Tendsto b atTop (𝓝 a)) {u : H1Function U} {v : ℕ → H1Function U}
    {g : VectorL2 U} (hg : MemLp (fun x ↦ g x) ⊤ (volume.restrict U))
    (hu : IsDivFormWeakSolutionOn a U u g)
    (hv : ∀ k, IsDivFormWeakSolutionOn (b k) U (v k) g)
    (hval : Tendsto (fun k ↦ (v k).toScalarL2) atTop (𝓝 u.toScalarL2)) :
    ∃ (f : Vec d → ℝ) (F : ℕ → Vec d → ℝ),
      ContinuousOn f U ∧ f =ᵐ[volume.restrict U] u.toFun ∧
      (∀ k, ContinuousOn (F k) U ∧ F k =ᵐ[volume.restrict U] (v k).toFun) ∧
      ∀ x ∈ U, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
  obtain ⟨w, hwL, hw⟩ := exists_zeroTrace_forced_solution hU ha g
  choose z hzL hz using fun k ↦ exists_zeroTrace_forced_solution hU (hb k) g
  have ht := fixedForcing_solution_value_tendsto hU hJ ha hb haJ hbJ hab g
  simp_rw [← hzL, ← hwL] at ht
  have hsub (x y : H1Function U) : (x - y).toScalarL2 = x.toScalarL2 - y.toScalarL2 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y, H1Function.toScalarL2_add,
      H1Function.toScalarL2_smul, neg_one_smul, sub_eq_add_neg]
  have hth : Tendsto (fun k ↦ (v k - (z k).toH1Function).toScalarL2) atTop
      (𝓝 (u - w.toH1Function).toScalarL2) := by simpa only [hsub] using hval.sub ht
  obtain ⟨hc, hcae, hcs, hcon⟩ := tendsto_homogeneous_point_values hU.1 hd hJ ha hb haJ hbJ
    (fixedForcing_homogeneous_sub ha hu hw)
    (fun k ↦ fixedForcing_homogeneous_sub (hb k) (hv k) (hz k)) hth
  have hA : ∀ᵐ x ∂volume.restrict U, Book.Ch02.matrixOperatorNorm (a x) ≤ J ∧
      ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ) := by
    simpa only [Model.dirichletStratum, Set.mem_ofPred_eq, matrixOperatorNorm_eq_applyMat] using haJ
  have hB (k : ℕ) : ∀ᵐ x ∂volume.restrict U, Book.Ch02.matrixOperatorNorm (b k x) ≤ J ∧
      ∀ ζ : Vec d, J⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (b k x) ζ) := by
    simpa only [Model.dirichletStratum, Set.mem_ofPred_eq, matrixOperatorNorm_eq_applyMat] using hbJ k
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) := matToHilbertOperator d
  have hba : Tendsto (fun k ↦ eLpNorm (fun x ↦ Book.Ch02.matrixOperatorNorm (b k x - a x))
      2 (volume.restrict U)) atTop (𝓝 0) := by
    have hh : Tendsto (fun k ↦ eLpNorm (fun x ↦ b k x - a x) 2 (volumeMeasureOn U))
        atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hab
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ENNReal.ofReal ‖L‖ * eLpNorm (fun x ↦ b n x - a x) 2 (volumeMeasureOn U))
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hh (Or.inr ENNReal.ofReal_ne_top)) (fun _ ↦ zero_le) fun k ↦ ?_
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    · exact (continuous_norm.comp L.continuous).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (b k)).sub (Lp.aestronglyMeasurable a))
    · filter_upwards [] with x
      rw [matrixOperatorNorm_eq_applyMat, Real.norm_of_nonneg (norm_nonneg _)]
      exact L.le_opNorm _
  obtain ⟨hf, hfae, hfs, hft⟩ := interior U hU J hJ a (fun k ↦ (b k : CoeffField d))
    ha hb hA hB g hg 0 (fun _ ↦ 0) tendsto_const_nhds hba
  have hsol (c : CoeffField d) (he : IsUniformlyElliptic U c)
      (s : H10Function U)
      (hs : s.toH1Function.toScalarL2 = ZeroTraceSobolev.toL2 (solutionZeroTrace U hU c he 0 g)) :
      solutionFun U hU c he 0 g =ᵐ[volume.restrict U] s.toH1Function.toFun := by
    unfold solutionFun
    rw [← hs]
    filter_upwards [s.toH1Function.coeFn_toScalarL2] with x hx
    simpa only [vecDot_zero_left, zero_add] using hx
  let f := shrinkingAverageLimit (u - w.toH1Function).toFun + shrinkingAverageLimit (solutionFun U hU a ha 0 g)
  let F (k : ℕ) := shrinkingAverageLimit (v k - (z k).toH1Function).toFun +
    shrinkingAverageLimit (solutionFun U hU (b k) (hb k) 0 g)
  have heq {u w : H1Function U} {s t : Vec d → ℝ}
      (hs : s =ᵐ[volume.restrict U] (u - w).toFun)
      (ht : t =ᵐ[volume.restrict U] w.toFun) : s + t =ᵐ[volume.restrict U] u.toFun := by
    filter_upwards [hs, ht] with x hx hy
    simp only [Pi.add_apply, hx, hy, H1Function.sub_toFun, sub_add_cancel]
  exact ⟨f, F, hc.add hf, heq hcae (hfae.trans (hsol a ha w hwL)),
    fun k ↦ ⟨(hcs k).1.add (hfs k).1, heq (hcs k).2 ((hfs k).2.trans (hsol (b k) (hb k) (z k) (hzL k)))⟩,
    fun x hx ↦ (hcon x hx).add (hft.tendsto_at hx)⟩

end AZCondensed.Maximal
