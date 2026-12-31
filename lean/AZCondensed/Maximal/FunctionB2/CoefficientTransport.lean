module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section5.Support.FieldSolutionMap
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Maximal.Recursion2.Transport
import AZCondensed.Maximal.Recursion2.Forced
import AZCondensed.Model.Meas.Dirichlet
import AZCondensed.Model.Meas.Pullback
import AZCondensed.Prelim.Interior.Convergence
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Topology.ContinuousMap.Compact
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Mathlib.Analysis.Matrix.Normed

/-! Continuity of interior values as a fixed solution pair is transported through
the continuous scalar-skew coefficient fields. -/

public section

open MeasureTheory Homogenization Filter Set DivergenceFormProcess.Form
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed.Maximal

variable {d : ℕ}

theorem exists_transported_pair_interior_limits [NeZero d] (hd : 2 ≤ d)
    (y : Vec d) (j : ℤ) {ν : ℝ} (hν : 0 < ν)
    (a : Option ℕ → ↥(ellipticCube ν y j))
    (ht : Tendsto (fun k : ℕ ↦ a (some k)) atTop (𝓝 (a none))) :
    let U := cube y j
    let A (i : Option ℕ) := extendCoeff y j (a i).1
    ∀ (u : H1Function U) (g : VectorL2 U), MemLp (fun x ↦ g x) ⊤ (volume.restrict U) →
      IsDivFormWeakSolutionOn (A none) U u g →
      ∃ v : ℕ → H1Function U,
        (∀ k, IsDivFormWeakSolutionOn (A (some k)) U (v k) g) ∧
        Tendsto (fun k ↦ (v k).toScalarL2) atTop (𝓝 u.toScalarL2) ∧
        Tendsto (fun k ↦ (v k).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) ∧
        ContinuousOn (shrinkingAverageLimit u.toFun) U ∧
        (shrinkingAverageLimit u.toFun) =ᵐ[volume.restrict U] u.toFun ∧
        (∀ k, ContinuousOn (shrinkingAverageLimit (v k).toFun) U ∧
          (shrinkingAverageLimit (v k).toFun) =ᵐ[volume.restrict U] (v k).toFun) ∧
        ∀ x ∈ U, Tendsto (fun k ↦ shrinkingAverageLimit (v k).toFun x) atTop
          (𝓝 (shrinkingAverageLimit u.toFun x)) := by
  intro U A u g hg hu
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain y j).1, (Model.cube_isDomain y j).2.1⟩
  have hne : U.Nonempty := ⟨y, Prelim.mem_cube_iff_coord.2 fun i ↦ by
    rw [sub_self, abs_zero]; positivity⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let B (i : Option ℕ) := (a i).1
  have hB : Tendsto (fun k : ℕ ↦ B (some k)) atTop (𝓝 (B none)) :=
    (continuous_subtype_val.tendsto _).comp ht
  have hcont (i : Option ℕ) : Continuous (A i) := continuous_extendCoeff y j (B i)
  have hsym (i : Option ℕ) (x : Vec d) : symmPart (A i x) = ν • (1 : Mat d) :=
    (a i).2 _
  have hell (i : Option ℕ) : IsUniformlyElliptic U (A i) :=
    Model.uniformlyElliptic_of_continuous_scalar_symm hU.2 hν (hcont i) (hsym i)
  have hmem (i : Option ℕ) : MemLp (A i) 2 (volumeMeasureOn U) :=
    Model.continuous_memLp_cube (hcont i) y j
  let P (i : Option ℕ) := (hmem i).toLp (A i)
  have hae (i : Option ℕ) : (P i : CoeffField d) =ᵐ[volume.restrict U] A i :=
    (hmem i).coeFn_toLp
  have hnorm (i k : Option ℕ) (x : Vec d) : ‖A i x - A k x‖ ≤ dist (B i) (B k) := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := B i) (g := B k) ⟨clampTo y j x, clampTo_mem y j x⟩
  have hdist := tendsto_iff_dist_tendsto_zero.mp hB
  have hlp : Tendsto (fun k : ℕ ↦ P (some k)) atTop (𝓝 (P none)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have H := hdist.mul_const
      ((measureUnivNNReal (volumeMeasureOn U) : ℝ) ^ (2 : ENNReal).toReal⁻¹)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa only [zero_mul] using H)
    rw [mul_comm]
    apply Lp.norm_le_of_ae_bound (dist_nonneg : 0 ≤ dist (B (some k)) (B none))
    filter_upwards [Lp.coeFn_sub (P (some k)) (P none), hae (some k), hae none] with x hx h1 h0
    rw [hx, Pi.sub_apply, h1, h0]
    exact hnorm (some k) none x
  let Z : C(closedCubeAt y j, Mat d) := ContinuousMap.const _ 0
  have hbounded := Metric.isBounded_range_of_tendsto _ hB
  obtain ⟨K, hK⟩ := hbounded.subset_closedBall Z
  let C := max K (dist (B none) Z)
  have hC (i : Option ℕ) : dist (B i) Z ≤ C := by
    cases i with
    | none => exact le_max_right _ _
    | some k => exact (hK ⟨k, rfl⟩).trans (le_max_left _ _)
  let J : ℝ := max 1 (max ν⁻¹ ((d : ℝ) ^ 2 * C))
  have hJ : 1 ≤ J := le_max_left _ _
  have hstratum (i : Option ℕ) : P i ∈ Model.dirichletStratum U J := by
    have hν' : J⁻¹ ≤ ν := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hν)
        ((le_max_left ν⁻¹ _).trans (le_max_right 1 _))
    filter_upwards [hae i] with x hx
    refine ⟨?_, fun ξ ↦ ?_⟩
    · rw [hx, ← matrixOperatorNorm_eq_applyMat]
      have hAC : ‖A i x‖ ≤ C := by
        rw [← dist_zero_right]
        exact (ContinuousMap.dist_apply_le_dist (f := B i) (g := Z)
          ⟨clampTo y j x, clampTo_mem y j x⟩).trans (hC i)
      calc
        _ ≤ ∑ t : Fin d × Fin d, |A i x t.1 t.2| :=
          Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _
        _ ≤ ∑ _t : Fin d × Fin d, C := Finset.sum_le_sum fun t _ ↦
          ((Matrix.norm_le_iff (norm_nonneg _) (A := A i x)).1 le_rfl t.1 t.2).trans hAC
        _ = (d : ℝ) ^ 2 * C := by simp [Fintype.card_prod, Nat.cast_mul, pow_two]
        _ ≤ J := (le_max_right ν⁻¹ _).trans (le_max_right 1 _)
    · rw [hx, ← vecDot_matVecMul_symmPart, hsym, smul_matVecMul, vecDot_smul_right]
      change _ ≤ ν * vecDot ξ ((1 : Mat d).mulVec ξ)
      rw [Matrix.one_mulVec]
      exact mul_le_mul_of_nonneg_right hν' (vecNormSq_nonneg _)
  have hEll (i : Option ℕ) : IsUniformlyElliptic U (P i) :=
    Model.uniformlyElliptic_of_ae_eq (hae i).symm (hell i)
  have hweak (i : Option ℕ) (w : H1Function U) :
      IsDivFormWeakSolutionOn (P i) U w g ↔ IsDivFormWeakSolutionOn (A i) U w g := by
    have he (φ : H10Function U) :
        (∫ x in U, vecDot (matVecMul (P i x) (w.grad x)) (φ.toH1Function.grad x)) =
          ∫ x in U, vecDot (matVecMul (A i x) (w.grad x)) (φ.toH1Function.grad x) :=
      integral_congr_ae ((hae i).mono fun x hx ↦
        congrArg (fun b : Mat d ↦ vecDot (matVecMul b (w.grad x)) (φ.toH1Function.grad x)) hx)
    exact ⟨fun h φ ↦ (he φ).symm.trans (h φ), fun h φ ↦ (he φ).trans (h φ)⟩
  obtain ⟨v, hv, hval, hgrad⟩ := exists_tendsto_transported_pair hU hne hJ
    (hEll none) (fun k ↦ hEll (some k)) (hstratum none) (fun k ↦ hstratum (some k))
    hlp ((hweak none u).2 hu)
  have hvweak (k : ℕ) := (hweak (some k) (v k)).1 (hv k)
  have hunif : TendstoLocallyUniformlyOn (fun k : ℕ ↦ A (some k)) (A none) atTop U := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hdist.eventually_lt_const hε] with k hk x _
    rw [dist_comm, dist_eq_norm]
    exact (hnorm (some k) none x).trans_lt hk
  let V : Option ℕ → H1Function U := fun i ↦ i.elim u v
  let G (x : Vec d) := HilbertVec.ofVec (g x)
  have hG : MemLp G ⊤ (volume.restrict U) :=
    (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap.comp_memLp' hg
  have hEq (i : Option ℕ) :
      IsMatrixDivFormWeakSolutionZerothOrderOn (A i) U (V i) 0 (fun x ↦ (G x).toVec) := by
    intro φ
    cases i with
    | none => simpa only [V, G, Option.elim_none, Option.elim_some, HilbertVec.toVec_ofVec, Pi.zero_apply, zero_mul,
        integral_zero, zero_sub] using hu φ
    | some k => simpa only [V, G, Option.elim_none, Option.elim_some, HilbertVec.toVec_ofVec, Pi.zero_apply, zero_mul,
        integral_zero, zero_sub] using hvweak k φ
  obtain ⟨hrep, hlim⟩ := Prelim.weakSolution_tendsto_locallyUniformlyOn_of_continuous
    hd hU.1 hν A hcont hsym hunif V G hG hEq hval hgrad
  let f (i : Option ℕ) := ballAverageLimit (U.indicator (V i).toFun)
  have hrepEq (i : Option ℕ) : EqOn (shrinkingAverageLimit (V i).toFun) (f i) U := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 hU.1 x hx
    have hb := (euclideanBall_subset_metricBall hs).trans hsub
    exact shrinkingAverageLimit_eq_of_local hs ((hrep i).1.mono hb)
      (ae_restrict_of_ae_restrict_of_subset hb (hrep i).2)
  have hcont' (i : Option ℕ) : ContinuousOn (shrinkingAverageLimit (V i).toFun) U :=
    (hrep i).1.congr (hrepEq i)
  have hae' (i : Option ℕ) : shrinkingAverageLimit (V i).toFun =ᵐ[volume.restrict U] (V i).toFun := by
    filter_upwards [ae_restrict_mem hU.1.measurableSet, (hrep i).2] with x hx hfx
    exact (hrepEq i hx).trans hfx
  refine ⟨v, hvweak, hval, hgrad, hcont' none, hae' none, fun k ↦ ⟨hcont' (some k), hae' (some k)⟩, ?_⟩
  intro x hx
  have he : (fun k ↦ shrinkingAverageLimit (v k).toFun x) = fun k ↦ f (some k) x :=
    funext fun k ↦ hrepEq (some k) hx
  rw [he, show shrinkingAverageLimit u.toFun x = f none x from hrepEq none hx]
  exact hlim.tendsto_at hx

end AZCondensed.Maximal
