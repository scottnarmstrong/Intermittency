module

public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockScales
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.MeanResponse
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField

/-! # The mean and the fluctuation of the shells of a block

Section 11, Step 6e (`12-order.tex:329, 341`): the shells of the range `(r_j, l_j]` are the sum of
the mean fields of the active shells and of the centred shells, and the response to the centred
shells is bounded by (e.ord6.fluc).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ}

/-- Under the tilted law the shells which are not tilted have mean zero. -/
theorem shellTilt_mean_eq_zero [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    {γ : ℝ} (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (r : ℕ)
    (hr : Real.sqrt d ≤ 3 ^ r) (I : Finset ℤ) {K : ℝ} (hK : 0 ≤ K) {mean : ℤ → ShellField d}
    (hmean : ∀ k x i j, mean k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r 0 I K) {k : ℤ}
    (hk : k ∉ I) (x : Vec d) : mean k x = 0 := by
  obtain ⟨-, -, m, -, hm, hm'⟩ := exists_shellTilt_mean cstar hcstar M hM hR r hr 0 I hK
  rw [← hm k hk x]
  ext i j
  rw [hmean k x i j, (hm' k x i j).2]

/-- The shells of the range `(r_j, l_j]` of a block are the sum of the mean fields of its active
shells and of the centred shells. -/
theorem sum_block_eq_mean_add (G : BlockScales) (ho : 0 ≤ G.outer) (hi : 0 ≤ G.inner)
    (hh : 1 ≤ G.hom) (hP : 0 ≤ G.period) (hs : G.outer + G.inner + G.hom ≤ G.spacer + 1) {j : ℤ}
    (hj : j ∈ Finset.Icc (1 : ℤ) G.count) {mean ω : ℤ → ShellField d}
    (h0 : ∀ k ∉ G.active, ∀ x, mean k x = 0) (x : Vec d) :
    ∑ k ∈ Finset.Ioc (G.cutoff j) (G.outerScale j), ω k x =
      ∑ k ∈ Finset.Icc (G.first j) (G.last j), mean k x +
        ∑ k ∈ Finset.Ioc (G.cutoff j) (G.outerScale j), (ω k x - mean k x) := by
  have h1 : ∑ k ∈ Finset.Icc (G.first j) (G.last j), mean k x =
      ∑ k ∈ Finset.Ioc (G.cutoff j) (G.outerScale j), mean k x := by
    refine Finset.sum_subset (G.Icc_subset_Ioc ho hi hh j) fun k hk hk' ↦ h0 k (fun ha ↦ hk' ?_) x
    rw [← G.active_inter_Ioc ho hi hh hP hs hj]
    exact Finset.mem_inter.2 ⟨ha, hk⟩
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (add_sub_cancel _ _).symm

/-- The response to the centred shells of a block, as a solution of the unit Poisson equation, with
the bound (e.ord6.fluc). -/
theorem exists_fluctuationResponse [NeZero d] {M : ABKModel d} {C η : ℝ} {b l v : ℤ} {hv : v ≤ l}
    {mean ω : ℤ → ShellField d} (h : BlockFluctuationBound M C η (b := b) hv mean ω) (ξ : Vec d) :
    ∃ ψ : H10Function (cube (0 : Vec d) l),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
        (fun y ↦ (sigmaBar M b : ℝ)⁻¹ •
          matVecMul (∑ k ∈ Finset.Ioc b l, (ω k y - mean k y)) ξ) ∧
      let u := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1
        (chainA_cube_subset (0 : Vec d) hv)
      cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun +
          vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
            (u.memL2.toLp u.toFun)) +
          affineExcessScaled v (cube (0 : Vec d) v) u.toFun ≤
        C * Real.sqrt (((l : ℝ) - b) * Real.log (4 * d / η)) * Real.sqrt M.gamma * vecNorm ξ := by
  have hσ : (0 : ℝ) < sigmaBar M b := (Annealed.sigmaBar M b).2
  have hcont : Continuous fun y ↦ matVecMul (∑ k ∈ Finset.Ioc b l, (ω k y - mean k y)) ξ := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun y ↦ ∑ a, (∑ k ∈ Finset.Ioc b l, (ω k y - mean k y)) i a * ξ a
    refine continuous_finsetSum _ fun a _ ↦ Continuous.mul ?_ continuous_const
    simp only [Matrix.sum_apply, Matrix.sub_apply]
    exact continuous_finsetSum _ fun k _ ↦
      ((Matrix.entryLinearMap ℝ ℝ i a).toContinuousLinearMap.continuous.comp
        (ω k).1.1.continuous).sub ((Matrix.entryLinearMap ℝ ℝ i a).toContinuousLinearMap.continuous.comp
        (mean k).1.1.continuous)
  have hL2 : MemVectorL2 (cube (0 : Vec d) l)
      fun y ↦ matVecMul (∑ k ∈ Finset.Ioc b l, (ω k y - mean k y)) ξ :=
    MemLp.of_eval fun i ↦ memScalarL2_of_continuous_of_isBoundedDomain
      (cube_isDomain (0 : Vec d) l).1.measurableSet
      (compare_cube_domain (0 : Vec d) l).1.isSobolevRegularDomain.2
      ((continuous_apply i).comp hcont)
  obtain ⟨ψ, hψ⟩ := compare_exists_dirichlet (compare_cube_domain (0 : Vec d) l).1
    (compare_cube_domain (0 : Vec d) l).2.1 (const_isUniformlyElliptic hσ _) hL2
  exact ⟨ψ, poisson_unit hσ hψ, h ξ ψ hψ⟩

end QuenchedIntermittency.OrderLowerBlock
