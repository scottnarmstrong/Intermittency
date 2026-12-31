module

public import AnomalousScaling.Ext.Increment.Recurrence.Grandchild
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.Specification
public import AnomalousScaling.Frozen.sub_mem_cellIndex
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.laggedFactor
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.LocalStability.Exact.Adjoint

/-!
# Increment readout of the two-level remainders

AZ Proposition 14.18 Step 1: the vectors of a residue block and its two remainders. Evaluation of
the continuous representatives gives the two vector differences on every fine cell.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology

namespace AnomalousScaling

variable {d : ℕ} {n L' L m : ℤ} {r : ℝ} {e' : Vec d}
variable {hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)}
variable {he' : Book.Ch02.vecNorm e' = 1}

/-- The child vector `𝐡_z` of the block `(□_m, W_z, W'_i)` at a cell of the grandchild. -/
@[expose] noncomputable def incrementChild (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : Book.Ch02.vecNorm e' = 1)
    (ω : ℤ → ShellField d) : Vec d :=
  haveI := neZero_of_model M
  incrementVector M.nu_pos n L (hs.1.trans hs.2.1) i.1.1 y.1
    (Proof.recurrence_childOffset_mem hs i y) ϑ r hr e' he' ω

/-- The parent vector `𝐡_m` of the block `(□_m, W_z, W'_i)` at a cell of the grandchild. -/
@[expose] noncomputable def incrementParent (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : Book.Ch02.vecNorm e' = 1)
    (ω : ℤ → ShellField d) : Vec d :=
  haveI := neZero_of_model M
  incrementVector M.nu_pos n m (hs.1.trans (hs.2.1.trans hs.2.2)) 0 y.1
    (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
      (by simpa only [sub_zero] using i.2.1)) ϑ r hr e' he' ω

/-- The first remainder `𝐫^v = (1 + T)^t 𝐡_z - P^t 𝐡'_i` of the increments. -/
@[expose] noncomputable def incrementRemV (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : Book.Ch02.vecNorm e' = 1)
    (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (1 + blockFresh M hs i ω)) (incrementChild M hs i y ϑ hr he' ω) -
    matVecMul (matTranspose (laggedFactor M hs i ω)) (incrementGrand M hs.1 i y ϑ hr he' ω)

/-- The second remainder `𝐫^w = 𝐡_m - (1 + T)^t 𝐡_z - Σ^t 𝐡'_i` of the increments. -/
@[expose] noncomputable def incrementRemW (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : Book.Ch02.vecNorm e' = 1)
    (ω : ℤ → ShellField d) : Vec d :=
  incrementParent M hs i y ϑ hr he' ω -
    matVecMul (matTranspose (1 + blockFresh M hs i ω)) (incrementChild M hs i y ϑ hr he' ω) -
    matVecMul (matTranspose (coarseSlope M hs i ω)) (incrementGrand M hs.1 i y ϑ hr he' ω)

private theorem increment_dot_of_continuous_rep [NeZero d] (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {l : ℤ} (hl : n + 2 ≤ l) (z z' : Fin d → ℤ)
    (hz : z' - z ∈ cellIndex d n (l - 2)) (ϑ : cube (0 : Vec d) 0)
    (ω : ℤ → ShellField d) (ξ : Vec d) {v : Vec d → ℝ}
    (hvc : ContinuousOn v (cube (latticePt n z) l))
    (hvi : IntegrableOn v (cube (latticePt n z) l))
    (hva : v =ᵐ[volume.restrict (cube (latticePt n z) l)]
      TwoLevel.solutionFun (cube (latticePt n z) l) (cube_isDomain _ l) (coeffField ν l ω)
        (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1) ξ 0) :
    let x := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
    vecDot (incrementVector hν n l hl z z' hz ϑ r hr e' he' ω) ξ =
      (v (x + r • e') - v x) / r := by
  intro x
  have hx : x ∈ cube (latticePt n z) l ∧ x + r • e' ∈ cube (latticePt n z) l :=
    increment_endpoints_mem_cube hl hz ϑ ((zpow_pos three_pos _).trans hr.1).le hr.2 he'
  obtain ⟨s₀, s₁, h₀, h₁, heq⟩ :=
    incrementVector_spec hν n l hl z z' hz r hr e' he' ω ϑ hd ξ
  have hval {t : Vec d} (ht : t ∈ cube (latticePt n z) l) :=
    tendsto_increment_ballAverage (cube_isDomain (latticePt n z) l).1 hvc hvi hva.symm ht
  rw [← tendsto_nhds_unique h₀ (hval hx.1), ← tendsto_nhds_unique h₁ (hval hx.2)]
  exact heq

private theorem increment_dot_transpose (A : Mat d) (v ξ : Vec d) :
    vecDot (matVecMul (matTranspose A) v) ξ = vecDot v (matVecMul A ξ) := by
  rw [vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]

/-- At every cell of the grandchild, the two continuous two-level remainders
evaluate to the vector differences used in the block recurrence. -/
theorem increment_two_level_readout (hd : 2 ≤ d) (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ϑ : cube (0 : Vec d) 0) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let _ := neZero_of_model M
    let V := cube (latticePt n i.1.2) L'
    let P := laggedFactor M hs i ω
    let S := coarseSlope M hs i ω
    let T := 1 + blockFresh M hs i ω
    ∃ v w : Vec d → ℝ, ContinuousOn v V ∧ IntegrableOn v V ∧
      ContinuousOn w V ∧ IntegrableOn w V ∧
      v =ᵐ[volume.restrict V] (fun x ↦ TwoLevel.twoV M hs i ω ξ x -
        TwoLevel.solutionFun V (cube_isDomain _ L') (coeffField M.nu L' ω)
          (coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1)
          (matVecMul P ξ) 0 x) ∧
      w =ᵐ[volume.restrict V] TwoLevel.twoW' M hs i ω ξ ∧
      ∀ y : pairCells d n L' i.1,
        let x := latticePt n y + (3 : ℝ) ^ n • ϑ.1
        let child := incrementVector M.nu_pos n L (by omega) i.1.1 y.1
          (Proof.recurrence_childOffset_mem hs i y) ϑ r hr e' he' ω
        let grand := incrementGrand M hs.1 i y ϑ hr he' ω
        let parent := incrementVector M.nu_pos n m (by omega) 0 y.1
          (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
            (by simpa only [sub_zero] using i.2.1)) ϑ r hr e' he' ω
        vecDot (matVecMul (matTranspose T) child - matVecMul (matTranspose P) grand) ξ =
            (v (x + r • e') - v x) / r ∧
          vecDot (parent - matVecMul (matTranspose T) child - matVecMul (matTranspose S) grand) ξ =
            (w (x + r • e') - w x) / r := by
  intro _ V P S T
  let W := cube (latticePt n i.1.1) L
  let U := cube (latticePt n (0 : Fin d → ℤ)) m
  have hWU : W ⊆ U :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa only [sub_zero] using i.2.1)).2.1
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hVU := hVW.trans hWU
  have hrep (z : Fin d → ℤ) (l : ℤ) (η : Vec d) :=
    exists_cutoffSolution_continuousOn hd
      (LocalStability.isOpenBoundedConvexDomain_cube (latticePt n z) l)
      (cube_isDomain (latticePt n z) l) M.nu_pos l ω η
  obtain ⟨fU, hUc, hUi, hUa⟩ := hrep 0 m ξ
  obtain ⟨fW, hWc, hWi, hWa⟩ := hrep i.1.1 L (matVecMul T ξ)
  obtain ⟨fP, hPc, hPi, hPa⟩ := hrep i.1.2 L' (matVecMul P ξ)
  obtain ⟨fS, hSc, hSi, hSa⟩ := hrep i.1.2 L' (matVecMul S ξ)
  have hVP : (fW - fP) =ᵐ[volume.restrict V] (fun x ↦ TwoLevel.twoV M hs i ω ξ x -
      TwoLevel.solutionFun V (cube_isDomain _ L') (coeffField M.nu L' ω)
        (coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1) (matVecMul P ξ) 0 x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVW hWa, hPa] with x hx hp
    exact congrArg₂ (· - ·) hx hp
  have hVS : (fU - fW - fS) =ᵐ[volume.restrict V] TwoLevel.twoW' M hs i ω ξ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU hUa,
      ae_restrict_of_ae_restrict_of_subset hVW hWa, hSa] with x hu hw hsx
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hu hw) hsx
  refine ⟨fW - fP, fU - fW - fS, (hWc.mono hVW).sub hPc, (hWi.mono_set hVW).sub hPi,
    ((hUc.mono hVU).sub (hWc.mono hVW)).sub hSc, ((hUi.mono_set hVU).sub (hWi.mono_set hVW)).sub hSi,
    hVP, hVS, ?_⟩
  intro y x child grand parent
  have hc := increment_dot_of_continuous_rep (hr := hr) (he' := he') hd M.nu_pos (by omega : n + 2 ≤ L)
    i.1.1 y.1 (Proof.recurrence_childOffset_mem hs i y) ϑ ω (matVecMul T ξ) hWc hWi hWa
  have hp := increment_dot_of_continuous_rep (hr := hr) (he' := he') hd M.nu_pos hs.1
    i.1.2 y.1 y.2 ϑ ω (matVecMul P ξ) hPc hPi hPa
  have ht := increment_dot_of_continuous_rep (hr := hr) (he' := he') hd M.nu_pos hs.1
    i.1.2 y.1 y.2 ϑ ω (matVecMul S ξ) hSc hSi hSa
  have hu := increment_dot_of_continuous_rep (hr := hr) (he' := he') hd M.nu_pos (by omega : n + 2 ≤ m)
    0 y.1 (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
      (by simpa only [sub_zero] using i.2.1)) ϑ ω ξ hUc hUi hUa
  change vecDot child (matVecMul T ξ) = (fW (x + r • e') - fW x) / r at hc
  change vecDot grand (matVecMul P ξ) = (fP (x + r • e') - fP x) / r at hp
  change vecDot grand (matVecMul S ξ) = (fS (x + r • e') - fS x) / r at ht
  change vecDot parent ξ = (fU (x + r • e') - fU x) / r at hu
  have hsub (a b : Vec d) : vecDot (a - b) ξ = vecDot a ξ - vecDot b ξ := sub_dotProduct a b ξ
  constructor
  · rw [hsub, increment_dot_transpose, increment_dot_transpose, hc, hp]
    simp only [Pi.sub_apply]
    ring
  · rw [hsub, hsub, increment_dot_transpose, increment_dot_transpose, hu, hc, ht]
    simp only [Pi.sub_apply]
    ring

end AnomalousScaling
