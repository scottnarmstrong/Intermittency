module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.sigmaBar_mul_mean_grad_sq_le
import LagrangianIntermittency.Frozen.dissipation_inner_le_oscillation
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Similarity.Ratios.Cell
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Cubes.Equipartition.Mean
import LagrangianIntermittency.Floor.Range.Cell
import IntermittentField.Equipartition.Dirichlet
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.TwoLevel.Dipole.Energy

/-!
# Pointwise bounds for the dissipation of a cell (Theorem 3.9, Steps 1–3, `04-similarity.tex:28-43`)

For a cell `Q = y + □_n` of `□_{m-2}` (`y = 3^n z`): the column bound from Lemma 4.1(a) (Step 1), the
Caccioppoli bound from Lemma 4.1(b) (Step 2) and the bound by the dissipation of `□_m` (Step 3).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Step 1 (Lemma 4.1(a)): `σ̄_n |𝔹_Q ξ|² ≤ (1 + √2 ℰ + 2 ℰ²) D_Q[ξ]`. -/
theorem limomA_col_sq_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {n m : ℤ}
    (hnm : n + 2 ≤ m) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (m - 2)) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    haveI : NeZero d := ⟨by omega⟩
    sigmaBar M n * Book.Ch02.vecNorm (matVecMul (cellMatrix M.nu_pos hnm (z := 0) (z' := y)
        (by simpa using hy) ω) ξ) ^ 2 ≤
      (1 + Real.sqrt 2 * cubeError M m (latticePt n y) n (1 / 8) ω +
        2 * cubeError M m (latticePt n y) n (1 / 8) ω ^ 2) *
        dissipation M m (cube (latticePt n y) n) ξ ω := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨w, hw, hmean, hdiss, -⟩ := liratio_exists_restrict M m (liosc_cube_subset (j := n) (by omega) hy)
    ξ ω
  have h := sigmaBar_mul_mean_grad_sq_le d hd cstar hcstar γ M hM hRot m (latticePt n y) n
    (by omega) ω w hw
  rw [hmean, ← hdiss _ subset_rfl, Book.Ch02.vecNorm_sq_eq_vecNormSq] at *
  rwa [← lirange_cellMatrix_eq_cubeMatrix M hnm ⟨y, hy⟩ ω] at h

/-- Step 3: `D_Q[ξ] ≤ 3^{d (m - n)} D_{□_m}[ξ]` for a cell of `□_{m-2}`. -/
theorem limomA_dissipation_le_cube [NeZero d] (M : ABKModel d) {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) (ξ : Vec d) (ω : ℤ → ShellField d) :
    dissipation M m (cube (latticePt n y) n) ξ ω ≤
      (3 : ℝ) ^ (d * (m - n).toNat) * dissipation M m (cube 0 m) ξ ω := by
  have hI : y ∈ cellIndex d n m := by
    refine compare_mem_originCube.2 fun i ↦ ?_
    have := compare_mem_originCube.1 hy i
    have h3 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show m - 2 ≤ m by omega)
    exact this.trans_le (by linarith only [h3])
  have := (finite_cellIndex d n m).fintype
  have hsub (z : cellIndex d n m) : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    simpa only [zero_add, latticePt] using (cube_cellPartition (by omega : n ≤ m) (0 : Vec d)).2.1 z.1 z.2
  have hN : 0 < (Fintype.card (cellIndex d n m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(⟨y, hI⟩ : cellIndex d n m)⟩
  have hD (z : cellIndex d n m) : dissipation M m (cube (latticePt n z) n) ξ ω =
      sigmaBar M m * vecDot ξ (matVecMul (energyTensor M m (cube (latticePt n z) n) ω) ξ) :=
    dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n (hsub z) ξ ω
  have hnn (z : cellIndex d n m) : 0 ≤ dissipation M m (cube (latticePt n z) n) ξ ω :=
    compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hT := equi_cellAvg_energyTensor M m m n le_rfl (by omega) ω ξ
  rw [liequi_cellAvg_eq_sum, div_eq_iff hN.ne'] at hT
  have hsum : ∑ z : cellIndex d n m, dissipation M m (cube (latticePt n z) n) ξ ω =
      Fintype.card (cellIndex d n m) * dissipation M m (cube 0 m) ξ ω := by
    rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m 0 m subset_rfl ξ ω]
    simp only [hD, ← Finset.mul_sum, hT]
    ring
  have hcard' : Fintype.card (cellIndex d n m) = 3 ^ (d * (m - n).toNat) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact TwoLevel.ncard_cellIndex_eq_pow (by omega)
  have hcard : (Fintype.card (cellIndex d n m) : ℝ) = (3 : ℝ) ^ (d * (m - n).toNat) := by
    rw [hcard']; norm_num
  have h1 := Finset.single_le_sum (f := fun z : cellIndex d n m ↦
    dissipation M m (cube (latticePt n z) n) ξ ω) (fun z _ ↦ hnn z) (Finset.mem_univ ⟨y, hI⟩)
  rw [hsum, hcard] at h1
  exact h1

/-- Step 2 (Lemma 4.1(b)): for `n + 3 ≤ m - 2`,
`D_Q[ξ] ≤ C σ̄_{n+3} (1 + ℰ(B))⁴ M_{n+3}(Q)²` with `B = y + □_{n+3}`, `C = 3^d C_b`. -/
theorem limomA_dissipation_le_osc (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 3 ≤ m - 2 → ∀ y ∈ cellIndex d n (m - 2), ∀ (ξ : Vec d) (ω : ℤ → ShellField d),
      dissipation M m (cube (latticePt n y) n) ξ ω ≤
        C * sigmaBar M (n + 3) * (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2 := by
  obtain ⟨Cb, hCb, H⟩ := dissipation_inner_le_oscillation d hd cstar hcstar
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ d * Cb, by nlinarith, fun γ M hM hRot n m hnm y hy ξ ω ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨w, hw, -, hdiss, hosc⟩ := liratio_exists_restrict M m
    (liosc_cube_subset (j := n + 3) hnm hy) ξ ω
  have h := H γ M hM hRot m (latticePt n y) (n + 3) (by omega) ω w hw
  rw [hosc] at h
  have hTsub : cube (latticePt n y) (n + 3 - 2) ⊆ cube (latticePt n y) (n + 3) :=
    compare_cube_mono _ (by omega)
  have hQT : cube (latticePt n y) n ⊆ cube (latticePt n y) (n + 3 - 2) :=
    compare_cube_mono _ (by omega)
  have hint : IntegrableOn (fun x ↦ vecNormSq (w.grad x)) (cube (latticePt n y) (n + 3 - 2)) :=
    (TwoLevel.azDipole_integrable_normSq w).mono_set hTsub
  have hvol : ∀ l : ℤ, (volume (cube (latticePt n y) l)).toReal = ((3 : ℝ) ^ l) ^ d := fun l ↦
    (compare_cube_domain _ l).2.2.2
  have hK := compare_volumeAverage_le (K := 3 ^ d) hQT (vS := ((3 : ℝ) ^ n) ^ d) (vT := ((3 : ℝ) ^ (n + 3 - 2)) ^ d)
    (hvol n).ge (by positivity) (hvol _).le (by
      rw [show n + 3 - 2 = n + 1 by ring, zpow_add₀ (by norm_num), zpow_one, mul_comm, mul_pow]) (by positivity) (fun x ↦ vecNormSq_nonneg _) hint
    (compare_cube_domain _ _).2.2.1
  rw [hdiss _ (hQT.trans hTsub)]
  have hs : 0 ≤ M.nu := M.nu_pos.le
  calc M.nu * volumeAverage (cube (latticePt n y) n) (fun p ↦ vecNormSq (w.grad p))
      ≤ M.nu * (3 ^ d * volumeAverage (cube (latticePt n y) (n + 3 - 2)) fun p ↦ vecNormSq (w.grad p)) :=
        mul_le_mul_of_nonneg_left hK hs
    _ = 3 ^ d * (M.nu * volumeAverage (cube (latticePt n y) (n + 3 - 2)) fun p ↦ vecNormSq (w.grad p)) := by ring
    _ ≤ 3 ^ d * (Cb * sigmaBar M (n + 3) * (1 + cubeError M m (latticePt n y) (n + 3) (1 / 8) ω) ^ 4 *
          chainOscillation M m ξ n y (n + 3) ω ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end LagrangianIntermittency
