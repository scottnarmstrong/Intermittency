module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import IntermittentField.Frozen.Defs.cubeError
import LagrangianIntermittency.Frozen.dissipation_cube_le
import LagrangianIntermittency.Frozen.sigmaBar_mul_mean_grad_sq_le
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Cubes.Equipartition.Algebra
import LagrangianIntermittency.Cubes.Equipartition.Local
import LagrangianIntermittency.Cubes.Equipartition.Mean
import IntermittentField.Equipartition.Dirichlet
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Model.CellPartition.Basic

/-! # The deterministic equipartition bound (`03-cubes.tex:28-45`)

For a cell `P = latticePt n y + □_n` of `□_m`, `n ≤ m`, with `Δ = liequiDelta M m n ω`:
`max_P |D_P[ξ]/σ̄_m - 1| ≤ (21 N + 3)(Δ^{1/2} + Δ + Δ²)` as soon as `χ = σ̄_n/σ̄_m ≥ 1/2`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `Δ = |χ - 1| + 2√2 ℰ(□_m) + 2 ℰ(□_m)² + Σ_P g(ℰ(P))` with `g(s) = √2 s + 2 s²`,
`χ = σ̄_n/σ̄_m` (`03-cubes.tex:36-38`). -/
@[expose] noncomputable def liequiDelta (M : ABKModel d) (m n : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  |sigmaBar M n / sigmaBar M m - 1| + 2 * Real.sqrt 2 * cubeError M m 0 m (1 / 8) ω +
    2 * cubeError M m 0 m (1 / 8) ω ^ 2 +
    ∑ᶠ y : cellIndex d n m, (Real.sqrt 2 * cubeError M m (latticePt n y) n (1 / 8) ω +
      2 * cubeError M m (latticePt n y) n (1 / 8) ω ^ 2)

theorem liequi_cubeError_nonneg [NeZero d] (M : ABKModel d) (m : ℤ) (z : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ cubeError M m z l (1 / 8) ω :=
  homogErrorS_nonneg (by norm_num) ..

private theorem liequi_avg_congr {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : volumeAverage U f = volumeAverage U g := by
  unfold volumeAverage
  rw [integral_congr_ae h]

/-- `max_P |D_P[ξ]/σ̄_m - 1| ≤ (21 N + 3)(Δ^{1/2} + Δ + Δ²)` (`03-cubes.tex:28-45`). -/
theorem liequi_cell_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℝ) (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hnm : n ≤ m) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (ω : ℤ → ShellField d)
    (hχ : 1 / 2 ≤ sigmaBar M n / sigmaBar M m) (y : cellIndex d n m) :
    |dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m - 1| ≤
      (21 * (Nat.card (cellIndex d n m) : ℝ) + 3) *
        (Real.sqrt (liequiDelta M m n ω) + liequiDelta M m n ω + liequiDelta M m n ω ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have := (finite_cellIndex d n m).fintype
  rw [Nat.card_eq_fintype_card]
  set G := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hG
  set Δ := liequiDelta M m n ω with hΔ
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hsub (z : cellIndex d n m) : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    simpa only [zero_add, latticePt] using (cube_cellPartition hnm (0 : Vec d)).2.1 z.1 z.2
  set E := fun z : cellIndex d n m ↦ cubeError M m (latticePt n z) n (1 / 8) ω with hE
  set E0 := cubeError M m 0 m (1 / 8) ω with hE0
  have hE0n : 0 ≤ E0 := liequi_cubeError_nonneg M m 0 m ω
  have hEn (z : cellIndex d n m) : 0 ≤ E z := liequi_cubeError_nonneg M m _ n ω
  have hgn (z : cellIndex d n m) : 0 ≤ Real.sqrt 2 * E z + 2 * E z ^ 2 := by
    have := hEn z; positivity
  have hΔeq : Δ = |sigmaBar M n / sigmaBar M m - 1| + 2 * Real.sqrt 2 * E0 + 2 * E0 ^ 2 +
      ∑ z, (Real.sqrt 2 * E z + 2 * E z ^ 2) := by
    rw [hΔ, liequiDelta, finsum_eq_sum_of_fintype]
  have hrest : 0 ≤ ∑ z, (Real.sqrt 2 * E z + 2 * E z ^ 2) := Finset.sum_nonneg fun z _ ↦ hgn z
  have hp1 : 0 ≤ 2 * Real.sqrt 2 * E0 := by positivity
  have hp2 : 0 ≤ 2 * E0 ^ 2 := by positivity
  have hχΔ : |sigmaBar M n / sigmaBar M m - 1| ≤ Δ := by
    rw [hΔeq]; linarith
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hχΔ
  have hgΔ (z : cellIndex d n m) : Real.sqrt 2 * E z + 2 * E z ^ 2 ≤ Δ := by
    have := Finset.single_le_sum (fun z _ ↦ hgn z) (Finset.mem_univ z)
    rw [hΔeq]
    have := abs_nonneg (sigmaBar M n / sigmaBar M m - 1)
    linarith
  set v := fun z : cellIndex d n m ↦ volumeAverageVec (cube (latticePt n z) n) G with hv
  set D := fun z : cellIndex d n m ↦ dissipation M m (cube (latticePt n z) n) ξ ω with hD
  have hDeq (z : cellIndex d n m) : D z = M.nu * volumeAverage (cube (latticePt n z) n)
      fun x ↦ vecNormSq (G x) := by
    change volumeAverage _ _ = _
    unfold volumeAverage
    rw [integral_const_mul]; ring
  have hDnn (z : cellIndex d n m) : 0 ≤ D z := by
    rw [hDeq]
    exact mul_nonneg M.nu_pos.le (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun x ↦ vecNormSq_nonneg _))
  have hξ1 : vecNormSq ξ = 1 := by
    rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hξ]; norm_num
  have hlow (z : cellIndex d n m) :
      sigmaBar M n * vecNormSq (v z) ≤ (1 + Real.sqrt 2 * E z + 2 * E z ^ 2) * D z := by
    obtain ⟨u, hu, hgrad⟩ := liequi_localSolution M.nu_pos m n (latticePt n z) (hsub z) ω ξ
    have h := sigmaBar_mul_mean_grad_sq_le d hd cstar hcstar γ M hM hRot m (latticePt n z) n hnm ω
      u hu
    have e1 : volumeAverageVec (cube (latticePt n z) n) u.grad = v z :=
      funext fun i ↦ liequi_avg_congr (hgrad.mono fun x hx ↦ congrFun hx i)
    have e2 : volumeAverage (cube (latticePt n z) n) (fun x ↦ vecNormSq (u.grad x)) =
        volumeAverage (cube (latticePt n z) n) fun x ↦ vecNormSq (G x) :=
      liequi_avg_congr (hgrad.mono fun x hx ↦ congrArg vecNormSq hx)
    simp only [e1, e2, ← hDeq] at h
    exact h
  have hD0 : dissipation M m (cube 0 m) ξ ω ≤
      sigmaBar M m * (1 + 2 * Real.sqrt 2 * E0 + 2 * E0 ^ 2) := by
    refine (dissipation_cube_le d hd cstar hcstar γ M hM hRot m ξ hξ ω).trans (le_of_eq ?_)
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    congr 1
    nlinarith
  have hN : 0 < (Fintype.card (cellIndex d n m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩
  have hsumD : ∑ z, D z = Fintype.card (cellIndex d n m) * dissipation M m (cube 0 m) ξ ω := by
    have hT := equi_cellAvg_energyTensor M m m n le_rfl hnm ω ξ
    rw [liequi_cellAvg_eq_sum, div_eq_iff hN.ne'] at hT
    have hD' (z : cellIndex d n m) : D z = sigmaBar M m * vecDot ξ (matVecMul
        (energyTensor M m (cube (latticePt n z) n) ω) ξ) :=
      dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m _ n (hsub z) ξ ω
    rw [dissipation_eq_sigmaBar_mul_vecDot_energyTensor M m 0 m subset_rfl ξ ω]
    simp only [hD', ← Finset.mul_sum, hT]
    ring
  refine liequi_alg_max_le (fun z ↦ D z / sigmaBar M m) (fun z ↦ vecNormSq (v z))
    (fun z ↦ vecNormSq (v z - ξ)) hχ hχΔ (fun z ↦ vecNormSq_nonneg _)
    (fun z ↦ liequi_abs_vecNormSq_sub_one_le (v z) ξ hξ)
    (liequi_sum_vecNormSq v ξ hξ1 fun i ↦ liequi_sum_mean_grad M hnm ω ξ i)
    (fun z ↦ ?_) ?_ y
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hσm]
    have h1 : sigmaBar M n / sigmaBar M m * vecNormSq (v z) * sigmaBar M m =
        sigmaBar M n * vecNormSq (v z) := by field_simp
    rw [h1]
    nlinarith [hlow z, mul_le_mul_of_nonneg_right (hgΔ z) (hDnn z)]
  · rw [← Finset.sum_div, hsumD, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    rw [div_le_iff₀ hσm]
    have hΔ1 : 2 * Real.sqrt 2 * E0 + 2 * E0 ^ 2 ≤ Δ := by
      rw [hΔeq]
      have := abs_nonneg (sigmaBar M n / sigmaBar M m - 1)
      linarith
    nlinarith [hD0, mul_le_mul_of_nonneg_left hΔ1 hσm.le]

end LagrangianIntermittency
