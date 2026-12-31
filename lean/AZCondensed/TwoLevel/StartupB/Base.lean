module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.Grid.Partition
import Homogenization.PDE.DirichletRHS
import Mathlib.Tactic.Linarith

/-! # The empty-shell base observation comparison -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AZCondensed.Startup

variable {d : ℕ}

private theorem startup_const_coeff_zeroTrace {U : Set (Vec d)} [NeZero d]
    (hU : IsOpenBoundedConvexDomain U) (s : ℝ)
    (ha : IsUniformlyElliptic U (fun _ ↦ s • (1 : Mat d))) (ξ : Vec d) :
    solutionZeroTrace U ⟨hU.isOpen, hU.isBoundedDomain.isBounded⟩ (fun _ ↦ s • (1 : Mat d)) ha ξ 0 = 0 := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  symm
  apply (eq_solution_iff U ⟨hU.isOpen, hU.isBoundedDomain.isBounded⟩ _ ha ξ 0 0).2
  intro v
  obtain ⟨v', _, hv'⟩ := v.exists_h10Function hU
  have he : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) =ᵐ[volume.restrict U]
      v'.toH1Function.grad := by
    rw [← hv']
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v'.toH1Function.gradToHilbertVectorL2,
      v'.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    exact HilbertVec.toVec_ofVec _
  rw [map_zero, map_zero]
  have hzero := Lp.coeFn_zero (Vec d) 2 (volume.restrict U)
  have hright : (fun x ↦ vecDot ((0 : VectorL2 U) x)
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =ᵐ[volume.restrict U]
      (fun _ ↦ (0 : ℝ)) := hzero.mono fun x hx ↦ by
    change vecDot ((0 : VectorL2 U) x) _ = 0
    rw [hx]
    exact zero_dotProduct _
  rw [integral_congr_ae hright, integral_zero, neg_zero]
  have hleft : (fun x ↦ vecDot (matVecMul (s • (1 : Mat d))
      (ξ + (0 : VectorL2 U) x)) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =ᵐ[
        volume.restrict U] fun x ↦ vecDot (s • ξ) (v'.toH1Function.grad x) := by
    filter_upwards [hzero, he] with x hx hx'
    rw [hx, Pi.zero_apply, add_zero, hx', smul_matVecMul, show matVecMul 1 ξ = ξ from Matrix.one_mulVec ξ]
  rw [integral_congr_ae hleft]
  exact integral_vecDot_const_zeroTraceGrad_eq_zero v' (s • ξ)

private theorem startup_freshTensor_zero (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) : freshTensor M z m 0 ω =ᵐ[volume.restrict (cube z m)] 0 := by
  have := neZero_of_model M
  have hU : IsOpenBoundedConvexDomain (cube z m) := by
    refine ⟨(Model.cube_isDomain z m).1, ?_, ?_⟩
    · obtain ⟨R, hR⟩ := (Model.cube_isDomain z m).2.1.exists_norm_le
      exact ⟨max R 1, by positivity, fun x hx i ↦
        ((norm_le_pi_norm x i).trans (hR x hx)).trans (le_max_left _ _)⟩
    · rw [cube]
      exact (convex_openCubeSet _).vadd z
  have hw (ξ : Vec d) : freshSolutionZeroTrace M z m 0 ω ξ = 0 := by
    unfold freshSolutionZeroTrace
    simp only [Nat.cast_zero, sub_zero, Finset.Ioc_self, ShellField.sum_empty,
      ShellField.zero_apply]
    simp only [show matVecMul (0 : Mat d) ξ = 0 from Matrix.zero_mulVec ξ]
    exact startup_const_coeff_zeroTrace hU _ _ _
  have hzero (j : Fin d) : (fun y ↦ hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m 0 ω (Pi.single j 1))) y) =ᵐ[
        volume.restrict (cube z m)] (0 : Vec d → Vec d) := by
    rw [hw, map_zero, map_zero]
    exact Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z m))
  filter_upwards [ae_all_iff.2 hzero] with x hx
  ext i j
  exact congrFun (hx j) i

private theorem startup_base_matrix (M : ABKModel d) (n : ℤ) (ω : ℤ → ShellField d) :
    freshPairMatrix M 0 0 (n + 2) (n + 2) ω = 1 := by
  unfold freshPairMatrix volumeAverageMat
  simp only [sub_self, Int.toNat_zero, add_sub_cancel_right]
  have hU : cube (0 : Vec d) n ⊆ cube 0 (n + 2) := by
    rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he := ae_restrict_of_ae_restrict_of_subset hU (startup_freshTensor_zero M 0 (n + 2) ω)
  have hmat : (fun i j ↦ volumeAverage (cube 0 n) (fun x ↦ freshTensor M 0 (n + 2) 0 ω x i j)) =
      (0 : Mat d) := by
    ext i j
    simp only [volumeAverage, Matrix.zero_apply]
    have he' : (fun x ↦ freshTensor M 0 (n + 2) 0 ω x i j) =ᵐ[volume.restrict (cube 0 n)]
        (fun _ ↦ (0 : ℝ)) := he.mono fun _ hx ↦ congrFun (congrFun hx i) j
    rw [integral_congr_ae he', integral_zero, mul_zero]
  rw [hmat, add_zero]

private theorem startup_base_grid (d : ℕ) (n : ℤ) : cellIndex d n n = {0} := by
  have hcard : (cellIndex d n n).ncard = 1 := by
    rw [Prelim.ncard_cellIndex le_rfl]
    simp
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 hcard
  have hz : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
    change (3 : ℝ) ^ n • (fun j : Fin d ↦ ((0 : Fin d → ℤ) j : ℝ)) ∈
      openCubeSet (originCube d n)
    rw [mem_openCubeSet_originCube_iff]
    intro j
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_eq_mul, mul_zero]
    have hr : 0 < (3 : ℝ) ^ n := by positivity
    exact ⟨by linarith only [hr], by positivity⟩
  rw [hi, Set.mem_singleton_iff] at hz
  rw [hi, ← hz]

/-- Equation (7.44). The singleton base grid and the empty fresh increment give a moment close to
one. -/
theorem startup_base_comparison_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_moment_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d n (n + (g : ℤ)),
        let m := n + 2 + (g : ℤ)
        let y := triadicLatticePoint n a
        let η := observationVector M n e' obs 0 m y
        let H := fun ω ↦ matVecMul (matTranspose
          (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        let F := fun ω ↦ Book.Ch02.vecNorm (η ω) ^ p - Book.Ch02.vecNorm (H ω) ^ p
        Integrable F M.P.toMeasure ∧ (∫ ω, |F ω| ∂M.P.toMeasure) ≤ C * p * Real.sqrt γ) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        let S := observationMoment M n e' obs p (n + 2) 0
        S < ⊤ ∧ |S.toReal - 1| ≤ C * p * Real.sqrt γ ∧ C * p * Real.sqrt γ ≤ 1 / 2 := by
  obtain ⟨B, C, β, hB, hC, hβ, _, hb⟩ := e_obs_moment_comparison
  let C₀ := max B (4 * C ^ 2)
  have hBpos : 0 < B := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB)
  have hC₀pos : 0 < C₀ := hBpos.trans_le (le_max_left _ _)
  let γ₀ := min β C₀⁻¹
  refine ⟨C₀, C, γ₀, hB.trans (le_max_left _ _), hC,
    lt_min hβ (inv_pos.mpr hC₀pos), min_le_right _ _, ?_⟩
  intro γ hγ hγ₀ p hp hrange M hM hR n e' hunit obs
  have hγ1 : γ < 1 := by
    have hc : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans (hB.trans (le_max_left _ _))
    exact (hγ₀.trans ((min_le_right _ _).trans (inv_anti₀ (by norm_num) hc))).trans_lt (by norm_num)
  have hh : 1 ≤ blockLength γ := by
    have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ hγ1
    have : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 hlog.ne))
    omega
  have hgrid : (0 : Fin d → ℤ) ∈ cellIndex d n (n + (0 : ℤ)) := by
    simp only [add_zero, startup_base_grid, Set.mem_singleton_iff]
  obtain ⟨hI, herr⟩ := hb γ hγ (hγ₀.trans (min_le_left _ _)) p hp
    (hrange.trans (inv_anti₀ hBpos (le_max_left _ _))) M hM hR n e' hunit obs 0
    (by simpa only [Nat.cast_zero] using
      (show (0 : ℤ) ≤ 3 * (J : ℤ) * blockLength γ by positivity)) 0 hgrid
  have hzero (k : ℤ) : (3 : ℝ) ^ k • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
    funext i
    simp
  have htriadic : triadicLatticePoint n (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [triadicLatticePoint]
  have hmatrix (ω : ℤ → ShellField d) :
      1 + volumeAverageMat (cube 0 n) (freshTensor M 0 (n + 2) 0 ω) = (1 : Mat d) := by
    simpa only [freshPairMatrix, add_sub_cancel_right, sub_self, Int.toNat_zero] using
      startup_base_matrix M n ω
  dsimp only at hI herr
  have hunitMat : matVecMul (1 : Mat d) e' = e' := Matrix.one_mulVec e'
  simp only [Nat.cast_zero, add_zero, htriadic, hmatrix, matTranspose, Matrix.transpose_one,
    hunitMat, hunit, Real.one_rpow] at hI herr
  let f (ω : ℤ → ShellField d) := Book.Ch02.vecNorm (observationVector M n e' obs 0 (n + 2) 0 ω) ^ p
  have hIf : Integrable f M.P.toMeasure := by
    have hd := hI.add (integrable_const (1 : ℝ))
    change Integrable (fun ω ↦ (f ω - 1) + 1) M.P.toMeasure at hd
    simpa only [sub_add_cancel] using hd
  have hS : observationMoment M n e' obs p (n + 2) 0 =
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂M.P.toMeasure := by
    simp only [observationMoment, latticeAverage, add_sub_cancel_right, startup_base_grid,
      Set.ncard_singleton, Nat.cast_one, div_one, finsum_mem_singleton, hzero, add_zero, f]
  have hf0 : ∀ ω, 0 ≤ f ω := fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  dsimp only
  rw [hS]
  refine ⟨(hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).1 hIf.hasFiniteIntegral, ?_, ?_⟩
  · rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hIf.aestronglyMeasurable]
    have h := norm_integral_le_integral_norm (μ := M.P.toMeasure) (fun ω ↦ f ω - 1)
    rw [integral_sub hIf (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h
    simp only [Real.norm_eq_abs] at h
    exact h.trans herr
  · have hhh : 1 ≤ (blockLength γ : ℝ) := by exact_mod_cast hh
    have hpγ : p ^ 2 * γ ≤ C₀⁻¹ :=
      (le_mul_of_one_le_right (by positivity) hhh).trans hrange
    have hC₀ge : 4 * C ^ 2 ≤ C₀ := le_max_right _ _
    have hsq : (C * p * Real.sqrt γ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, mul_assoc]
      calc
        _ ≤ C ^ 2 * C₀⁻¹ := mul_le_mul_of_nonneg_left hpγ (sq_nonneg _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, div_le_iff₀ hC₀pos]
          linarith only [hC₀ge]
    exact le_of_sq_le_sq hsq (by norm_num)

end AZCondensed.Startup
