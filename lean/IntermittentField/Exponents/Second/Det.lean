module

public import IntermittentField.Exponents.Second.Sol
public import IntermittentField.Exponents.Joining.Chain.Event
import IntermittentField.Exponents.Joining.Window.Det
import AnomalousScaling.TwoLevel.ChainA.Cubes
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.cubeMatrix
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.FirstOrder.OneShellA.Solutions

/-!
# Second order, Step 2: the deterministic cell bounds (08:249-253, `(e.ex.cell)`)

For a cube `Q = c + □_i ⊆ □_0` and `u = u^ν_0[ξ]`: `σ_i |𝔹_Q ξ|² ≤ 2 Z² σ_0 (ξ·𝕐_Q ξ)` (`(e.ex.mean)` on `Q`) and,
for the cube `U = c + □_{i+2}`, `σ_0 ξ·𝕐_Q ξ ≤ C Z'^4 σ_{i+2} M(U; u)²` (`(e.ex.cacc)` on `U`, `T' = Q`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `u^ν_0[ξ]` restricted to a subcube `Q = c + □_i` of `□_0`. -/
theorem extwo_restrict (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {c : Vec d} {i : ℤ}
    (hQ : cube c i ⊆ cube 0 0) :
    ∃ u : H1Function (rotCube (1 : Mat d) c i),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (rotCube (1 : Mat d) c i) u 0 ∧
      u.grad =ᵐ[volume.restrict (cube c i)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 ∧
      u.toFun =ᵐ[volume.restrict (cube c i)] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 := by
  obtain ⟨u, hu, hfun, hgr⟩ := extwo_solution (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ
  have hopen : IsOpen (rotCube (1 : Mat d) c i) := (rotCube_isDomain (one_mem _) c i).1
  have hsub : rotCube (1 : Mat d) c i ⊆ cube 0 0 := by rw [compare_rotCube_one]; exact hQ
  have hQ' : cube c i ⊆ cube 0 0 := hQ
  refine ⟨u.restrict hopen hsub, isDivFormWeakSolutionOn_restrict hopen hsub hu, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset hQ' (hgr.mono fun x hx ↦ hx)
  · exact ae_restrict_of_ae_restrict_of_subset hQ' (hfun.mono fun x hx ↦ hx)

/-- The cell matrix times `ξ` is the cell average of the gradient: for a cube `Q = c + □_i ⊆ V = z + □_s`, a
representative `g` of `∇u^ν_s[ξ]` (the solution in `V`) satisfies `𝔹_{V,Q} ξ = ⨍_Q g`. -/
theorem extwo_cubeMatrix_eq_volumeAverage (M : ABKModel d) (s : ℤ) (z : Vec d) (ω : ℤ → ShellField d) (ξ : Vec d)
    {c : Vec d} {i : ℤ} (hQ : cube c i ⊆ cube z s) {g : Vec d → Vec d}
    (hgr : g =ᵐ[volume.restrict (cube c i)] solutionGrad (cube z s) (cube_isDomain z s)
        (coeffField M.nu s ω) (coeffField_isUniformlyElliptic M.nu_pos s ω (cube_isDomain z s).2.1) ξ 0) :
    matVecMul (cubeMatrix M.nu_pos s z (cube c i) ω) ξ = volumeAverageVec (cube c i) g := by
  rw [(eq_cubeMatrix_iff M.nu_pos s z (cube c i) (cube_isDomain c i) hQ ω _).1 rfl ξ]
  unfold AnomalousScaling.cubeAverage volumeAverageVec
  funext j
  exact (Book.Ch03.volumeAverage_eq_of_ae_eq (hgr.mono fun x hx ↦ by rw [hx])).symm

/-- The data of the cell `Q = c + □_i ⊆ □_0` read off a representative `g` of `∇u^ν_0[ξ]`: the averaged gradient
and the energy. -/
theorem extwo_cell_data (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {c : Vec d} {i : ℤ}
    (hQ : cube c i ⊆ cube 0 0) {g : Vec d → Vec d}
    (hgr : g =ᵐ[volume.restrict (cube c i)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) :
    vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c i) ω) ξ) =
      vecNormSq (volumeAverageVec (cube c i) g) ∧
    sigmaBar M 0 * vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ) =
      M.nu * volumeAverage (cube c i) (fun p ↦ vecNormSq (g p)) := by
  constructor
  · rw [extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ hQ hgr]
  · rw [vecDot_energyTensor M 0 c i hQ ω ξ, ← mul_assoc,
      mul_inv_cancel₀ (show sigmaBar M 0 ≠ 0 from (Annealed.sigmaBar M 0).2.ne'), one_mul]
    unfold volumeAverage
    rw [integral_congr_ae (g := fun x ↦ M.nu * vecNormSq (g x))
      (by filter_upwards [hgr] with x hx; rw [hx]), integral_const_mul]
    ring

/-- `(e.ex.mean)` on `Q = c + □_i` (08:249): `σ_i |𝔹_Q ξ|² ≤ 2 Z² σ_0 ξ·𝕐_Q ξ`. -/
theorem extwo_mean_det (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {c : Vec d} {i : ℤ}
    (hQ : cube c i ⊆ cube 0 0) {Z : ℝ}
    (hZ : 1 + homogErrorS (1 / 32) 1 c i (fun y ↦ coeffField M.nu 0 ω y - exjH ω c i) (sigmaBar M i) ≤ Z) :
    sigmaBar M i * vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c i) ω) ξ) ≤
      2 * Z ^ 2 * (sigmaBar M 0 * vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ)) := by
  obtain ⟨u, hu, hgr, -⟩ := extwo_restrict M ω ξ hQ
  have hD : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (0 : Vec d) 0
    rwa [compare_rotCube_one] at this
  have hsub : rotCube (1 : Mat d) c i ⊆ cube 0 0 := by rw [compare_rotCube_one]; exact hQ
  have h := exproj_mean (compare_isUniformlyElliptic_mono (coeffField_isUniformlyElliptic M.nu_pos 0 ω
    (cube_isDomain 0 0).2.1) hsub) M.nu_pos (Filter.Eventually.of_forall fun p ↦
      FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) (exjH_skew ω c i) (Annealed.sigmaBar M i).2 hZ u hu
  obtain ⟨h1, h2⟩ := extwo_cell_data M ω ξ hQ hgr
  have e1 : volumeAverageVec (rotCube (1 : Mat d) c i) u.grad = volumeAverageVec (cube c i) u.grad :=
    congrArg (fun U ↦ volumeAverageVec U u.grad) (compare_rotCube_one c i)
  have e2 : volumeAverage (rotCube (1 : Mat d) c i) (fun p ↦ vecNormSq (u.grad p)) =
      volumeAverage (cube c i) (fun p ↦ vecNormSq (u.grad p)) :=
    congrArg (fun U ↦ volumeAverage U (fun p ↦ vecNormSq (u.grad p))) (compare_rotCube_one c i)
  rw [e1, e2] at h
  rw [h1, h2]
  exact h

/-- `(e.ex.cacc)` on `U = c + □_{i+2}` with `T' = c + □_i` (08:253): `σ_0 ξ·𝕐_Q ξ ≤ C Z'^4 σ_{i+2} M(U;u)²`. -/
theorem extwo_cacc_det (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {c : Vec d} {i : ℤ},
      cube c (i + 2) ⊆ cube 0 0 → ∀ {Z : ℝ},
      1 + homogErrorS (1 / 32) 1 c (i + 2) (fun y ↦ coeffField M.nu 0 ω y - exjH ω c (i + 2))
        (sigmaBar M (i + 2)) ≤ Z →
      sigmaBar M 0 * vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ) ≤
        C * Z ^ 4 * sigmaBar M (i + 2) * cubeOscillation (cube c (i + 2)) (i + 2)
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
            (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ 2 := by
  obtain ⟨C, hC, H⟩ := exproj_cacc (d := d)
  refine ⟨C, hC, fun M ω ξ c i hU Z hZ ↦ ?_⟩
  obtain ⟨u, hu, hgr, hfun⟩ := extwo_restrict M ω ξ hU
  have hQ : cube c i ⊆ cube 0 0 := (AnomalousScaling.TwoLevel.chainA_cube_subset c (by omega : i ≤ i + 2)).trans hU
  have hsub : rotCube (1 : Mat d) c (i + 2) ⊆ cube 0 0 := by rw [compare_rotCube_one]; exact hU
  have h := H c (i + 2) _ (compare_isUniformlyElliptic_mono (coeffField_isUniformlyElliptic M.nu_pos 0 ω
    (cube_isDomain 0 0).2.1) hsub) M.nu M.nu_pos (Filter.Eventually.of_forall fun p ↦
      FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _ (exjH_skew ω c (i + 2)) _ Z (Annealed.sigmaBar M _).2 hZ u hu
    c (by rw [sub_self, norm_zero]; positivity)
  have hgr' : u.grad =ᵐ[volume.restrict (cube c i)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 :=
    ae_restrict_of_ae_restrict_of_subset (AnomalousScaling.TwoLevel.chainA_cube_subset c (by omega : i ≤ i + 2)) hgr
  obtain ⟨-, h2⟩ := extwo_cell_data M ω ξ hQ hgr'
  rw [h2]
  have e2 : volumeAverage (rotCube (1 : Mat d) c (i + 2 - 2)) (fun p ↦ vecNormSq (u.grad p)) =
      volumeAverage (cube c i) (fun p ↦ vecNormSq (u.grad p)) :=
    congrArg (fun U ↦ volumeAverage U (fun p ↦ vecNormSq (u.grad p))) ((compare_rotCube_one c _).trans
      (by rw [add_sub_cancel_right]))
  rw [e2] at h
  refine h.trans (le_of_eq ?_)
  have e3 : cubeOscillation (rotCube (1 : Mat d) c (i + 2)) (i + 2) u.toFun =
      cubeOscillation (cube c (i + 2)) (i + 2) u.toFun :=
    congrArg (fun U ↦ cubeOscillation U (i + 2) u.toFun) (compare_rotCube_one c _)
  rw [e3, exjwin_osc_congr (i + 2) hfun]
  rfl

end IntermittentField
