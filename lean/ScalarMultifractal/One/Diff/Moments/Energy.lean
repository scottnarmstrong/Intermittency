module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Diff.Moments.Grid
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowCD.Energy
import IntermittentField.Exponents.Joining.Window.Pair
import IntermittentField.Exponents.Projections.Coefficients
import QuenchedIntermittency.Moments.Window.Spatial.Det

/-! # The masses of a cell and of a window at positive viscosity (Section 14.2, Steps 2b, 2e)

Source: `sections/14b-one.tex:286-294, 318-319`. For `μ = μ^ν_ξ` and the gradient `∇u` of the solution in
`D = □_0`: the mass of a cell `I = c + □_s` is bounded by the projections of `∇u` on `W_I = c + □_{s+2}` of
the depths `≤ T` and by the mass of `W_I`; and the square of the normalized oscillation of `u` on a cube is
at most `C Z² σ̄_0 μ(W)/(σ̄_l |W|)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ} [NeZero d]

/-- The gradient of the solution in `D = □_0` with the cutoff `0` and the boundary value `ξ · x`. -/
@[expose] noncomputable def viscousGrad (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Vec d → Vec d :=
  solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0

/-- The solution in `D` as a Sobolev function. -/
theorem exists_viscousSolution (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∃ u : H1Function (cube (0 : Vec d) 0),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 0) u 0 ∧
      u.grad =ᵐ[volume.restrict (cube 0 0)] viscousGrad M ω ξ := by
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain (0 : Vec d) 0).2.1
  obtain ⟨u, -, hu, -, -, -, hg, -⟩ := exjwin_pair _ _ ha ha ξ
  exact ⟨u, hu, hg⟩

theorem integrableOn_viscousGrad (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) (j : Fin d) :
    IntegrableOn (fun x ↦ viscousGrad M ω ξ x j) (cube 0 0) := by
  obtain ⟨u, -, hg⟩ := exists_viscousSolution M ω ξ
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  exact ((u.gradMemL2 j).integrable (by norm_num)).congr (hg.mono fun x hx ↦ congrFun hx j)

/-- The mass of a cube by the mean of the energy density. -/
private theorem slope_cube (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {c : Vec d} {k : ℤ}
    (hQ : cube c k ⊆ cube 0 0) {g : Vec d → Vec d}
    (hg : g =ᵐ[volume.restrict (cube c k)] viscousGrad M ω ξ) :
    slopeViscousMeasure M ω ξ (cube c k) = ENNReal.ofReal (sigmaBar M 0)⁻¹ * (volume (cube c k) *
      ENNReal.ofReal (M.nu * volumeAverage (cube c k) fun x ↦ vecNormSq (g x))) := by
  have hv : (volume (cube c k)).toReal ≠ 0 := by
    rw [TwoLevel.chain_volume_cube]
    positivity
  rw [slopeViscousMeasure_apply M ω ξ (measurableSet_cube _ _) hQ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_energyDensity M ω ξ).mono_set hQ)
      (.of_forall fun x ↦ energyDensity_nonneg M ω ξ x)]
  congr 1
  nth_rw 1 [← ENNReal.ofReal_toReal (TwoLevel.chain_volume_cube_ne_top c k)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, volumeAverage, mul_left_comm,
    mul_inv_cancel_left₀ hv, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [energyDensity, hx]; rfl)

omit [NeZero d] in
private theorem depthEnergy_congr {x : Vec d} {i : ℤ} {F G : Vec d → Vec d}
    (h : F =ᵐ[volume.restrict (cube x i)] G) (n : ℕ) : depthEnergy x i F n = depthEnergy x i G n := by
  unfold depthEnergy
  congr 1
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  rw [compare_rotCube_one]
  congr 2
  funext j
  have hs := (cube_cellPartition (by omega : i - (n : ℤ) ≤ i) x).2.1 z hz
  exact congrArg _ (integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs h).mono
    fun y hy ↦ by simp only [hy]))

/-- **The mass of a cell** by the projections of the gradient on its neighbourhood (e.dif0.split). -/
theorem exists_slope_cell_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ c : Vec d) (s : ℤ),
      cube c (s + 2) ⊆ cube 0 0 → ∀ T : ℕ,
      slopeViscousMeasure M ω ξ (cube c s) ≤
        ENNReal.ofReal (C * (sigmaBar M (s + 2) / sigmaBar M 0) *
            qiresampleZ M (s + 2) 0 (N := 0) (fun _ ↦ c) ω ^ 4) * volume (cube c s) *
          ∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) *
            depthEnergy c (s + 2) (viscousGrad M ω ξ) n +
        ENNReal.ofReal (C * (3 : ℝ) ^ (-(T : ℝ) / 2) *
            qiresampleZ M (s + 2) 0 (N := 0) (fun _ ↦ c) ω ^ 6) *
          slopeViscousMeasure M ω ξ (cube c (s + 2)) := by
  obtain ⟨C, hC, H⟩ := exists_energy_le_depthEnergy d
  refine ⟨C, hC, fun M ω ξ c s hsub T ↦ ?_⟩
  set Z := qiresampleZ M (s + 2) 0 (N := 0) (fun _ ↦ c) ω
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hσ : 0 < sigmaBar M (s + 2) := (Annealed.sigmaBar M (s + 2)).2
  have hcs : cube c s ⊆ cube c (s + 2) := TwoLevel.chainA_cube_subset c (by omega)
  obtain ⟨u, hu, hg⟩ := exists_viscousSolution M ω ξ
  have hsub' : rotCube 1 c (s + 2) ⊆ cube 0 0 := by rwa [compare_rotCube_one]
  have hop : IsOpen (rotCube (1 : Mat d) c (s + 2)) := (rotCube_isDomain (one_mem _) c (s + 2)).1
  have h := H c (s + 2) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (rotCube_isDomain (one_mem _) c (s + 2)).2.1) M.nu M.nu_pos
    (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _
    (qiresample_H_skew ω c (s + 2) 0) (sigmaBar M (s + 2)) Z hσ
    (qiresampleZ_ge M (s + 2) 0 (N := 0) (fun _ ↦ c) ω 0) (u.restrict hop hsub')
    (isDivFormWeakSolutionOn_restrict hop hsub' hu) c (by rw [sub_self, norm_zero]; positivity) T
  have hgs : (u.restrict hop hsub').grad =ᵐ[volume.restrict (cube c (s + 2))] viscousGrad M ω ξ :=
    ae_restrict_of_ae_restrict_of_subset hsub hg
  simp only [compare_rotCube_one, add_sub_cancel_right, depthEnergy_congr hgs] at h
  rw [slope_cube M ω ξ (hcs.trans hsub) (ae_restrict_of_ae_restrict_of_subset hcs hgs),
    slope_cube M ω ξ hsub hgs]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [show C * (sigmaBar M (s + 2) / sigmaBar M 0) * Z ^ 4 =
      (sigmaBar M 0)⁻¹ * (C * Z ^ 4 * sigmaBar M (s + 2)) by ring,
      ENNReal.ofReal_mul (inv_nonneg.2 hσ0.le)]
    ring
  · rw [show C * (3 : ℝ) ^ (-(T : ℝ) / 2) * Z ^ 6 = C * Z ^ 6 * (3 : ℝ) ^ (-(T : ℝ) / 2) by ring]
    have : volume (cube c s) ≤ volume (cube c (s + 2)) := measure_mono hcs
    calc _ = ENNReal.ofReal (C * Z ^ 6 * (3 : ℝ) ^ (-(T : ℝ) / 2)) * (ENNReal.ofReal (sigmaBar M 0)⁻¹ *
          (volume (cube c s) * ENNReal.ofReal (M.nu * volumeAverage (cube c (s + 2)) fun x ↦
            vecNormSq ((u.restrict hop hsub').grad x)))) := by ring
      _ ≤ _ := by gcongr

/-- **The oscillation on a cube** by its mass. -/
theorem exists_oscillation_sq_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ c : Vec d) (l : ℤ),
      cube c l ⊆ cube 0 0 → ∀ u : H1Function (cube (0 : Vec d) 0),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 0) u 0 →
      u.grad =ᵐ[volume.restrict (cube 0 0)] viscousGrad M ω ξ →
      ENNReal.ofReal (cubeOscillation (cube c l) l u.toFun) ^ 2 ≤
        ENNReal.ofReal (C * (sigmaBar M 0 / sigmaBar M l) *
            qiresampleZ M l 0 (N := 0) (fun _ ↦ c) ω ^ 2) *
          (slopeViscousMeasure M ω ξ (cube c l) / volume (cube c l)) := by
  obtain ⟨C, hC, H⟩ := exproj_osc (d := d)
  refine ⟨C, hC, fun M ω ξ c l hsub u hu hg ↦ ?_⟩
  set Z := qiresampleZ M l 0 (N := 0) (fun _ ↦ c) ω
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hsub' : rotCube 1 c l ⊆ cube 0 0 := by rwa [compare_rotCube_one]
  have hop : IsOpen (rotCube (1 : Mat d) c l) := (rotCube_isDomain (one_mem _) c l).1
  have h := H c l (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (rotCube_isDomain (one_mem _) c l).2.1) M.nu M.nu_pos
    (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _
    (qiresample_H_skew ω c l 0) (sigmaBar M l) Z hσ
    (qiresampleZ_ge M l 0 (N := 0) (fun _ ↦ c) ω 0) (u.restrict hop hsub')
    (isDivFormWeakSolutionOn_restrict hop hsub' hu)
  have hgs : (u.restrict hop hsub').grad =ᵐ[volume.restrict (cube c l)] viscousGrad M ω ξ :=
    ae_restrict_of_ae_restrict_of_subset hsub hg
  simp only [compare_rotCube_one] at h
  have hv0 : volume (cube c l) ≠ 0 := by
    intro h0
    have := TwoLevel.chain_volume_cube c l
    rw [h0, ENNReal.toReal_zero] at this
    exact absurd this.symm (by positivity)
  have hosc : 0 ≤ cubeOscillation (cube c l) l u.toFun := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rw [slope_cube M ω ξ hsub hgs, mul_left_comm, mul_comm (volume _),
    ENNReal.mul_div_cancel_right hv0 (TwoLevel.chain_volume_cube_ne_top c l),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hσ0.le), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow hosc]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := M.nu * volumeAverage (cube c l) fun x ↦ vecNormSq ((u.restrict hop hsub').grad x)
  have h' : sigmaBar M l * cubeOscillation (cube c l) l u.toFun ^ 2 ≤ C * Z ^ 2 * E := h
  calc _ = (sigmaBar M l)⁻¹ * (sigmaBar M l * cubeOscillation (cube c l) l u.toFun ^ 2) := by
        rw [inv_mul_cancel_left₀ hσ.ne']
    _ ≤ (sigmaBar M l)⁻¹ * (C * Z ^ 2 * E) := mul_le_mul_of_nonneg_left h' (inv_nonneg.2 hσ.le)
    _ = _ := by field_simp

end ScalarMultifractal.One.Diff.Moments
