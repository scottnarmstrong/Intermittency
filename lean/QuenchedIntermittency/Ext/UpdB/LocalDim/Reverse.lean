module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Conventions.Ratio
import IntermittentField.Exponents.Joining.Window.Det
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.Step4.ProbY
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Exponents.Second.Det
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Zero.Comparison.Limit
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The oscillation of a cube is bounded by its mass

The second estimate of (e.l.cells), `sections/11-large.tex:39-43`: *The intermittent field*'s
oscillation bound `exproj_osc` on one cube at positive viscosity, the tail of its error variable,
and the passage to zero viscosity for a closed condition on the energy tensor and the oscillations.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- *The intermittent field* (11.12) on a cube `c + □_i ⊆ □_0`, at positive viscosity, with the
diffusivity ratio. -/
private theorem qidim_osc_det (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ω : ℤ → ShellField d) (ξ c : Vec d) (i : ℤ), i ≤ 0 → cube c i ⊆ cube 0 0 → ∀ K : ℝ,
      exjZ M (N := 0) (fun _ ↦ c) i ω ≤ K →
      cubeOscillation (cube c i) i (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω)
          (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ 2 ≤
        C * (3 : ℝ) ^ (-(γ * i)) * K ^ 2 *
          vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ) := by
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hc
  obtain ⟨C, hC, HO⟩ := exproj_osc (d := d)
  refine ⟨γ₁, 2 * C, hγ₁, by positivity, fun γ hγ hle M hM hrot ω ξ c i hi hQ K hZ ↦ ?_⟩
  obtain ⟨u, hu, hgr, hfun⟩ := extwo_restrict M ω ξ hQ
  have hsub : rotCube (1 : Mat d) c i ⊆ cube 0 0 := by rw [compare_rotCube_one]; exact hQ
  have h := HO c i _ (compare_isUniformlyElliptic_mono (coeffField_isUniformlyElliptic M.nu_pos 0 ω
    (cube_isDomain 0 0).2.1) hsub) M.nu M.nu_pos (Eventually.of_forall fun p ↦
      FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _ (exjH_skew ω c i) _ K
      (Annealed.sigmaBar M i).2 ((exjZ_ge M (N := 0) (fun _ ↦ c) i ω 0).trans hZ) u hu
  have hosc := congrArg (fun U ↦ cubeOscillation U i u.toFun) (compare_rotCube_one c i)
  have havg := congrArg (fun U ↦ volumeAverage U fun p ↦ vecNormSq (u.grad p))
    (compare_rotCube_one c i)
  rw [hosc, havg, exjwin_osc_congr i hfun, ← (extwo_cell_data M ω ξ hQ hgr).2] at h
  change sigmaBar M i * _ ≤ _ at h
  have hσ : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hY := equi_energy_nonneg M 0 i c ξ hQ ω
  have hrat := (HR γ hγ hle M hM hrot 0 i hi).1
  rw [show γ * (((0 : ℤ) : ℝ) - (i : ℝ)) = -(γ * i) by push_cast; ring] at hrat
  refine le_of_mul_le_mul_left (h.trans ?_) hσ
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat hY)
    (by positivity : 0 ≤ C * K ^ 2)).trans_eq (by ring)

/-- Along some viscosities decreasing to zero, the energy tensor of one cube converges almost surely
to its normalized energy mass. The centre of the cube is arbitrary. -/
private theorem qidim_energyTensor_seq (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (c : Vec d) (i : ℤ), cube c i ⊆ cube 0 0 →
      ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun k ↦ energyTensor
          { M with nu := (ν k).1, nu_pos := (ν k).2 } 0 (cube c i) ω) atTop
          (𝓝 ((volume (cube c i)).toReal⁻¹ • μ ω (cube c i))) := by
  obtain ⟨_, γ₀, -, hγ₀, H⟩ := isEnergyMeasure_properties d hd cstar hc
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot μ hμ c i hQ ↦ ?_⟩
  have hV : 0 < (volume (cube c i)).toReal := by rw [TwoLevel.chain_volume_cube]; positivity
  have hL := ((H γ hγ hle M hM hrot μ hμ).2.1 c ((3 : ℝ) ^ i / 2) (by positivity)
    (by rw [← zcomp_cube_eq_ball]; exact hQ.trans subset_closure)).1 1 one_pos
  rw [← zcomp_cube_eq_ball] at hL
  let Mk (ν : {v : ℝ // 0 < v}) : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  let D (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : Mat d :=
    (volume (cube c i)).toReal • energyTensor (Mk ν) 0 (cube c i) ω - μ ω (cube c i)
  have hE (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
      (ν.1 / sigmaBar (Mk ν) 0) • (Matrix.of fun a b ↦
        ∫ x in cube c i, ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
          μ ω (cube c i) = D ν ω := by
    ext a b
    simp only [D, Mk, energyTensor, volumeAverageMat, volumeAverage, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    field_simp
  have hD (ν : {v : ℝ // 0 < v}) : Measurable (D ν) := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    have h₁ := gncells_measurable_energyTensor (Mk ν) 0 i c hQ a b
    have h₂ := measurable_pi_iff.1 (measurable_pi_iff.1 (hμ.2.1 _ (measurableSet_cube c i)) a) b
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (h₁.const_mul _).sub h₂
  replace hL : Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (D ν ω)) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
    hL.congr fun ν ↦ lintegral_congr fun ω ↦ by rw [Real.rpow_one, ← hE ν ω]
  let νs (k : ℕ) : {v : ℝ // 0 < v} := ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hseq : Tendsto νs atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (νs k).2⟩)
  obtain ⟨ns, hns, hae⟩ := quenched_seq_ae (P := M.P.toMeasure) (Finset.univ : Finset Unit)
    (e := fun k _ ω ↦ matrixOperatorNorm (D (νs k) ω)) (fun _ _ _ ↦ matrixOperatorNorm_nonneg _)
    (fun k _ ↦ ShellField.continuous_matrixOperatorNorm.measurable.comp (hD (νs k)))
    (fun _ _ ↦ hL.comp hseq)
  refine ⟨fun k ↦ νs (ns k), hseq.comp hns.tendsto_atTop, hae.mono fun ω hω ↦ ?_⟩
  have h := (quenched_tendsto_of_opNorm (hω () (Finset.mem_univ _))).const_smul
    (volume (cube c i)).toReal⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hV.ne', one_smul] using h

/-- The failure probability of the oscillation bound of one cube at viscosity zero. -/
private theorem qidim_prob_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (c : Vec d) (i : ℤ), i ≤ 0 → cube c i ⊆ cube 0 0 → ∀ t : ℝ, 1 ≤ t →
      M.P.toMeasure {ω | ¬ ∀ ξ : Vec d,
        cubeOscillation (cube c i) i (inviscidSolution 0 ξ ω) ^ 2 ≤
          C' * (3 : ℝ) ^ (-(γ * i)) * (C * (1 + t) ^ 6) ^ 2 *
            vecDot ξ (matVecMul ((volume (cube c i)).toReal⁻¹ • μ ω (cube c i)) ξ)} ≤
        ENNReal.ofReal (C * Real.exp (-t)) := by
  obtain ⟨C, γt, hC, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γ₁, C', hγ₁, hC', HD⟩ := qidim_osc_det d hd cstar hc
  obtain ⟨γ₂, hγ₂, HY⟩ := qidim_energyTensor_seq d hd cstar hc
  obtain ⟨γ₃, hγ₃, HO⟩ := quenched_osc_tendsto d hd cstar hc.1
  refine ⟨C, C', min (min γt γ₁) (min γ₂ γ₃), hC, hC',
    lt_min (lt_min hγt hγ₁) (lt_min hγ₂ hγ₃), fun γ hγ hle M hM hrot μ hμ c i hi hQ t ht ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hlet, hle₁⟩, hle₂, hle₃⟩ := hle
  obtain ⟨ν, hν, hY⟩ := HY γ hγ hle₂ M hM hrot μ hμ c i hQ
  let Mk (k : ℕ) : ABKModel d := { M with nu := (ν k).1, nu_pos := (ν k).2 }
  let K := C' * (3 : ℝ) ^ (-(γ * i)) * (C * (1 + t) ^ 6) ^ 2
  let F : Set (Mat d × (Vec d → ℝ)) :=
    {x | ∀ ξ : Vec d, x.2 ξ ^ 2 ≤ K * vecDot ξ (matVecMul x.1 ξ)}
  have hF : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    refine isClosed_iInter fun ξ ↦ isClosed_le (by fun_prop) ?_
    simp only [vecDot, matVecMul]
    fun_prop
  refine quenched_closed_limit M.P.toMeasure hF
    (X := fun k ω ↦ (energyTensor (Mk k) 0 (cube c i) ω, fun ξ ↦ cubeOscillation (cube c i) i
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
        (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) ξ 0)))
    (X' := fun ω ↦ ((volume (cube c i)).toReal⁻¹ • μ ω (cube c i),
      fun ξ ↦ cubeOscillation (cube c i) i (inviscidSolution 0 ξ ω))) ?_
    (Eventually.of_forall fun k ↦ (measure_mono ?_).trans (HT γ (Mk k) hM hrot hlet c i hi t ht))
  · filter_upwards [hY, HO γ hγ hle₃ M hM hrot] with ω h₁ h₂
    exact h₁.prodMk_nhds (tendsto_pi_nhds.2 fun ξ ↦ (h₂ ξ c i hQ).comp hν)
  · intro ω hω
    by_contra hZ
    exact hω fun ξ ↦ HD γ hγ hle₁ (Mk k) hM hrot ω ξ c i hi hQ _ (not_lt.1 hZ)

/-- Almost surely, at all large depths `j` and for every slope, the squared scaled oscillation on the
cube of scale `2 - j` about a cell of depth `j` is bounded by its normalized mass
(`11-large.tex:39-43`). -/
theorem qidim_oscillation_le_mass (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
        cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ⊆ cube 0 0 → ∀ ξ : Vec d,
        cubeOscillation (cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))) (2 - (j : ℤ))
            (inviscidSolution 0 ξ ω) ^ 2 ≤
          C * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) * vecDot ξ (matVecMul
            ((volume (cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)))).toReal⁻¹ •
              μ ω (cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)))) ξ) := by
  obtain ⟨C, C', γ₀, hC, hC', hγ₀, H⟩ := qidim_prob_osc d hd cstar hc
  obtain ⟨_, γ₁, -, hγ₁, HP⟩ := isEnergyMeasure_properties d hd cstar hc
  let L : ℝ := d * Real.log 3 + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
  refine ⟨C' * C ^ 2 * (2 * L + 1) ^ 12, min γ₀ γ₁, by positivity, lt_min hγ₀ hγ₁,
    fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  let U (j : ℕ) (y : Fin d → ℤ) := cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))
  let B (j : ℕ) (t : ℝ) (y : Fin d → ℤ) : Set (ℤ → ShellField d) := {ω | ¬ ∀ ξ : Vec d,
    cubeOscillation (U j y) (2 - (j : ℤ)) (inviscidSolution 0 ξ ω) ^ 2 ≤
      C' * (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) * (C * (1 + t) ^ 6) ^ 2 *
        vecDot ξ (matVecMul ((volume (U j y)).toReal⁻¹ • μ ω (U j y)) ξ)}
  have hbc := quenched_bc_cells (P := M.P.toMeasure) d hC (L := L) rfl 2
    (E := fun j t ↦ {ω | ∃ y ∈ cellIndex d (-(j : ℤ)) 0, U j y ⊆ cube 0 0 ∧ ω ∈ B j t y})
    (fun j hj t ht ↦ by
      classical
      have hS := finite_cellIndex d (-(j : ℤ)) 0
      refine (measure_mono (t := ⋃ y ∈ hS.toFinset.filter fun y ↦ U j y ⊆ cube 0 0, B j t y)
        ?_).trans ?_
      · rintro ω ⟨y, hy, hU, hω⟩
        exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hy, hU⟩, hω⟩
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y hy ↦
        H γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ _ _ (by omega)
          (Finset.mem_filter.1 hy).2 t ht).trans ?_)
      rw [nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hS]
      gcongr
      exact Finset.filter_subset _ _)
  filter_upwards [hbc, (HP γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1] with ω hω hpsd
  filter_upwards [hω] with j hj y hy hU ξ
  have h : ω ∉ B j (L * ((j : ℝ) + 2)) y := fun h ↦ hj ⟨y, hy, hU, h⟩
  refine (not_not.1 h ξ).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have h₁ : 1 + L * ((j : ℝ) + 2) ≤ (2 * L + 1) * ((j : ℝ) + 3) := by
      nlinarith only [hL, Nat.cast_nonneg (α := ℝ) j]
    calc C' * (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) * (C * (1 + L * ((j : ℝ) + 2)) ^ 6) ^ 2
        = C' * C ^ 2 * (1 + L * ((j : ℝ) + 2)) ^ 12 *
            (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) := by ring
      _ ≤ C' * C ^ 2 * ((2 * L + 1) * ((j : ℝ) + 3)) ^ 12 *
            (3 : ℝ) ^ (-(γ * ((2 - (j : ℤ) : ℤ) : ℝ))) := by gcongr
      _ = _ := by ring
  · exact extwo_quad_nonneg ((hpsd _ (measurableSet_cube _ _)).smul
      (inv_nonneg.2 ENNReal.toReal_nonneg)) ξ

end QuenchedIntermittency
