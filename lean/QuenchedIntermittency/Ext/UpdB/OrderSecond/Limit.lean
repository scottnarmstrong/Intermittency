module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Lengths.GramSde.Eq.Step
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax

/-!
# The limit of vanishing viscosity for the oscillations and the spatial averages

`sections/12-order.tex`, Steps 8.2 and 8.3 use Theorem 3.1(a), (b) of *The intermittent field* along
`ν ↓ 0`: the oscillations of the solution on the cubes of `□_0` converge almost surely, and the
comparison (e.spatial.directions) of the spatial average with the structure function holds at
`ν = 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The solution `u^ν_0[ξ]` on the unit cube at a positive viscosity. -/
noncomputable abbrev orderViscousSolution [NeZero d] (ν : {v : ℝ // 0 < v}) (ξ : Vec d)
    (ω : ℤ → ShellField d) : Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0

theorem order_measurable_oscillation [NeZero d] {c : Vec d} {l : ℤ} (hc : cube c l ⊆ cube 0 0)
    (ξ : Vec d) (ν : {v : ℝ // 0 < v}) :
    Measurable fun ω : ℤ → ShellField d ↦ cubeOscillation (cube c l) l (orderViscousSolution ν ξ ω) :=
  exosc_measurable_oscillation (measurableSet_cube c l) (cube_isDomain c l).2.1
    (ENNReal.toReal_pos (volume_cube_pos c l).ne' (volume_cube_lt_top c l).ne) hc ξ l ν

/-- Almost surely the oscillations on all cubes of `□_0` converge as `ν ↓ 0`. -/
theorem order_ae_tendsto_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ cubeOscillation (cube c l) l (orderViscousSolution ν ξ ω))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω))) := by
  obtain ⟨γA, hγA, H⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, -, H⟩ := H γ hγ hle
  filter_upwards [(H M hM hrot).1] with ω hω ξ c l hc
  obtain ⟨hu, -, hlim⟩ := (hω 0 ξ).1
  have hbdd := (cube_isDomain c l).2.1
  have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
  refine exosc_tendsto_oscillation (measurableSet_cube c l) (ENNReal.toReal_pos (volume_cube_pos c l).ne' (volume_cube_lt_top c l).ne)
    hbdd.measure_lt_top.ne hc l (fun ν ↦ ?_) (exosc_memLp_of_continuous (measurableSet_cube c l) hbdd hu) hlim
  exact (exosc_memLp_of_continuous (measurableSet_cube c l) hbdd hℓ).add
    ((Lp.memLp (DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0)
      (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))).mono_measure
        (Measure.restrict_mono_set _ hc))

/-- The oscillations at `ν = 0` are measurable in the realization. -/
theorem order_aemeasurable_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ c : Vec d) (l : ℤ), cube c l ⊆ cube 0 0 →
        AEMeasurable (fun ω ↦ cubeOscillation (cube c l) l (inviscidSolution 0 ξ ω)) M.P.toMeasure := by
  obtain ⟨γA, hγA, H⟩ := order_ae_tendsto_oscillation d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ξ c l hc ↦ ?_⟩
  obtain ⟨ν, hν⟩ := order_exists_seq_viscosity
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun j ↦ (order_measurable_oscillation hc ξ (ν j)).aemeasurable) ?_
  filter_upwards [H γ hγ hle M hM hrot] with ω hω using (hω ξ c l hc).comp hν

theorem order_continuous_cellNorm (ξ : Vec d) : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
  unfold vecNorm matVecMul
  fun_prop

/-- **(e.spatial.directions) at `ν = 0`.** For `p ≥ 2` and unit vectors `e'`, `ξ`,
`d ^ (-p / 2) 𝒮⁰_p(N) ≤ E X⁰_N(p; ξ) ≤ d ^ (p / 2) 𝒮⁰_p(N)`. -/
theorem order_inviscid_directions (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * inviscidStructureFn M e' p N hN ≤
          ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ∂M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p N hN := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  obtain ⟨γ₁, hγ₁, HF⟩ := exconv_frob_zero d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HL⟩ := scale_limit d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HT⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot e' ξ he hξ p hp N hN ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hp₀ : 0 ≤ p := zero_le_two.trans hp
  have hl : -N + 2 ≤ 0 := by omega
  have hfin := (finite_cellIndex d (-N) (0 - 2)).to_subtype
  have := Fintype.ofFinite (cellIndex d (-N) (0 - 2))
  constructor
  · have := ivlim_neBot
    have hcont := (order_continuous_cellNorm ξ).rpow_const (p := p) fun _ ↦ Or.inr hp₀
    have hz : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
    have hB (ν : {v : ℝ // 0 < v}) (y : cellIndex d (-N) (0 - 2)) (ω : ℤ → ShellField d) :
        cellMatrix ν.2 hl (z := 0) (z' := y) (by simp) ω =
          cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω := by
      simpa only [hz] using (cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := y.1) (by simp) ω).symm
    have hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (0 - 2))
        fun y ↦ vecNorm (matVecMul (cellMatrix ν.2 hl (z := 0) (z' := y) (by simp) ω) ξ) ^ p) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ∂M.P.toMeasure)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence
        (fun _ ↦ ENNReal.ofReal ((C * (3 : ℝ) ^ (0 - -N)) ^ p))
        (Eventually.of_forall fun ν ↦ exconv_measurable_cellAvg { M with nu := ν.1, nu_pos := ν.2 } hl
          hcont.measurable) (Eventually.of_forall fun ν ↦ Eventually.of_forall fun ω ↦
          ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ ?_)) ?_ ?_
      · refine Real.rpow_le_rpow (vecNorm_nonneg _) ?_ hp₀
        simpa only [hξ, mul_one] using (HC ν.2 hl (y := y.1) (by simp) ω).1 ξ
      · rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_ne_top
      · filter_upwards [(ae_all_iff (ι := cellIndex d (-N) (0 - 2))).2 fun y ↦
          (HT γ hγ hle.2.2 M hM hrot 0 (-N) y (by
            simpa only [hz] using (gndesc_cell_subset (x := 0) hl (y := y.1) (by simp)).2)).1] with ω hω
        simp only [inviscidSpatialAvg, hB, cellAvg, finsum_eq_sum_of_fintype]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_finsetSum _ fun y _ ↦ (hcont.tendsto _).comp (hω y)).div_const _)
    refine le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (HL γ hγ hle.2.1 M hM hrot e' he p
      (by linarith only [hp]) N hN) (Or.inr ENNReal.ofReal_ne_top)) hlim (Eventually.of_forall fun ν ↦ ?_)
    have h₁ := columns_signedPerm_moment_bounds hd hcstar { M with nu := ν.1, nu_pos := ν.2 } hM hrot hl hp ξ hξ
    have h₂ := columns_signedPerm_moment_bounds hd hcstar { M with nu := ν.1, nu_pos := ν.2 } hM hrot hl hp e' he
    exact (mul_le_mul' le_rfl h₂.2.2.2).trans h₁.1
  · have h := (HF γ hγ hle.1 M hM hrot e' e' he he p hp 0 (-N) hl).2
    rw [exexist_inv_congr M e' p (show 0 - -N = N by ring) _ hN] at h
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans h
    simp only [inviscidSpatialAvg, cellAvg, finsum_eq_sum_of_fintype]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (vecNorm_nonneg _)
      ?_ hp₀) (Nat.cast_nonneg _)
    have h₁ := exconv_vecNorm_transpose_le_frobNorm
      (matTranspose (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω)) hξ
    exact h₁.trans_eq (MatrixChaos.gram_frobNorm_transpose _)

end QuenchedIntermittency
