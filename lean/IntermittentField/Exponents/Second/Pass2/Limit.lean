module

public import IntermittentField.Exponents.Second.Step
public import IntermittentField.Zero.Comparison.Energy
import IntermittentField.Exponents.Conventions.Moment
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Second order, Pass 2: the viscosity limit of one cell, for one direction `ξ` (08:257)

For a unit vector `ξ` and a cell `Q` of `𝒞_{-N}(A_*)`, as `ν ↓ 0` the moments `𝔼|𝔹^ν_Q ξ|^p` and
`𝔼(ξ·𝕐^ν_Q ξ)^q` converge to those of `𝔹_Q ξ` (`inviscidCellMatrix`) and of `ξ·|Q|⁻¹𝓜(Q) ξ`
(`extwo_B_limit`, `extwo_Y_limit`), from the `L^p` convergence of the matrices
(`tendsto_cubeMatrix_inviscidCellMatrix`, `zcomp_tendsto_errY`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Moments converge along a family of matrices converging in every `L^r`, for a 1-Lipschitz functional. -/
theorem extwo_mom_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Filter ι}
    {Φ : Mat d → ℝ} (hΦL : ∀ A A', |Φ A - Φ A'| ≤ matrixOperatorNorm (A - A'))
    {Bν : ι → Ω → Mat d} {B : Ω → Mat d} (hf0 : ∀ ν ω, 0 ≤ Φ (Bν ν ω)) (hg0 : ∀ ω, 0 ≤ Φ (B ω))
    (hmeas : ∀ ν, AEMeasurable (fun ω ↦ Φ (Bν ν ω)) μ) (hg : AEMeasurable (fun ω ↦ Φ (B ω)) μ)
    (hLp : ∀ p : ℝ, 0 < p → Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Bν ν ω - B ω) ^ p) ∂μ)
      F (𝓝 0)) {p : ℝ} (hp : 1 ≤ p) (hfin : ∫⁻ ω, ENNReal.ofReal (Φ (B ω) ^ p) ∂μ < ⊤) :
    Tendsto (fun ν ↦ ∫⁻ ω, ENNReal.ofReal (Φ (Bν ν ω) ^ p) ∂μ) F
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Φ (B ω) ^ p) ∂μ)) := by
  refine exconv_tendsto_lintegral_rpow hp hmeas hg hf0 hg0 hfin ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLp p (by linarith))
    (fun _ ↦ zero_le) (fun ν ↦ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
  exact Real.rpow_le_rpow (abs_nonneg _) (hΦL _ _) (by linarith)

theorem extwo_abs_vecNorm_sub_le (A A' : Mat d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    |vecNorm (matVecMul A ξ) - vecNorm (matVecMul A' ξ)| ≤ matrixOperatorNorm (A - A') := by
  have h1 : matVecMul A ξ - matVecMul A' ξ = matVecMul (A - A') ξ := by
    ext i
    simp [matVecMul, sub_mul, Finset.sum_sub_distrib]
  have h2 := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (A - A') ξ
  rw [hξ, mul_one] at h2
  refine le_trans ?_ h2
  rw [← h1]
  simpa [vecNorm] using abs_norm_sub_norm_le (WithLp.toLp 2 (matVecMul A ξ) : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 (matVecMul A' ξ))

theorem extwo_abs_quad_sub_le (A A' : Mat d) {ξ : Vec d} (hξ : vecNorm ξ = 1) :
    |max (vecDot ξ (matVecMul A ξ)) 0 - max (vecDot ξ (matVecMul A' ξ)) 0| ≤ matrixOperatorNorm (A - A') := by
  have h1 : vecDot ξ (matVecMul A ξ) - vecDot ξ (matVecMul A' ξ) = vecDot ξ (matVecMul (A - A') ξ) := by
    simp only [vecDot, matVecMul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have h2 := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (A - A') ξ
  rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow, mul_one] at h2
  rw [← h1] at h2
  exact (abs_max_sub_max_le_abs _ _ _).trans h2

/-- The moments of `|𝔹^ν_Q ξ|` at `ν ↓ 0`. -/
theorem extwo_B_limit (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ),
      y - 0 ∈ cellIndex d (-N) (0 - 2) → ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
        (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ p) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
          (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ^ p) ∂M.P.toMeasure)) := by
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hc
  obtain ⟨Cf, hCf, HF⟩ := exconv_face_le d
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ξ hξ N hN y hy p hp ↦ ?_⟩
  have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  have hl : -N + 2 ≤ 0 := by omega
  have hQ : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := by
    have := (gndesc_cell_subset (x := 0) hl hy).2
    rwa [hz0] at this
  obtain ⟨hae, hLp⟩ := H γ hγ hle M hM hrot 0 (-N) y hQ
  have hbd : ∀ (ν : {v : ℝ // 0 < v}) ω, vecNorm (matVecMul (cubeMatrix ν.2 0 0
      (cube (latticePt (-N) y) (-N)) ω) ξ) ≤ Cf * (3 : ℝ) ^ N := fun ν ω ↦ by
    have hmat := cubeMatrix_eq_cellMatrix ν.2 hl hy ω
    rw [hz0] at hmat
    have := (HF ν.2 (n := -N) (m := 0) hl hy ω).1 ξ
    rw [← hmat, hξ, mul_one, sub_neg_eq_add, zero_add] at this
    exact this
  have hfc : Continuous fun A : Mat d ↦ vecNorm (matVecMul A ξ) := by unfold vecNorm matVecMul; fun_prop
  have hmeas : ∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦ vecNorm (matVecMul
      (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ)) M.P.toMeasure := fun ν ↦
    hfc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } 0 0
      (measurableSet_cube _ _) (by simpa using hQ))
  have hseq : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), by positivity⟩ : {v : ℝ // 0 < v})) atTop
      (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  have hconv : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ vecNorm (matVecMul
      (cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ)) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ))) :=
    hae.mono fun ω h ↦ (hfc.tendsto _).comp h
  have hg : AEMeasurable (fun ω ↦ vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ))
      M.P.toMeasure := aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ hmeas _)
    (hconv.mono fun ω h ↦ h.comp hseq)
  have := ivlim_neBot
  have hle' : ∀ᵐ ω ∂M.P.toMeasure, vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ≤
      Cf * (3 : ℝ) ^ N := hconv.mono fun ω h ↦ le_of_tendsto' h fun ν ↦ hbd ν ω
  have hint : ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ^ p)
      ∂M.P.toMeasure ≤ ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ p) := by
    refine (lintegral_mono_ae (hle'.mono fun ω h ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (vecNorm_nonneg _) h (by linarith)))).trans ?_
    simp
  exact extwo_mom_tendsto (Φ := fun A ↦ vecNorm (matVecMul A ξ))
    (fun A A' ↦ extwo_abs_vecNorm_sub_le A A' hξ) (fun _ _ ↦ vecNorm_nonneg _) (fun _ ↦ vecNorm_nonneg _)
    hmeas hg hLp hp (hint.trans_lt ENNReal.ofReal_lt_top)

/-- The moments of `ξ·𝕐^ν_Q ξ` at `ν ↓ 0`, for a cube `Q = c_y + □_{-N} ⊆ □_0`. -/
theorem extwo_Y_limit_sub (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ) (y : Fin d → ℤ),
      cube (latticePt (-N) y) (-N) ⊆ cube 0 0 → ∀ (q : ℝ), 1 ≤ q → ∀ B : ℝ≥0∞, B < ⊤ →
      (∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
        { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure ≤ B) →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
        { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
          ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N))) ξ)) 0 ^ q)
          ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, h0, H⟩ := zcomp_tendsto_errY d hd cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle M hM hrot μ hμ ξ hξ N y hQ q hq B hBt hB ↦ ?_⟩
  have hLp := H γ hγ hle M hM hrot 0 μ hμ (-N) y hQ
  set Yμ : (ℤ → ShellField d) → Mat d := fun ω ↦
    (volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N)) with hYμ
  have hmeasμ : Measurable fun ω ↦ max (vecDot ξ (matVecMul (Yμ ω) ξ)) 0 := by
    have : Measurable Yμ := by
      refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
      have h1 : Measurable fun ω ↦ μ ω (cube (latticePt (-N) y) (-N)) :=
        hμ.2.1 _ (measurableSet_cube _ _)
      have h2 : Measurable fun ω ↦ μ ω (cube (latticePt (-N) y) (-N)) a b :=
        (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h1)
      simpa [hYμ] using h2.const_mul _
    have hc' : Continuous fun A : Mat d ↦ max (vecDot ξ (matVecMul A ξ)) 0 := by
      unfold vecDot matVecMul; fun_prop
    exact hc'.measurable.comp this
  have hmeas : ∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦ max (vecDot ξ (matVecMul (energyTensor
      { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ)) 0) M.P.toMeasure :=
    fun ν ↦ ((equi_measurable_energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 _ _ ξ hQ).max
      measurable_const).aemeasurable
  have hnn : ∀ (ν : {v : ℝ // 0 < v}) ω, max (vecDot ξ (matVecMul (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0
      (cube (latticePt (-N) y) (-N)) ω) ξ)) 0 = vecDot ξ (matVecMul (energyTensor
      { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) := fun ν ω ↦
    max_eq_left (equi_energy_nonneg { M with nu := ν.1, nu_pos := ν.2 } 0 (-N) _ ξ hQ ω)
  -- finiteness of the limit moment: Minkowski with a fixed small viscosity
  have hLp' := hLp q (by linarith)
  have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ (-N, y) ν ω ^ q) ∂M.P.toMeasure < 1 :=
    hLp'.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨ν₀, hν₀⟩ := (ivlim_neBot.nonempty_of_mem hev)
  have hq0 : 0 < q := by linarith
  have hfin : ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul (Yμ ω) ξ)) 0 ^ q) ∂M.P.toMeasure < ⊤ := by
    have hpt : ∀ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul (Yμ ω) ξ)) 0 ^ q) ≤ 2 ^ (q - 1) *
        (ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor { M with nu := ν₀.1, nu_pos := ν₀.2 } 0
          (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) + ENNReal.ofReal (zcomp_errY M 0 μ (-N, y) ν₀ ω ^ q)) :=
      fun ω ↦ by
      have h1 := extwo_abs_quad_sub_le (energyTensor { M with nu := ν₀.1, nu_pos := ν₀.2 } 0
        (cube (latticePt (-N) y) (-N)) ω) (Yμ ω) hξ
      rw [hnn ν₀ ω] at h1
      have h2 : max (vecDot ξ (matVecMul (Yμ ω) ξ)) 0 ≤ vecDot ξ (matVecMul (energyTensor
          { M with nu := ν₀.1, nu_pos := ν₀.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) +
          zcomp_errY M 0 μ (-N, y) ν₀ ω := by
        have := (abs_le.1 h1).1
        change _ ≤ _ + matrixOperatorNorm _
        linarith
      have hf0 := equi_energy_nonneg { M with nu := ν₀.1, nu_pos := ν₀.2 } 0 (-N) _ ξ hQ ω
      rw [← ENNReal.ofReal_rpow_of_nonneg ((le_max_right _ _).trans' le_rfl) hq0.le,
        ← ENNReal.ofReal_rpow_of_nonneg hf0 hq0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (zcomp_errY_nonneg M 0 μ (-N, y) ν₀ ω) hq0.le]
      exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h2).trans ENNReal.ofReal_add_le) hq0.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
    have hme : Measurable fun ω ↦ ENNReal.ofReal (zcomp_errY M 0 μ (-N, y) ν₀ ω ^ q) :=
      (((zcomp_measurable_errY M 0 μ hμ.2.1 (-N, y) hQ ν₀)).pow_const q).ennreal_ofReal
    rw [lintegral_add_right _ hme]
    exact ENNReal.add_lt_top.2 ⟨(hB ν₀).trans_lt hBt, hν₀.trans ENNReal.one_lt_top⟩
  refine (extwo_mom_tendsto (Φ := fun A ↦ max (vecDot ξ (matVecMul A ξ)) 0)
    (fun A A' ↦ extwo_abs_quad_sub_le A A' hξ) (fun ν ω ↦ le_max_right _ _) (fun ω ↦ le_max_right _ _)
    (fun ν ↦ hmeas ν) hmeasμ.aemeasurable (fun p hp ↦ hLp p hp) hq hfin).congr fun ν ↦ by
    simp only [hnn]

/-- The moments of `ξ·𝕐^ν_Q ξ` at `ν ↓ 0`, for a cell `Q ⊆ □_0` of scale `-N`. -/
theorem extwo_Y_limit (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ),
      y - 0 ∈ cellIndex d (-N) (0 - 2) → ∀ (q : ℝ), 1 ≤ q → ∀ B : ℝ≥0∞, B < ⊤ →
      (∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
        { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure ≤ B) →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (vecDot ξ (matVecMul (energyTensor
        { M with nu := ν.1, nu_pos := ν.2 } 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ q) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
          ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N))) ξ)) 0 ^ q)
          ∂M.P.toMeasure)) := by
  obtain ⟨γ₀, h0, H⟩ := extwo_Y_limit_sub d hd cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle M hM hrot μ hμ ξ hξ N hN y hy q hq B hBt hB ↦ ?_⟩
  refine H γ hγ hle M hM hrot μ hμ ξ hξ N y ?_ q hq B hBt hB
  have := (gndesc_cell_subset (x := 0) (n := -N) (s := 0) (by omega) hy).2
  rwa [TwoLevel.latticePt_zero] at this

/-- The inviscid cell matrix is (almost) measurable in the shells. -/
theorem extwo_inviscid_aemeasurable (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (N : ℤ), 2 ≤ N → ∀ (y : Fin d → ℤ), y - 0 ∈ cellIndex d (-N) (0 - 2) →
      AEMeasurable (fun ω ↦ inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) M.P.toMeasure := by
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot N hN y hy ↦ ?_⟩
  have hz0 : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  have hQ : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := by
    have := (gndesc_cell_subset (x := 0) (by omega : -N + 2 ≤ 0) hy).2
    rwa [hz0] at this
  have hseq : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), by positivity⟩ : {v : ℝ // 0 < v})) atTop
      (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  have hmeas : ∀ ν : {v : ℝ // 0 < v}, AEMeasurable
      (fun ω ↦ cubeMatrix ν.2 0 0 (cube (latticePt (-N) y) (-N)) ω) M.P.toMeasure := fun ν ↦
    gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } 0 0 (measurableSet_cube _ _)
      (by simpa using hQ)
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ hmeas _)
    ((H γ hγ hle M hM hrot 0 (-N) y hQ).1.mono fun ω h ↦ h.comp hseq)

/-- The normalised energy measure of a cell is measurable in the shells. -/
theorem extwo_energyMeasure_meas {d : ℕ} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) (Q : Set (Vec d)) (hQ : MeasurableSet Q) :
    Measurable fun ω ↦ (volume Q).toReal⁻¹ • μ ω Q := by
  refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
  have h1 : Measurable fun ω ↦ μ ω Q := hμ _ hQ
  have h2 : Measurable fun ω ↦ μ ω Q a b := (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h1)
  simpa using h2.const_mul _

end IntermittentField
