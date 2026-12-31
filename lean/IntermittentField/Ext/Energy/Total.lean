module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Ext.Energy.Tiling
import IntermittentField.Ext.Energy.Lower
import IntermittentField.Ext.Energy.Trace
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Exponents.Second.Pass2.Cell
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Window.Objects
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The total energy of the dissipation measure (08:248–250, `(e.ex.total)`)

`exenergy_total`: for `N ≥ 2`, `𝒟_1(N) = 𝔼 τ(A_*) / (d |A_*|)` (boundary-null tiling, `exenergy_dissipation_one`)
lies in `[c, C]`, with `c, C` independent of `γ ≤ γ₀`, `N` and the law. Upper bound: `𝔼 𝓜(D) = (1+δ_γ) Id` with
`δ_γ → 0` (`(e.A.mean)`) and `tr 𝓜(A_*) ≤ tr 𝓜(D)`. Lower bound: the bound at every `ν > 0`
(`exenergy_tau_lower`) passes to the limit `ν ↓ 0` with the uniform moment bound and `extwo_Y_limit`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `K √γ |log γ|^{7/2} ≤ 1` for small `γ`. -/
private theorem exenergy_small (K : ℝ) : ∃ g : ℝ, 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
    K * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ≤ 1 := by
  have hlog := isLittleO_abs_log_rpow_rpow_nhdsGT_zero (7 / 2) (show (-1 / 2 : ℝ) < 0 by norm_num)
  have h := hlog.tendsto_div_nhds_zero
  have heq : (fun γ : ℝ ↦ |Real.log γ| ^ (7 / 2 : ℝ) / γ ^ (-1 / 2 : ℝ)) =ᶠ[𝓝[>] 0]
      (fun γ ↦ Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ)) :=
    eventually_mem_nhdsWithin.mono fun γ hγ ↦ by
      have hγ0 : 0 < γ := hγ
      change |Real.log γ| ^ (7 / 2 : ℝ) / γ ^ (-1 / 2 : ℝ) = Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγ0.le, div_inv_eq_mul, Real.sqrt_eq_rpow, mul_comm]
  have hlimit := (h.congr' heq).const_mul K
  rw [mul_zero] at hlimit
  obtain ⟨g, hg, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hlimit.eventually (gt_mem_nhds one_pos))
  exact ⟨g, hg, fun γ hγ hle ↦ by simpa only [mul_assoc] using (hsub ⟨hγ, hle⟩).le⟩

/-- Monotonicity of the energy measure on nested measurable sets: `ξ·𝓜(A)ξ ≤ ξ·𝓜(D)ξ`. -/
private theorem exenergy_quad_mono (μ : VectorMeasure (Vec d) (Mat d)) (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    {A D : Set (Vec d)} (hA : MeasurableSet A) (hD : MeasurableSet D) (h : A ⊆ D) (ξ : Vec d) :
    vecDot ξ (matVecMul (μ A) ξ) ≤ vecDot ξ (matVecMul (μ D) ξ) := by
  have := quenched_energy_sum μ hpsd (s := {0}) (Q := fun _ ↦ A) (by simp) (fun _ _ ↦ hA) hD (fun _ _ ↦ h) ξ
  simpa using this

/-- The trace of a positive semidefinite vector measure is monotone on nested measurable sets. -/
private theorem exenergy_trace_mono (μ : VectorMeasure (Vec d) (Mat d)) (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    {A D : Set (Vec d)} (hA : MeasurableSet A) (hD : MeasurableSet D) (h : A ⊆ D) :
    Matrix.trace (μ A) ≤ Matrix.trace (μ D) := by
  rw [exenergy_trace_eq, exenergy_trace_eq]
  exact Finset.sum_le_sum fun a _ ↦ exenergy_quad_mono μ hpsd hA hD h _

/-- **(e.ex.total), upper bound.** `𝔼 τ(A_*) / (d |A_*|) ≤ C`, from `𝔼 𝓜(D) = (1 + δ_γ) Id`. -/
private theorem exenergy_total_upper (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∫⁻ ω, ENNReal.ofReal (Matrix.trace (μ ω (cube 0 (-2))) /
        (d * (volume (cube (0 : Vec d) (-2))).toReal)) ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨C0, γA, hC0, hγA, H⟩ := isEnergyMeasure_properties d hd cstar hc
  obtain ⟨g, hg, hsmall⟩ := exenergy_small C0
  set V : ℝ := ((3 : ℝ) ^ (-2 : ℤ)) ^ d with hV
  have hV0 : 0 < V := by positivity
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨min γA g, 2 / V, lt_min hγA hg, by positivity, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨hpsd, -, -, -, δ, hδ, hent⟩ := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ
  have hδ1 : δ ≤ 1 := (le_abs_self δ).trans (hδ.trans (hsmall γ hγ (hle.trans (min_le_right _ _))))
  rw [TwoLevel.chain_volume_cube, ← hV]
  have hint : Integrable (fun ω ↦ Matrix.trace (μ ω (cube 0 0))) M.P.toMeasure :=
    integrable_finsetSum _ fun a _ ↦ (hent a a).1
  have hmean : ∫ ω, Matrix.trace (μ ω (cube 0 0)) ∂M.P.toMeasure = d * (1 + δ) := by
    simp only [Matrix.trace, Matrix.diag]
    rw [integral_finsetSum _ fun a _ ↦ (hent a a).1]
    simp [(hent _ _).2]
    ring
  have hDm : MeasurableSet (cube (0 : Vec d) 0) := measurableSet_cube _ _
  have hAm : MeasurableSet (cube (0 : Vec d) (-2)) := measurableSet_cube _ _
  have hsub : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset _ (by norm_num)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Matrix.trace (μ ω (cube 0 0)) / (d * V)) ∂M.P.toMeasure := by
        refine lintegral_mono_ae (hpsd.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
        exact div_le_div_of_nonneg_right (exenergy_trace_mono (μ ω) hω hAm hDm hsub) (by positivity)
    _ = ENNReal.ofReal (∫ ω, Matrix.trace (μ ω (cube 0 0)) / (d * V) ∂M.P.toMeasure) := by
        refine (ofReal_integral_eq_lintegral_ofReal (hint.div_const _) ?_).symm
        exact hpsd.mono fun ω hω ↦ div_nonneg (hω _ hDm).trace_nonneg (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div, hmean, show (d : ℝ) * (1 + δ) / (d * V) = (1 + δ) / V by field_simp]
        gcongr
        linarith

/-- **(e.ex.total), lower bound at `ν = 0`**, from the bound at every `ν > 0` and the limit. -/
private theorem exenergy_total_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ENNReal.ofReal c ≤ ∫⁻ ω, ENNReal.ofReal (Matrix.trace (μ ω (cube 0 (-2))) /
        (d * (volume (cube (0 : Vec d) (-2))).toReal)) ∂M.P.toMeasure := by
  obtain ⟨γ₁, c₁, h1, hc1, HT⟩ := exenergy_tau_lower d hd cstar hc
  obtain ⟨γ₂, h2, HY⟩ := extwo_Y_limit d hd cstar hc
  obtain ⟨γ₃, h3, HM⟩ := extwo_Y_moment d cstar hc.1
  obtain ⟨C0, γ₄, -, h4, HP⟩ := isEnergyMeasure_properties d hd cstar hc
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), c₁ / d, lt_min (lt_min h1 h2) (lt_min h3 h4), by positivity,
    fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨B, hBt, HB⟩ := HM γ hγ hle3 1 zero_le_one
  set a : Fin d := ⟨0, Nat.pos_of_neZero d⟩ with ha
  have := ivlim_neBot
  have hQ : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset _ (by norm_num)
  have hlim := HY γ hγ hle2 M hM hrot μ hμ (Pi.single a 1) (extwo_vecNorm_single a) 2 le_rfl 0
    (by simp [cellIndex]) 1 le_rfl (ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹ ^ (1 : ℝ)) * B)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBt) fun ν ↦ by
      simpa [TwoLevel.latticePt_zero] using HB { M with nu := ν.1, nu_pos := ν.2 } hM hrot (Pi.single a 1)
        (extwo_vecNorm_single a) 0 (-2) hQ
  have hge := ge_of_tendsto' hlim fun ν ↦ by
    simpa [TwoLevel.latticePt_zero, extwoTau] using HT γ hγ hle1 M hM hrot ν a
  simp only [TwoLevel.latticePt_zero, Real.rpow_one, TwoLevel.chain_volume_cube] at hge
  have hmono : ∫⁻ ω, ENNReal.ofReal (max (vecDot (Pi.single a 1) (matVecMul ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹ •
      μ ω (cube 0 (-2))) (Pi.single a 1))) 0) ∂M.P.toMeasure ≤ ENNReal.ofReal d * ∫⁻ ω, ENNReal.ofReal
      (Matrix.trace (μ ω (cube 0 (-2))) / (d * ((3 : ℝ) ^ (-2 : ℤ)) ^ d)) ∂M.P.toMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((HP γ hγ hle4 M hM hrot μ hμ).1.mono fun ω hω ↦ ?_)
    rw [← ENNReal.ofReal_mul hd0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq0 := extwo_quad_nonneg (hω _ (measurableSet_cube (0 : Vec d) (-2))) (Pi.single a 1)
    have hqt : vecDot (Pi.single a 1) (matVecMul (μ ω (cube 0 (-2))) (Pi.single a 1)) ≤
        Matrix.trace (μ ω (cube 0 (-2))) := by
      rw [exenergy_trace_eq]
      exact Finset.single_le_sum (f := fun k : Fin d ↦ vecDot (Pi.single k 1)
        (matVecMul (μ ω (cube 0 (-2))) (Pi.single k 1)))
        (fun k _ ↦ extwo_quad_nonneg (hω _ (measurableSet_cube (0 : Vec d) (-2))) _) (Finset.mem_univ a)
    have hV0 : 0 < ((3 : ℝ) ^ (-2 : ℤ)) ^ d := by positivity
    rw [quenched_vecDot_smul, max_eq_left (mul_nonneg (inv_nonneg.2 hV0.le) hq0)]
    rw [show (d : ℝ) * (Matrix.trace (μ ω (cube 0 (-2))) / (d * ((3 : ℝ) ^ (-2 : ℤ)) ^ d)) =
      (((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹ * Matrix.trace (μ ω (cube 0 (-2))) by field_simp]
    exact mul_le_mul_of_nonneg_left hqt (inv_nonneg.2 hV0.le)
  rw [TwoLevel.chain_volume_cube, ENNReal.ofReal_div_of_pos hd0]
  exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hge.trans hmono)

/-- **(e.ex.total), (11.23).** For every `N ≥ 2`, `𝒟_1(N) = 𝔼 τ(A_*) / (d |A_*|)` and `c ≤ 𝒟_1(N) ≤ C`.
The same `c` bounds `𝔼 τ_ν(A_*) / (d |A_*|)` below at every positive viscosity. -/
theorem exenergy_total (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c C : ℝ, 0 < γ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ ν : {v : ℝ // 0 < v}, ENNReal.ofReal c ≤ ∫⁻ ω, ENNReal.ofReal
        (Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube 0 (-2)) ω) / d) ∂M.P.toMeasure) ∧
      (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℤ) (hN : 2 ≤ N), dissipationMoment M μ 1 N hN =
        ∫⁻ ω, ENNReal.ofReal (Matrix.trace (μ ω (cube 0 (-2))) /
          (d * (volume (cube (0 : Vec d) (-2))).toReal)) ∂M.P.toMeasure ∧
      ENNReal.ofReal c ≤ dissipationMoment M μ 1 N hN ∧ dissipationMoment M μ 1 N hN ≤ ENNReal.ofReal C) := by
  obtain ⟨γ₁, h1, HD⟩ := exenergy_dissipation_one d hd cstar hc
  obtain ⟨γ₂, c, h2, hc0, HL⟩ := exenergy_total_lower d hd cstar hc
  obtain ⟨γ₃, C, h3, hC0, HU⟩ := exenergy_total_upper d hd cstar hc
  obtain ⟨γ₄, cν, h4, hcν, HV⟩ := exenergy_energy_lower d hd cstar hc
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), min c cν, C, lt_min (lt_min h1 h2) (lt_min h3 h4),
    lt_min hc0 hcν, hC0, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  refine ⟨fun ν ↦ (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (HV γ hγ hle4 M hM hrot ν),
    fun μ hμ N hN ↦ ?_⟩
  have e := HD γ hγ hle1 M hM hrot μ hμ N hN
  exact ⟨e, e ▸ (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (HL γ hγ hle2 M hM hrot μ hμ),
    e ▸ HU γ hγ hle3 M hM hrot μ hμ⟩

end IntermittentField
