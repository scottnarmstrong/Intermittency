module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Heights.Profile
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.PreA.EnergyMoments
import ScalarMultifractal.Pressure.Energy.Compare

/-!
# The energy of one cell is bounded by the oscillation of the solution

The second bound of (e.pr.energy) in expectation, for one cell `Q` of scale `-N` with `9Q ⊆ D`, at zero viscosity
(`sections/06-pressure.tex:135-140`): for `0 < q ≤ q₁` and a level `t ≥ 1` of the tail of the ellipticity variable,
`𝔼(ξ·𝕐_Q ξ)^q ≤ (C 3^{-γ(N-2)} (1+t)^{24})^q 𝔼 M(9Q; u_ξ)^{2q} + (C 3^{dN})^q B e^{-t/2}`. It is *The intermittent
field*'s one-cell bound at positive viscosity, passed to the limit `ν ↓ 0`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- The moments of the affine energy factor, at all orders `4q`, `q ≤ q₁`, at once. -/
private theorem exists_energy_factor_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q1 : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ν : {v : ℝ // 0 < v}) (q : ℝ), q ≤ q1 →
        ∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 * q) ∂M.P.toMeasure ≤ ENNReal.ofReal (B ^ 2) := by
  obtain ⟨γA, hγA, H⟩ := ivpre_R_moments d cstar hc
  refine ⟨γA, hγA, fun γ hγ hle q1 ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle (4 * q1)
  refine ⟨B.toReal + 1, by positivity, fun M hM hrot ν q hq ↦ ?_⟩
  calc ∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 * q) ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 * q1) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow_of_exponent_le ?_ (by linarith)
        exact ENNReal.one_le_ofReal.2 (ivpre_one_le_R M ν ω)
    _ ≤ B := HB M hM hrot ν
    _ = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
    _ ≤ ENNReal.ofReal ((B.toReal + 1) ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [B.toReal_nonneg])

/-- The mean of the oscillation of the viscous solution on one cube tends to that of the inviscid solution. -/
private theorem exists_tendsto_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 0 ≤ p → ∀ (ξ : Vec d) (N : ℤ) (y : Fin d → ℤ), cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2))
          (-N + 2) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
            (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0))
          (𝓝 (∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2)
            (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exosc_sum_limit_cube d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot p hp ξ N y hQ ↦ ?_⟩
  have e : ((2 : ℕ) : ℤ) - N = -N + 2 := by push_cast; ring
  have h := H γ hγ hle M hM hrot p hp 2 ξ N {y} (fun _ ↦ 1) (by
    intro m hm
    rw [Finset.mem_singleton.1 hm, e]
    exact ⟨zero_le_one, hQ⟩)
  simpa only [Finset.sum_singleton, one_mul, e] using h

/-- **Second bound of (e.pr.energy) for one cell, in expectation, at zero viscosity.** -/
theorem exists_cell_energy_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ q1 : ℝ, ∃ B : ℝ, 0 < B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (N : ℤ), 2 ≤ N → ∀ y : Fin d → ℤ,
      cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 → ∀ q t : ℝ, 0 < q → q ≤ q1 → 1 ≤ t →
        ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-N) y) (-N)) /
            volume (cube (latticePt (-N) y) (-N))) ^ q ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (1 + t) ^ 24) ^ q) *
            ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2)
              (inviscidSolution 0 ξ.1 ω) ^ (2 * q)) ∂M.P.toMeasure +
          ENNReal.ofReal ((C * ((3 : ℝ) ^ N) ^ d) ^ q * (B * Real.exp (-t / 2))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, γ1, hC1, h1, H1⟩ := extwo_tail d hd hcstar.1
  obtain ⟨γ2, C2, h2, hC2, H2⟩ := extwo_cell_Y_sub d hd cstar hcstar
  obtain ⟨γ3, h3, H3⟩ := exists_energy_moment_compare d hd cstar hcstar
  obtain ⟨γ4, h4, H4⟩ := exists_tendsto_oscillation d hd cstar hcstar.1
  obtain ⟨γ5, h5, H5⟩ := exists_energy_factor_moment d cstar hcstar.1
  set C : ℝ := 2 + 8 * C2 * C1 ^ 4 with hC
  have hC' : 0 ≤ 8 * C2 * C1 ^ 4 := by positivity
  refine ⟨min (min γ1 γ2) (min γ3 (min γ4 γ5)), C, by positivity, by linarith, fun γ hγ hle q1 ↦ ?_⟩
  have hγ1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ5 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨B, hB, HB⟩ := H5 γ hγ hγ5 q1
  refine ⟨B * Real.sqrt C1, by positivity, fun M hM hrot μ hμ ξ N hN y hU q t hq hqq ht ↦ ?_⟩
  have := ivlim_neBot
  have hQ : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 := (TwoLevel.chainA_cube_subset _ (by omega)).trans hU
  obtain ⟨e, he, E3⟩ := H3 γ hγ hγ3 M hM hrot μ hμ ξ (latticePt (-N) y) (-N) hQ q hq
  have hosc := H4 γ hγ hγ4 M hM hrot (2 * q) (by positivity) ξ.1 N y hU
  set K : ℝ := C1 * (1 + t) ^ 6 with hK
  set η : ℝ := Real.sqrt C1 * Real.exp (-t / 2) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : ENNReal.ofReal (C1 * Real.exp (-t)) = ENNReal.ofReal η ^ 2 := by
    rw [← ENNReal.ofReal_pow hη0, hη, mul_pow, Real.sq_sqrt hC1.le, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  set A : ℝ≥0∞ := ENNReal.ofReal ((4 * C2 * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4) ^ q) with hA
  set R : ℝ≥0∞ := ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * ENNReal.ofReal (B ^ 2) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal η with hR
  have h2q : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  have hν : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ν.1 ≤ IntermittentField.profile 0 γ cstar ((-N + 2 : ℤ) : ℝ) :=
    (tendsto_comap.mono_right nhdsWithin_le_nhds).eventually (Iic_mem_nhds (profile_pos hγ hcstar.1 _))
  have hlim := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞) ^ q)
    (((ENNReal.Tendsto.const_mul (a := A) hosc (Or.inr ENNReal.ofReal_ne_top)).add_const R).add he) (Or.inr h2q)
  rw [add_zero] at hlim
  refine (ge_of_tendsto hlim (hν.mono fun ν hν' ↦ (E3 ν).1.trans ?_)).trans ?_
  · let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
    exact mul_le_mul_right (add_le_add_left (H2 γ hγ hγ2 Mν hM hrot ξ.1 ξ.2 N hN y hU hν' K (ENNReal.ofReal η)
      (ENNReal.ofReal (B ^ 2)) q hq.le ((H1 γ Mν hM hrot hγ1 (latticePt (-N) y) (-N + 2) (by omega) t ht).trans
        hη2.le) (HB M hM hrot ν q hqq)) _) _
  · have e2 : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal (2 ^ q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hq.le, ENNReal.ofReal_ofNat]
    have hB2 : ENNReal.ofReal (B ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hB.le]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc]
      gcongr
      rw [hA, e2, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq.le)
      calc 2 * (4 * C2 * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * K ^ 4)
          = 8 * C2 * C1 ^ 4 * ((3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (1 + t) ^ 24) := by rw [hK]; ring
        _ ≤ C * ((3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (1 + t) ^ 24) := by
          gcongr
          linarith
        _ = _ := by ring
    · have e3 : (((3 : ℝ) ^ (-N)) ^ d)⁻¹ = ((3 : ℝ) ^ N) ^ d := by rw [zpow_neg, inv_pow, inv_inv]
      rw [hR, hB2, e2, e3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 : ℝ) ^ q * ((((3 : ℝ) ^ N) ^ d) ^ q * B * η)
          = (2 * ((3 : ℝ) ^ N) ^ d) ^ q * (B * η) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ (C * ((3 : ℝ) ^ N) ^ d) ^ q * (B * η) := by
            gcongr
            linarith
        _ = _ := by rw [hη]; ring

end ScalarMultifractal.Pressure.Energy
