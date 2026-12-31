module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Exponents.Second.Pass2.UpperBound
import IntermittentField.Exponents.Oscillation.Sum.Main
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Exponents.Conventions.Step.Short
import IntermittentField.Ext.Scale.FaceGe
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Directional upper bound on compact subsets

The upper estimate in (11.22) applies to weighted finite families of triadic cubes whose enlarged windows stay
inside a fixed compact subset of the unit cube. Volume weights give the local covering estimate in *The
multifractal structure*, Section 5, Step 2. First sum the Caccioppoli bounds after taking the viscosity limit
for each cell, then use the compact oscillation estimate. A total weight at most one preserves the uniform
tail error.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The upper estimate of (11.22) with local covering weights and one fixed direction. -/
theorem exenergy_two_compact (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ crg : ℝ, 0 < γ₀ ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ q : ℝ, 1 ≤ q → 2 * q ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (k : ℕ) (C₀ : ℝ), 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
    ∀ (N : ℤ) (hN : 2 ≤ N) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
      (∀ y ∈ Z, 0 ≤ w y ∧ w y ≤ C₀ * (3 : ℝ) ^ (-(N * d : ℤ)) ∧
        cube (latticePt (-N) y) (-N + 2) ⊆ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54)) →
      (∑ y ∈ Z, w y) ≤ 1 →
      let E := ∑ y ∈ Z, ENNReal.ofReal (w y) * ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
        ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N))) ξ)) 0 ^ q)
        ∂M.P.toMeasure
      E < ⊤ ∧ E ≤ ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
        inviscidStructureFn M e' (2 * q) N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γa, C₂, Ct, ha, hC₂, hCt, HA⟩ := extwo_cell_Y_zero d hd cstar hcstar
  obtain ⟨γo, crgo, ho, hcrgo, HO⟩ := exosc_sum_compact d hd cstar hcstar κ hκ
  obtain ⟨γs, crgs, _, hs, hcrgs, _, HS⟩ := exconv_short d hd cstar hcstar κ hκ
  obtain ⟨γf, hf, HF⟩ := scale_face d hd cstar hcstar
  refine ⟨min (min (min γa γo) (min γs γf)) 1, min crgo crgs,
    lt_min (lt_min (lt_min ha ho) (lt_min hs hf)) one_pos, lt_min hcrgo hcrgs,
    fun γ hγ hle q hq hp k C₀ hC₀ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hga, hgo⟩, hgs, hgf⟩, hg1⟩ := hle
  have hq0 : 0 < q := by linarith
  have hblock : (0 : ℝ) ≤ blockLength κ γ := by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hp0 := Real.rpow_nonneg (mul_nonneg hγ.le hblock) (-(1 / 2 : ℝ))
  obtain ⟨Cos, hCos, HOs⟩ := HO γ hγ hgo (2 * q) (by linarith)
    (hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp0)) k 2 C₀ hC₀
  obtain ⟨_, _, _, HS'⟩ := HS γ hγ hgs (2 * q) (by linarith)
    (hp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp0))
  obtain ⟨B, hBt, HB⟩ := HA γ hγ hga q hq
  let Bh := (B ^ (1 / 2 : ℝ)).toReal
  have hBh : 0 ≤ Bh := ENNReal.toReal_nonneg
  have hB : B ^ (1 / 2 : ℝ) = ENNReal.ofReal Bh :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBt.ne).ne).symm
  let s := (3 / 4 : ℝ) ^ (2 * q)
  have hs0 : 0 < s := by dsimp [s]; positivity
  let τ : ℝ := 4 * (d + 1) * q
  let Λ := τ + 2
  let K := 4 * C₂ * Ct ^ 4 * Λ ^ (6 * 4)
  refine ⟨Cos * K ^ q * 3 ^ (2 * q) + Bh * Real.sqrt Ct / s, by dsimp [K, Λ, τ]; positivity,
    fun M hM hrot μ hμ e' ξ he hξ N hN Z w hw hsum ↦ ?_⟩
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let t := τ * N + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (by dsimp [τ]; positivity)
  have hU (y) (hy : y ∈ Z) : cube (latticePt (-N) y) (-N + 2) ⊆ cube 0 0 := by
    refine (hw y hy).2.2.trans ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    norm_num
    exact hx.trans_lt (sub_lt_self _ (by positivity))
  let O (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    cubeOscillation (cube (latticePt (-N) y) (-N + 2)) (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q)
  let a := (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Ct * (1 + t) ^ 6) ^ 4) ^ q
  let R := ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * Bh * Real.sqrt (Ct * Real.exp (-t))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hmass : ∑ y ∈ Z, ENNReal.ofReal (w y) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y hy ↦ (hw y hy).1), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsum
  let L (y : Fin d → ℤ) := ∫⁻ ω, ENNReal.ofReal (max (vecDot ξ (matVecMul
    ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N))) ξ)) 0 ^ q)
    ∂M.P.toMeasure
  have hkey : (∑ y ∈ Z, ENNReal.ofReal (w y) * L y) ≤
      ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (∑ y ∈ Z, w y * O y ω) ∂M.P.toMeasure) +
      ENNReal.ofReal R := by
    have hcell (y) (hy : y ∈ Z) : L y ≤ ENNReal.ofReal a * (∫⁻ ω, ENNReal.ofReal (O y ω) ∂M.P.toMeasure) +
        ENNReal.ofReal R := by
      have h := HB M hM hrot μ hμ ξ hξ N hN y (hU y hy) t ht
      rw [hB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
      exact h
    refine (Finset.sum_le_sum fun y hy ↦ mul_le_mul_right (hcell y hy) (ENNReal.ofReal (w y))).trans ?_
    simp_rw [mul_add, mul_left_comm (ENNReal.ofReal (w _)) (ENNReal.ofReal a)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_right ?_ _) (by
      simpa only [one_mul] using mul_le_mul_left hmass (ENNReal.ofReal R))
    refine (Finset.sum_congr rfl fun y hy ↦ ?_).le.trans (extwo_lintegral_sum_le Z
      (fun y ω ↦ w y * O y ω)
      (fun y hy ω ↦ mul_nonneg (hw y hy).1 (Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _)))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (hw y hy).1).symm
  have hscale : (((2 : ℕ) : ℤ) - N) = -N + 2 := by omega
  have hosc := HOs M hM hrot e' ξ he hξ N hN Z w (by simpa only [hscale] using hw)
  simp only [hscale] at hosc
  let W := ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))
  have hW : (3 : ℝ) ^ (-(γ * q * N)) ≤ W := by
    dsimp [W]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith) (by positivity))
  have hu : 1 + t ≤ Λ * ((N : ℝ) + 3) := by
    dsimp [t, Λ]
    nlinarith [show 0 ≤ τ by dsimp [τ]; positivity]
  have hmain := extwo_main_le hq0 hg1 hN hCt hC₂ hCos (show 0 < Λ by dsimp [Λ, τ]; positivity)
    (zero_le_one.trans ht) hu (rfl : K = _)
  have herr := (extwo_err_le d hq0 (show 0 ≤ N by omega) hg1 hCt hBh (rfl : τ = _) (rfl : t = _)).trans
    (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ Bh * Real.sqrt Ct))
  have hS := (HF γ hγ hgf M hM hrot e' he (2 * q) (by linarith)).2 N hN
  have hup := extwo_upper_comb ha0 hR0 hs0 (by positivity) hkey hosc hmain herr hS
  have hfin := (HS' M hM hrot e' he N hN 0).2.1
  rw [show (Cos * K ^ q * 3 ^ (2 * q)) * W + Bh * Real.sqrt Ct * W / s =
    (Cos * K ^ q * 3 ^ (2 * q) + Bh * Real.sqrt Ct / s) * W by ring] at hup
  exact ⟨hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin), by
    simpa only [W, ← mul_assoc] using hup⟩

end IntermittentField
