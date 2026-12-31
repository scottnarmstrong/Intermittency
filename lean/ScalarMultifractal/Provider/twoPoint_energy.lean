module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Ext.Energy.Trace
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Exponents.Second.Pass2.Integrate
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Frozen.exponents_one_realization
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Dimension.Lower.Riesz
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
import ScalarMultifractal.Pressure.Energy.Average

/-! # The two-point energy (Proposition 3.2)

Source: `sections/05-dimension.tex:76-78`. On `{μ_tr(A_*) > 0}` some coordinate direction has positive energy on `A_*`,
and *Quenched intermittency*'s Theorem 3.3 at the order `q = 2` gives `∑_Q μ_tr(Q)² ≥ 3^{-(d - μ₂ + u)N}` for large
`N`. The energy of order `α > d - μ₂` is then infinite (`Dimension/Lower/Riesz`). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

variable {d : ℕ}

/-- If the averages of `(e·𝕐_Q e)²` over the cells of `A_*` have the exponent `x` for one unit vector `e`, then
`∑_Q μ_tr(Q)² ≥ 3^{-βN}` for every `β > d - x` and all large `N`. -/
private theorem eventually_le_sum_sq [NeZero d] {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {e : Vec d} (he : Book.Ch02.vecNorm e = 1) {x β : ℝ}
    (hβ : (d : ℝ) - x < β)
    (h : Tendsto (fun k : ℕ ↦
      ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
        vecDot e (matVecMul
          (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
              (-((k : ℤ) + 2)))).toReal)⁻¹ •
            A (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) e) ^ (2 : ℝ))) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))) :
    ∀ᶠ N : ℕ in atTop, ∀ h : -(N : ℤ) ≤ -2, ENNReal.ofReal ((3 : ℝ) ^ (-(β * N))) ≤
      ∑ Q ∈ cubeCells 0 (-2) (-(N : ℤ)) h, centralTraceMeasure A hA Q ^ 2 := by
  set u := (β - (d - x)) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have h3 : (0 : ℝ) < 3 := three_pos
  -- the lower bound for the averages
  have h1 := h.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self x hu0)))
  -- the constant `3^{-2d}` is absorbed
  have h2 : ∀ᶠ k : ℕ in atTop, 2 * (d : ℝ) ≤ u * ((k : ℝ) + 2) :=
    ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_mul_atTop hu0).eventually_ge_atTop _
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [h1, h2] with k hk hk2 hN
  have hcast : -((k + 2 : ℕ) : ℤ) = -((k : ℤ) + 2) := by push_cast; ring
  simp only [hcast] at hN ⊢
  set n : ℤ := -((k : ℤ) + 2) with hn
  have hnn (y : Fin d → ℤ) : 0 ≤ vecDot e (matVecMul ((volume (cube (latticePt n y) n)).toReal⁻¹ •
      A (cube (latticePt n y) n)) e) := by
    rw [quenched_vecDot_smul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (extwo_quad_nonneg (hA _ (measurableSet_cube _ _)) e)
  have hle : ENNReal.ofReal (cellAvg (cellIndex d n (-2)) fun y ↦ vecDot e (matVecMul
      ((volume (cube (latticePt n (y : Fin d → ℤ)) n)).toReal⁻¹ • A (cube (latticePt n (y : Fin d → ℤ)) n)) e) ^ (2 : ℝ)) ≤
      cellDensityAvg (centralTraceMeasure A hA) 2 two_pos 0 (-2) n hN := by
    rw [Pressure.Energy.ofReal_cellAvg_cellIndex hN fun y ↦ Real.rpow_nonneg (hnn y) 2, cellDensityAvg,
      Cells.sum_cubeCells]
    refine ENNReal.div_le_div_right (Finset.sum_le_sum fun y hy ↦ ?_) _
    have hz : latticePt (-2) (0 : Fin d → ℤ) + latticePt n y = latticePt n y := by
      rw [TwoLevel.latticePt_zero, zero_add]
    have hm : MeasurableSet (cube (latticePt n y) n) := measurableSet_cube _ _
    have hs : cube (latticePt n y) n ⊆ closure (cube 0 (-2)) := by
      have hQ := Cells.subset_of_mem_cubeCells (Cells.mem_cubeCells (z := 0) (h := hN).2
        ⟨y, (Set.Finite.mem_toFinset _).1 hy, rfl⟩)
      rw [hz, TwoLevel.latticePt_zero] at hQ
      exact hQ.trans subset_closure
    have hv := volume_cube_pos (latticePt n y) n
    rw [hz, Cells.centralTraceMeasure_apply hA hm hs, ← ENNReal.ofReal_rpow_of_nonneg (hnn y) two_pos.le]
    gcongr
    rw [quenched_vecDot_smul, energyCellMass, ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hv.ne' (volume_cube_lt_top _ _).ne),
      ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (Zero.qizero_quad_bounds (hA _ hm) he).2) _
  -- from the rate to the bound
  have hlow : ENNReal.ofReal ((3 : ℝ) ^ ((x - u) * ((k : ℝ) + 2))) ≤
      cellDensityAvg (centralTraceMeasure A hA) 2 two_pos 0 (-2) n hN := by
    refine le_trans ?_ hle
    by_contra! hc
    refine hk.not_ge ((Common.qicommon_logRate_mono hc.le k).trans_eq ?_)
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow h3, ← EReal.coe_mul]
    congr 1
    field_simp
  rw [Cells.cellDensityAvg_eq] at hlow
  simp only [ENNReal.rpow_two] at hlow
  set S := ∑ Q ∈ cubeCells 0 (-2) n hN, centralTraceMeasure A hA Q ^ 2
  set a : ℝ := (d : ℝ) * (n * (1 - 2) - ((-2 : ℤ) : ℝ)) with ha
  have hinv : ENNReal.ofReal ((3 : ℝ) ^ (-a)) * ENNReal.ofReal ((3 : ℝ) ^ a) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal ((3 : ℝ) ^ (-(β * (k + 2 : ℕ))))
      ≤ ENNReal.ofReal ((3 : ℝ) ^ (-a)) * ENNReal.ofReal ((3 : ℝ) ^ ((x - u) * ((k : ℝ) + 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h3]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        rw [ha, hn]
        push_cast
        have : β = d - x + 2 * u := by rw [hu]; ring
        rw [this]
        nlinarith
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-a)) * (ENNReal.ofReal ((3 : ℝ) ^ a) * S) := by gcongr
    _ = S := by rw [← mul_assoc, hinv, one_mul]

/-- Proposition 3.2 (the two-point energy), in the form. -/
theorem twoPoint_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pflat →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μ₂ : ℝ, (IsDissipationExponent M 2 μ₂ ∧ ∀ x : ℝ, IsDissipationExponent M 2 x → x = μ₂) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
        ∀ α : ℝ, (d : ℝ) - μ₂ < α →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α)
            ∂centralTraceMeasure (μ ω) hA ∂centralTraceMeasure (μ ω) hA = ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γq, cflat, hγq, hcf, H⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  obtain ⟨γA, hγA, HA⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γq γA, cflat, lt_min hγq hγA, hcf, fun γ hγ hle ↦ ?_⟩
  intro pflat hp4 M hM hrot
  obtain ⟨hξ, hμ2, HE⟩ := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  have h2 : (2 : ℝ) ≤ pflat / 2 := by linarith
  obtain ⟨μ₂, hμ₂⟩ := hμ2 2 one_le_two h2
  refine ⟨μ₂, hμ₂, fun μ hμ ↦ ?_⟩
  filter_upwards [HE μ hμ, HA γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω hω ⟨hA, _⟩
  refine ⟨hA, fun hpos α hα ↦ ?_⟩
  have hc : MeasurableSet (cube (0 : Vec d) (-2)) := measurableSet_cube _ _
  rw [Cells.centralTraceMeasure_apply hA hc subset_closure] at hpos
  obtain ⟨a, ha⟩ : ∃ a : Fin d, 0 < vecDot (Pi.single a 1) (matVecMul (μ ω (cube 0 (-2))) (Pi.single a 1)) := by
    by_contra! hc
    refine (ENNReal.ofReal_pos.1 hpos).not_ge ?_
    rw [exenergy_trace_eq]
    exact Finset.sum_nonpos fun a _ ↦ hc a
  obtain ⟨β, hβ, hβα⟩ := exists_between hα
  have hlim := (hω 2 2 le_rfl (by linarith) one_le_two h2 _ (bkrem_vecNorm_single a) ha).2
  have heq : dissipationExponent M 2 (hμ2 2 one_le_two h2) = μ₂ := hμ₂.2 _ (Classical.choose_spec (hμ2 2 one_le_two h2).exists)
  rw [heq] at hlim
  exact Dimension.Lower.lintegral_riesz_eq_top _ 0 (-2) hβα
    (eventually_le_sum_sq hA (bkrem_vecNorm_single a) hβ hlim)

end ScalarMultifractal.Provider
