module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Ext.Setting.CellAverage
import IntermittentField.Genealogy.Translated.Polar
import MatrixChaos.Frozen.exists_isSlBrownian
import ScalarMultifractal.BrownianTree.TraceMoment
import ScalarMultifractal.BrownianTree.Transport
import ScalarMultifractal.Dimension.Local.Setting.Objects

/-! # One block (Lemma 5.5)

Source: `sections/05-dimension.tex:212-226`, for every `q ∈ (0, 1)`, height `Λ ≥ 1`, tolerance
`p_test > 0` and base point `x`. The average of `(tr 𝕐_Q)^q` over the cells of the block is close in
probability to `E[(tr e^{-Λ}F_ΛᵗF_Λ)^q] ≤ d e^{-ϖ}`, and the law of the environment is invariant under
translations. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ}

/-- Translations of the environment preserve its law. -/
theorem measurePreserving_translateSequence (M : ABKModel d) (hR : IsRotationInvariant M)
    (x : Vec d) :
    MeasurePreserving (ShellField.translateSequence x) M.P.toMeasure M.P.toMeasure := by
  have h : (ShellField.translateSequence x : (ℤ → ShellField d) → ℤ → ShellField d) =
      envPull 1 x := funext fun ω ↦ funext fun k ↦ ShellField.ext fun z ↦ by
    rw [SecondOrder.so_envPull_one_apply, ShellField.translateSequence_apply,
      ShellField.translate_apply]
  rw [h]
  exact ⟨measurable_envPull 1 x, map_envPull M hR (one_mem _) x⟩

/-- The block average of `(tr 𝕐_Q)^q` is measurable in the environment. -/
theorem measurable_cellAvg_trace_rpow (M : ABKModel d) {m n : ℤ} (hn : n ≤ m - 2) (q : ℝ) :
    Measurable fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      Matrix.trace (energyTensor M m (cube (latticePt n y) n) ω) ^ q := by
  have : NeZero d := neZero_of_model M
  refine quenched_measurable_cellAvg (finite_cellIndex d n (m - 2)) fun y ↦ ?_
  exact (Finset.measurable_fun_sum Finset.univ fun a _ ↦
    gncells_measurable_energyTensor M m n _ (cube_latticePt_subset hn y) a a).pow_const q

/-- The one-block estimate behind Lemma 5.5 (`05-dimension.tex:212–225`), for every `q ∈ (0, 1)`, height
`Λ ≥ 1` and `p_test > 0`: there is `γ′` such that for `γ ≤ γ′`, every law, every `m ∈ ℤ` with
`ϱ_{m−M}(ν) ≤ 1/h` at the model's `ν > 0`, and every `x ∈ ℝ^d`, the event
`{⨍_{Q ∈ 𝒞_{m−2−M}(□_{m−2})} (tr 𝕐^{(m)}_{x+Q})^q > C_loc e^{−ϖ}}` is measurable and has probability at most
`p_test/4`. -/
theorem block_trace_moment_general (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q : ℝ, 0 < q → q < 1 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ ptest : ℝ, 0 < ptest →
    ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' →
      let h : ℝ := blockLength κ γ
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      let ϖ : ℝ := 2 * Λ / (d + 2) * q * (1 - q)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, molecularRatio M.nu γ cstar (m - Mdep) ≤ 1 / h → ∀ x : Vec d,
        let F : (ℤ → ShellField d) → ℝ := fun ω ↦
          cellAvg (cellIndex d (m - 2 - Mdep) (m - 2)) fun y ↦
            Matrix.trace (energyTensor M m (cube (latticePt (m - 2 - Mdep) y) (m - 2 - Mdep))
              (ShellField.translateSequence x ω)) ^ q
        let A : Set (ℤ → ShellField d) := {ω | 2 * (d : ℝ) * Real.exp (-ϖ) < F ω}
        MeasurableSet A ∧ M.P.toMeasure A ≤ ENNReal.ofReal (ptest / 4) := by
  have : NeZero d := ⟨by omega⟩
  intro q hq hq1 Λ hΛ ptest hp
  have hd0 : (0 : ℝ) < d := by positivity
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hg, hpoly⟩ := Setting.continuous_poly_trace_pos_rpow (d := d) hq hq1
  obtain ⟨γ', hγ', H⟩ := exists_measure_cellAvg_sub_le hd hcstar hκ.1 hΛ0 hG₀ hg hpoly
    (a := d * Real.exp (-(2 * Λ / (d + 2) * q * (1 - q)))) (η := ptest / 4)
    (by positivity) (by positivity)
  refine ⟨γ', hγ', ?_⟩
  intro γ hγ hle h Mdep ϖ M hM hR m hρ x F A
  have hlog : 0 < γ * Real.log 3 := mul_pos hγ (Real.log_pos (by norm_num))
  have hn : m - 2 - (Mdep : ℤ) ≤ m - 2 := by omega
  have hφ := measurable_cellAvg_trace_rpow M hn q
  have hT := measurePreserving_translateSequence M hR x
  have hB := measurableSet_lt (measurable_const (a := 2 * (d : ℝ) * Real.exp (-ϖ))) hφ
  refine ⟨hT.measurable hB, (hT.measure_preimage hB.nullMeasurableSet).le.trans
    ((measure_mono fun ω hω ↦ ?_).trans (H γ M m (m - 2 - Mdep) hγ hle hM hR hn ?_ ?_ ?_))⟩
  · have hE := integral_trace_brownianSL_rpow_le hd hG₀ hq hq1 hΛ0
    have hF : cellAvg (cellIndex d (m - 2 - Mdep) (m - 2)) (fun y ↦ max (Matrix.trace
        (energyTensor M m (cube (latticePt (m - 2 - Mdep) y) (m - 2 - Mdep)) ω)) 0 ^ q) =
        cellAvg (cellIndex d (m - 2 - Mdep) (m - 2)) fun y ↦ Matrix.trace
          (energyTensor M m (cube (latticePt (m - 2 - Mdep) y) (m - 2 - Mdep)) ω) ^ q := by
      congr 1
      funext y
      have h0 : 0 ≤ Matrix.trace (energyTensor M m
          (cube (latticePt (m - 2 - Mdep) y) (m - 2 - Mdep)) ω) :=
        Dimension.Local.trace_windowEnergyTensor_nonneg M 0 m _ ω
      rw [max_eq_left h0]
    change _ ≤ |_|
    rw [hF]
    refine le_trans ?_ (le_abs_self _)
    have hω' : 2 * (d : ℝ) * Real.exp (-ϖ) < _ := hω
    linarith
  · rwa [show m - 2 - (Mdep : ℤ) + 2 = m - Mdep by ring]
  · have hb := (le_div_iff₀ hlog).1 (Nat.floor_le (div_nonneg hΛ0 hlog.le))
    push_cast
    linarith
  · have hb := (div_lt_iff₀ hlog).1 (Nat.lt_floor_add_one (Λ / (γ * Real.log 3)))
    push_cast
    linarith

end ScalarMultifractal.BrownianTree
