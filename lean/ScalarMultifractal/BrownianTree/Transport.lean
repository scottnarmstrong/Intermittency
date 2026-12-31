module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import MatrixChaos.Frozen.Defs.brownianSL
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Ext.Setting.CellAverage
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Translated.Polar
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # From the cells to the Brownian law at a prescribed height

Source: *The multifractal structure*, `sections/05-dimension.tex:221` and `sections/11-increments.tex:73`. For
a continuous function `g` of polynomial growth, the average of `g(𝔹_Q, 𝕐_Q)` over the cells of depth
`⌊Λ/(γ log 3)⌋` is close in probability to `E g(F_Λ, e^{-Λ}F_ΛᵗF_Λ)`, uniformly in the law, the scales and the
viscosity with `ϱ_{n+2} ≤ 1/h`, once `γ` is small. This is Corollary 3.12(a) of *The intermittent field* in
the uniform form `IntermittentField.Setting.exists_cellAvg_L2_near_depth`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ}

/-- A cell of `□_{m-2}` lies in `□_m`. -/
theorem cube_latticePt_subset {m n : ℤ} (hn : n ≤ m - 2) (y : cellIndex d n (m - 2)) :
    cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m := by
  have h := gndesc_cube_subset_cell hn (x := 0) (y := (y : Fin d → ℤ)) (by simp)
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  rw [h0] at h
  exact h.trans (gndesc_cube_mono (by omega))

private theorem aemeasurable_test (M : ABKModel d) [NeZero d] {m n : ℤ} (hn : n ≤ m - 2)
    {g : Mat d × Mat d → ℝ} (hg : Continuous g) (y : cellIndex d n (m - 2)) :
    AEMeasurable (fun ω ↦ g (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω,
      energyTensor M m (cube (latticePt n y) n) ω)) M.P.toMeasure := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hsub := cube_latticePt_subset hn y
  refine hg.measurable.comp_aemeasurable (AEMeasurable.prodMk
    (gndesc_aemeasurable_cubeMatrix M m 0 (cube_isDomain _ _).1.measurableSet hsub) ?_)
  exact (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
    gncells_measurable_energyTensor M m n _ hsub a b).aemeasurable

/-- For a depth `m - 2 - n` with `γ (m-2-n) log 3 ∈ [Λ - γ log 3, Λ]` and `ϱ_{n+2} ≤ 1/h`, the cell average of
`g(𝔹_Q, 𝕐_Q)` is within `a` of `E g(F_Λ, e^{-Λ}F_ΛᵗF_Λ)` off an event of probability `η`, for `γ ≤ γ₀`;
`γ₀` does not depend on the law, the scales or the viscosity. -/
theorem exists_measure_cellAvg_sub_le (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {κ : ℝ} (hκ : 2 / 3 < κ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {g : Mat d × Mat d → ℝ} (hg : Continuous g)
    (hpoly : ∃ C q : ℝ, ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d) (m n : ℤ), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M → n ≤ m - 2 →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ →
      γ * ((m : ℝ) - n - 2) * Real.log 3 ≤ Λ →
      Λ - γ * Real.log 3 ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 →
      M.P.toMeasure {ω | a ≤ |cellAvg (cellIndex d n (m - 2)) (fun y ↦
          g (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω,
            energyTensor M m (cube (latticePt n y) n) ω)) -
        ∫ ω₀, g (MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀, Real.exp (-Λ) •
          ((MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀).transpose *
            MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀)) ∂P₀|} ≤ ENNReal.ofReal η := by
  have : NeZero d := ⟨by omega⟩
  have hε : 0 < a * Real.sqrt η := mul_pos ha (Real.sqrt_pos.2 hη)
  obtain ⟨δ, hδ, -, H⟩ := Setting.exists_cellAvg_L2_near_depth hd hcstar hΛ g hg hpoly
    (ε := ENNReal.ofReal (a * Real.sqrt η)) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨γ₁, hγ₁, -, H₁⟩ := exconv_blockLength_threshold hκ δ⁻¹ one_pos
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨min (min δ γ₁) (δ / Real.log 3), by positivity, fun γ M m n hγ hle hM hR hn hρ hu hl ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3⟩ := hle
  have hh : (blockLength κ γ : ℝ)⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ (H₁ γ hγ hle2).1
  have h3 : γ * Real.log 3 ≤ δ := (le_div_iff₀ hlog).1 hle3
  obtain ⟨-, hlt⟩ := H Ω₀ P₀ G₀ hG₀ γ M m n hγ hle1 hM hR hn
    (hρ.trans (by rwa [one_div])) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hmeas := (gndesc_aemeasurable_cellAvg (finite_cellIndex d n (m - 2))
    fun y ↦ aemeasurable_test M hn hg y).sub_const (∫ ω₀,
      g (MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀, Real.exp (-Λ) •
          ((MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀).transpose *
            MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀)) ∂P₀)
  have hche := meas_ge_le_mul_pow_eLpNorm_enorm (μ := M.P.toMeasure) two_ne_zero
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha).ne'
    (fun h ↦ (ENNReal.ofReal_ne_top h).elim) (f := fun ω ↦ cellAvg (cellIndex d n (m - 2)) (fun y ↦
        g (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω,
          energyTensor M m (cube (latticePt n y) n) ω)) -
      ∫ ω₀, g (MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀, Real.exp (-Λ) •
        ((MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀).transpose *
          MatrixChaos.brownianSL hG₀ Λ.toNNReal ω₀)) ∂P₀)
  refine (measure_mono fun ω hω ↦ ?_).trans (hche.trans ?_)
  · change ENNReal.ofReal a ≤ ‖_‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω
  · refine (mul_le_mul_right (ENNReal.rpow_le_rpow hlt.le (by norm_num)) _).trans_eq ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, ← ENNReal.ofReal_inv_of_pos ha,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hε.le,
      ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt hη.le]
    congr 1
    field_simp

end ScalarMultifractal.BrownianTree
