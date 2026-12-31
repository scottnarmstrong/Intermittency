module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import MatrixChaos.Frozen.Defs.brownianSL
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.Wedge.AngleLaw
import IntermittentField.Corollaries.Wedge.AngleMain
import IntermittentField.Corollaries.Wedge.Limit
import IntermittentField.Frozen.tendsto_cell_uniform

/-! # Proof of `IntermittentField.tendsto_log_sin_angle`

Corollary 3.8(c) (angles) at `ν > 0` (`sections/06-genealogy.tex:135`): `log sin θ(A)` is continuous on the open
set `{A e₁ ≠ 0, A e₂ ≠ 0}`, which has full measure for the limit `F_λ ∈ SL`, so Corollary 3.7(a) extends to it
(`tendsto_cellAvg_comp_ang`); the mean is `(a₂ - 2a₁)λ` (Proposition 2.6 of MatrixChaos at `k = 2, 1`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Matrix

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_log_sin_angle (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e₁ e₂ : Vec d) (he : vecDot e₁ e₁ = 1 ∧ vecDot e₂ e₂ = 1 ∧ vecDot e₁ e₂ = 0)
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀ ∧ θ₀ ≤ Real.pi) :
    haveI : NeZero d := ⟨by omega⟩
    let ang : Vec d → Vec d → ℝ := fun u v ↦ if u = 0 ∨ v = 0 then θ₀ else
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)
    let θQ : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      ang (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) e₁)
        (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) e₂)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let θ : Ω₀ → ℝ := fun ω ↦
        ang (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) e₁)
          (matVecMul (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) e₂)
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
            (fun y ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (θQ N y ω))))) ∂(M N).P.toMeasure)
          atTop (𝓝 (∫ ω, g (ENNReal.log (ENNReal.ofReal (Real.sin (θ ω)))) ∂P₀))) ∧
      Integrable (fun ω ↦ Real.log (Real.sin (θ ω))) P₀ ∧
      ∫ ω, Real.log (Real.sin (θ ω)) ∂P₀ = -(d * lam) / ((d - 1) * (d + 2)) := by
  have _ := hθ₀
  have : NeZero d := ⟨by omega⟩
  intro ang θQ Ω₀ _ P₀ _ G₀ hG₀ θ
  obtain ⟨hmeas, hbdd, -⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
      hϱ lam hlam hlim
    Ω₀ P₀ G₀ hG₀
  have h0 : ∀ u v : Fin d → ℝ, (u = 0 ∨ v = 0) → ang u v = θ₀ := fun u v h ↦ by simp [ang, h]
  have h1 : ∀ u v : Fin d → ℝ, u ≠ 0 → v ≠ 0 → ang u v =
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v) :=
    fun u v hu hv ↦ by simp [ang, hu, hv]
  have hne : ∀ {e : Vec d}, vecDot e e = 1 → e ≠ 0 := fun h h0 ↦ by simp [h0, vecDot] at h
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨hint, hmean⟩ := Corollaries.Wedge.integrable_integral_log_sin_brownianSL hd hG₀
    (e₁ := e₁) (e₂ := e₂) he.1 he.2.1 he.2.2 lam.toNNReal h1
  refine ⟨fun g ↦ ?_, hint, ?_⟩
  · have hF := (MatrixChaos.brownianSL hG₀ lam.toNNReal).aemeasurable
    have hY : AEMeasurable (fun ω ↦ (MatrixChaos.brownianSL hG₀ lam.toNNReal ω,
        Real.exp (-lam) • ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω))) P₀ :=
      hF.prodMk ((Continuous.measurable (by fun_prop :
        Continuous fun A : Mat d ↦ Real.exp (-lam) • (A.transpose * A))).comp_aemeasurable hF)
    have hY0 : ∀ᵐ ω ∂P₀, MatrixChaos.brownianSL hG₀ lam.toNNReal ω *ᵥ e₁ ≠ 0 ∧
        MatrixChaos.brownianSL hG₀ lam.toNNReal ω *ᵥ e₂ ≠ 0 := by
      filter_upwards [Corollaries.Wedge.ae_mulVec_ne_zero_brownianSL hd hG₀ lam.toNNReal] with ω h
      exact ⟨h _ (hne he.1), h _ (hne he.2.1)⟩
    exact Corollaries.Wedge.tendsto_cellAvg_comp_ang (μ := fun N ↦ (M N).P.toMeasure)
      (S := fun N ↦ cellIndex d (n N) (m N - 2)) (fun N ↦ finite_cellIndex d _ _)
      (X := fun N y ω ↦ (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
        energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω))
      (fun N y hy ↦ hmeas N y hy) hY hbdd hY0 h0 h1
      (Φ := fun θ ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin θ))))
      (g.continuous.comp (Corollaries.Wedge.continuous_log_ofReal.comp Real.continuous_sin))
      (norm_nonneg g) fun θ ↦ by simpa using g.norm_coe_le_norm _
  · refine hmean.trans ?_
    have h1' : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h2' : (d : ℝ) + 2 ≠ 0 := by positivity
    simp only [MatrixChaos.aK]
    push_cast
    rw [Real.coe_toNNReal _ hlam]
    field_simp
    ring

end

end IntermittentField.Provider
