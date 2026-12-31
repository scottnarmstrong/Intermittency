module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Zero.Moments.Uniform
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.Wedge.AngleLaw
import IntermittentField.Corollaries.Wedge.AngleMain
import IntermittentField.Corollaries.Wedge.Limit

/-! # Proof of `IntermittentField.tendsto_log_sin_angle_inviscid`

Corollary 3.8(c) (angles) at `ν = 0` (`sections/09-zero.tex:4-6`). By `zmom_cellUniform` the inviscid cell
matrices have the same limits in law as the viscous ones (bounded continuous test functions); `log sin θ(A)` is
continuous on `{A e₁ ≠ 0, A e₂ ≠ 0}`, of full measure for the limit `F_λ ∈ SL`, and `tendsto_cellAvg_comp_ang`
(`06:135`) extends the convergence to it. The integrability and the mean do not depend on `N`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Matrix

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_log_sin_angle_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e₁ e₂ : Vec d) (he : vecDot e₁ e₁ = 1 ∧ vecDot e₂ e₂ = 1 ∧ vecDot e₁ e₂ = 0)
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀ ∧ θ₀ ≤ Real.pi) :
    haveI : NeZero d := ⟨by omega⟩
    let ang : Vec d → Vec d → ℝ := fun u v ↦ if u = 0 ∨ v = 0 then θ₀ else
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)
    let θQ : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      ang (matVecMul (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) e₁)
        (matVecMul (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) e₂)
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
  obtain ⟨hmB, hbdd, -⟩ := zmom_cellUniform d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn lam
    hlam hlim Ω₀ P₀ G₀ hG₀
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
    have hY : AEMeasurable (fun ω ↦ (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, (0 : Mat d))) P₀ :=
      hF.prodMk aemeasurable_const
    have hY0 : ∀ᵐ ω ∂P₀, MatrixChaos.brownianSL hG₀ lam.toNNReal ω *ᵥ e₁ ≠ 0 ∧
        MatrixChaos.brownianSL hG₀ lam.toNNReal ω *ᵥ e₂ ≠ 0 := by
      filter_upwards [Corollaries.Wedge.ae_mulVec_ne_zero_brownianSL hd hG₀ lam.toNNReal] with ω h
      exact ⟨h _ (hne he.1), h _ (hne he.2.1)⟩
    classical
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hmB
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun N y ω ↦
      if N₀ ≤ N then (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω, 0) else 0
    have hX : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure := by
      intro N y hy
      by_cases hN : N₀ ≤ N
      · simpa only [X, hN, ↓reduceIte] using (hN₀ N hN y hy).prodMk aemeasurable_const
      · simpa only [X, hN, ↓reduceIte] using aemeasurable_const
    have hlimX : ∀ f : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (X N y ω))
          ∂(M N).P.toMeasure) atTop
          (𝓝 (∫ ω, f (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, (0 : Mat d)) ∂P₀)) := fun f ↦ by
      refine (hbdd (f.compContinuous ⟨fun x ↦ (x, 0), by fun_prop⟩)).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      simp only [X, hN, ↓reduceIte]
      rfl
    have key := Corollaries.Wedge.tendsto_cellAvg_comp_ang (μ := fun N ↦ (M N).P.toMeasure)
      (S := fun N ↦ cellIndex d (n N) (m N - 2)) (fun N ↦ finite_cellIndex d _ _)
      (X := X) hX hY hlimX hY0 h0 h1
      (Φ := fun θ ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin θ))))
      (g.continuous.comp (Corollaries.Wedge.continuous_log_ofReal.comp Real.continuous_sin))
      (norm_nonneg g) fun θ ↦ by simpa using g.norm_coe_le_norm _
    refine key.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    simp only [X, hN, ↓reduceIte]
    rfl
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
