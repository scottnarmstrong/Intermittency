module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperOscillationOrder
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent
import IntermittentField.Exponents.Projections.Face
import QuenchedIntermittency.Ext.UpdB.LocalDim.Pointwise
import ScalarMultifractal.Levels.Surfaces.OscillationCell
import ScalarMultifractal.Points.Squeeze

/-! # Pointwise and mean-square exponents (Theorem 3.9)

Source: `sections/02-results.tex:123-128`, proof `sections/08-points.tex:7-13`. The oscillation orders are
the mean-square orders by Lemma 7.3 and `Points/Squeeze.lean`; the mean-square orders are given by the local
dimensions of `μ_ξ` by *Quenched intermittency*, Theorem 3.17(a). -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Points

noncomputable section

/-- `x ↦ b + x / 2` is injective on the extended reals. -/
theorem add_half_mul_eq_iff {b t : ℝ} {x : EReal} :
    (b : EReal) + ((1 / 2 : ℝ) : EReal) * x = ((b + 1 / 2 * t : ℝ) : EReal) ↔ x = t := by
  induction x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (by norm_num), EReal.add_bot]
    exact iff_of_false (EReal.bot_ne_coe _) (EReal.bot_ne_coe _)
  | top =>
    rw [EReal.coe_mul_top_of_pos (by norm_num), EReal.coe_add_top]
    exact iff_of_false (EReal.coe_ne_top _).symm (EReal.coe_ne_top _).symm
  | coe x =>
    norm_cast
    constructor <;> intro h <;> linarith

/-- `D = d + γ - 2 + 2 O` is `O = g(D)`. -/
private theorem order_eq_of_dim_eq {D O : EReal} {a b : ℝ} (hab : b = -a / 2) (h : D = (a : EReal) + 2 * O) :
    O = (b : EReal) + ((1 / 2 : ℝ) : EReal) * D := by
  subst h hab
  induction O with
  | bot => simp [EReal.mul_bot_of_pos]
  | top => simp [EReal.mul_top_of_pos]
  | coe x =>
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl]
    norm_cast
    ring

/-- Theorem 3.9 (pointwise and mean-square exponents). -/
theorem exists_ae_osc_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γpt : ℝ, 0 < γpt ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γpt →
      let g : EReal → EReal := fun t ↦ ((1 - γ / 2 - (d : ℝ) / 2 : ℝ) : EReal) + ((1 / 2 : ℝ) : EReal) * t
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (x : Vec d)
        (hx : x ∈ cube (0 : Vec d) 0),
        ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
            MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r)),
          lowerOscExponent ξ hξ ω x hx = lowerOscillationOrder ξ hξ ω x hx hu ∧
          lowerOscillationOrder ξ hξ ω x hx hu = g (lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x) ∧
          upperOscExponent ξ hξ ω x hx = upperOscillationOrder ξ hξ ω x hx hu ∧
          upperOscillationOrder ξ hξ ω x hx hu = g (upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := qidim_localDim_pointwise d hd cstar hcstar
  obtain ⟨γ₂, C, hγ₂, -, H₂⟩ := oscillation_cell d hd cstar hcstar κ hκ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro γ hγ hle g M hM hrot μ hμ
  simp only [le_min_iff] at hle
  filter_upwards [H₁ γ hγ hle.1 M hM hrot μ hμ, H₂ γ hγ hle.2 M hM hrot] with ω h₁ h₂ ξ hξ x hx
  obtain ⟨hu, hlow, hup⟩ := (h₁ ξ hξ).1 x hx
  obtain ⟨e₁, e₂⟩ := osc_order_eq (continuous_inviscidSolution 0 ξ ω) (C := C)
    (fun K hK hKD ↦ (h₂ K hK hKD).mono fun m hm y hy ↦ (hm y hy ξ hξ).2) hx
  exact ⟨hu, e₁, order_eq_of_dim_eq (by ring) hlow, e₂, order_eq_of_dim_eq (by ring) hup⟩

end

end ScalarMultifractal.Points
