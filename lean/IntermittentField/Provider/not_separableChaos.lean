module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.triadicE
public import IntermittentField.Frozen.Defs.signedGradientPairing
import IntermittentField.Frozen.integral_inviscidCellMatrix
import IntermittentField.Second.NotSep.Pairing
import IntermittentField.Second.NotSep.Witness
import MatrixChaos.Frozen.variance_sepChaos_lower_bound
import MatrixChaos.Frozen.variance_triadic_lower_bound

/-! Proof of the theorem `IntermittentField.not_separableChaos`
(`sections/01-statements.tex:451-454`): the pairing vanishes for every realization
(`NotSep/Pairing`), and a nonzero divergence-free witness (`NotSep/Witness`) has positive variance
under the chaoses (*Matrix multiplicative chaos*, Theorem 5.1). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem not_separableChaos (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j) ∧
      let pair : (ℤ → ShellField d) → (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
        fun ω w e ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e)
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (e : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
        tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        (∀ x, (MatrixChaos.jacobian w x).trace = 0) → pair ω w e = 0) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
        U ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
      ∃ w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
        tsupport w ⊆ U ∧ (∀ x, (MatrixChaos.jacobian w x).trace = 0) ∧ w ≠ 0 ∧
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          (∀ β : ℝ, β ≠ 0 → β ^ 2 < d →
            ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, MatrixChaos.SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
              (hX : MatrixChaos.IsSepNoise P' X (1 / 2) (1 / 2) k₀)
              (E' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              MatrixChaos.IsJointVersion hX β E' →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun t : ℝ≥0 ↦
                eLpNorm (fun ω' ↦ (∫ x, w x ⬝ᵥ (E' t ω' x *ᵥ e)) - Z ω') 2 P') atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z M.P.toMeasure P') ∧
          ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, MatrixChaos.SatisfiesK2 k₀ 1 φ →
          ∃ α₀ : ℝ, 0 < α₀ ∧
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℕ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              MatrixChaos.IsTriadicNoise P' X (1 / 2) (1 / 2) k₀ →
              (∀ k, Measurable (Function.uncurry (X k))) →
            ∀ β : ℝ, 0 < |β| → |β| < α₀ →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun N : ℕ ↦ eLpNorm (fun ω' ↦
                (∫ x, w x ⬝ᵥ (MatrixChaos.triadicE P' X β N ω' x *ᵥ e)) - Z ω') 2 P')
                atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z M.P.toMeasure P' := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γA, hC, hγA, h⟩ := IntermittentField.integral_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hγγ M hM hR ↦ ?_⟩
  obtain ⟨b, -, hb⟩ := (h γ hγ hγγ).2 M hM hR
  refine ⟨b, fun i j ↦ (hb i j).2, ?_⟩
  have hzero : ∀ (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (e : Fin d → ℝ) (ω : ℤ → ShellField d),
      ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
      (∀ x, (MatrixChaos.jacobian w x).trace = 0) →
      b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e) = 0 :=
    fun w e ω hw hc hs hdiv ↦ by
      rw [IntermittentField.NotSep.signedGradientPairing_vecMulVec_eq_zero hw hc hs hdiv ω e,
        mul_zero]
  refine ⟨ae_of_all _ fun ω e w hw hc hs hdiv ↦ hzero w e ω hw hc hs hdiv, ?_⟩
  intro U hU hne hUD
  obtain ⟨w, hw, hc, hs, hdiv, hw0⟩ := IntermittentField.NotSep.exists_divFree_witness hd hU hne
  refine ⟨w, hw, hc, hs, hdiv, hw0, fun e he ↦ ?_⟩
  have hvar : variance (fun ω ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e))
      M.P.toMeasure = 0 := by
    rw [funext fun ω ↦ hzero w e ω hw hc (hs.trans hUD) hdiv,
      show (fun _ : ℤ → ShellField d ↦ (0 : ℝ)) = 0 from rfl, variance_zero]
  refine ⟨?_, ?_⟩
  · intro β hβ hβ2 k₀ φ hk Ω' _ P' _ X hX E' hE' Z hZ hlim hid
    have hpos := (MatrixChaos.variance_sepChaos_lower_bound hd hβ hk hX hE' he hw hc hdiv
      hw0).2 hβ2 Z hZ hlim
    have := hid.variance_eq
    rw [hvar] at this
    exact hpos.ne' this.symm
  · intro k₀ φ hk
    obtain ⟨β₁, hβ₁, hall⟩ := MatrixChaos.variance_triadic_lower_bound hd 1
    refine ⟨β₁, hβ₁, ?_⟩
    intro Ω' _ P' _ X hX hmeas β hβ0 hβ1 Z hZ hlim hid
    obtain ⟨-, hv⟩ := hall k₀ φ hk P' X hX hmeas β hβ0 hβ1
    obtain ⟨hp, -, hle⟩ := hv w hw hc hdiv hw0 e he
    have := hid.variance_eq
    rw [hvar] at this
    exact (hp.trans_le (hle Z hZ hlim)).ne' this.symm

end

end IntermittentField.Provider
