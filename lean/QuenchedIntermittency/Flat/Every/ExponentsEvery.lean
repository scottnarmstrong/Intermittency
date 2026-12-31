module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Flat.Every.NoFlat

/-! # Corollary 3.8(a) from Theorems 3.3 and 3.7 (`07-flat.tex:110`, `01-statements.tex:199–202`)

Conditional on the conclusions `hT33` of `exponents_one_realization` and `hT37` of `no_flat_zones`, each
copied as it is stated: by Theorem 3.7(c) for `V = A_*`, almost surely `ξ·M_γ(A_*)ξ > 0` for every unit `ξ`
(`γ_q ≤ γ_A`), which is the extra hypothesis of the limits of Theorem 3.3. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- **Corollary 3.8(a) given Theorems 3.3 and 3.7**: the statement of `exponents_every_slope`, with the
conclusions of `exponents_one_realization` and `no_flat_zones` as hypotheses. -/
theorem qievery_exponents_every_slope_of (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hT33 : haveI : NeZero d := ⟨by omega⟩
      ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
            Tendsto (fun k : ℕ ↦
                ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                  ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                  vecDot ξ (matVecMul
                    (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                        (-((k : ℤ) + 2)))).toReal)⁻¹ •
                      μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                  ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)))
    (hT37 : haveI : NeZero d := ⟨by omega⟩
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
        ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
          (∀ m, IsEnergyMeasure M m (μ m)) →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
          ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
            (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
            (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
            ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
            0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                vecDot ξ (matVecMul
                  (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                      (-((k : ℤ) + 2)))).toReal)⁻¹ •
                    μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  have _ := hκ
  obtain ⟨γq, cflat, hγq, hcflat, hmain⟩ := hT33
  obtain ⟨γ₁, hγ₁, h₁⟩ := qievery_noflat_zero d hd cstar hcstar hT37
  refine ⟨min γq γ₁, cflat, lt_min hγq hγ₁, hcflat, fun γ hγ hle ↦ ?_⟩
  intro h pflat M hM hrot hAN
  obtain ⟨hξ, hμ, hrest⟩ := hmain γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  refine ⟨hξ, hμ, fun μ hμE ↦ ?_⟩
  have hne := h₁ γ hγ (hle.trans (min_le_right _ _)) M hM hrot hAN μ hμE
  filter_upwards [hrest μ hμE, hne] with ω hω hn p q hp hp' hq hq' ξ hξn
  exact hω p q hp hp' hq hq' ξ hξn (by
    simpa using (hn ξ hξn ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩ (cube_isDomain 0 (-2)).2.2
      subset_rfl).2)

end

end QuenchedIntermittency
