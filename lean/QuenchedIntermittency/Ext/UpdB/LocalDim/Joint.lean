module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperOscillationOrder
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Ext.Upd.Roughest.Secant
import QuenchedIntermittency.Ext.UpdB.LocalDim.InteriorRate
import QuenchedIntermittency.Ext.UpdB.LocalDim.Pointwise
import QuenchedIntermittency.Ext.UpdB.LocalDim.SmallDim

/-! # The joint form of Theorem 3.17

Theorem 3.17 with Step 5 of its proof and the last clause of Theorem 3.15(c), on one witness set
(`sections/01-statements.tex:319-347`, `sections/11-large.tex:34-73`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- Theorem 3.17 (`01-statements.tex:335–347`) with Step 5 of its proof (e.l.local,
`11-large.tex:58–63`) and the last clause of Theorem 3.15(c) (`01-statements.tex:319–322`), on one
witness set. `γ_A, C_reg` come first, then for each `κ` the nested thresholds
`γ_5 ≤ γ_q ≤ γ_B ≤ γ_A` and `c_♭ ≤ min(1, c_rg)`, `C`.

For `γ ≤ γ_B`: an energy measure exists, and for every energy measure, almost surely, for every
unit `ξ`, (a) at every `x ∈ D` the local `L²` certificate holds and
`dim_loc(μ_ξ, x) = d + γ − 2 + 2ϑ^-_ξ(x)`, `Dim_loc(μ_ξ, x) = d + γ − 2 + 2ϑ^+_ξ(x)`; (b) if
`μ_ξ(A_*) > 0`, `dim_loc(μ_ξ, x) ≥ d + γ − 2 + 2s(ξ)` on `A_*`.

For `γ ≤ γ_5`, with `h = h(κ, γ)`, `P = c_♭(γh)^{−1/2}`, `t = (1 − h^{−1/2})P`: `3 ≤ P`,
`2 ≤ t < P`; for every law the exponents `ξ_P`, `ξ_t` exist, and with `b = (ξ_P − ξ_t)/(P − t)`:
the two secant bounds of Theorem 3.15(c); Step 5, almost surely, for every cell `U ⊆ A_*` of
`𝒞_{m'}` and every unit `ξ` with `μ_ξ(U) > 0`, `liminf_N N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(U)} |𝔹_Qξ|^P ≥ ξ_P`
(cells of `𝒞_{−N}(U)` are those with centres in `U`; `N = k + 2`); and, almost surely, for every
unit `ξ` with `μ_ξ(A_*) > 0`, `1 − C_reg√γ ≤ s(ξ) ≤ 1 − b`, some `x ∈ A_*` has
`dim_loc(μ_ξ, x) ≤ d + γ − 2b`, and (e.l.least). -/
theorem localDim_energyMeasure_joint (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA Creg : ℝ, 0 < γA ∧ 1 ≤ Creg ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 →
    ∃ γB γq γ₅ crg cflat C : ℝ,
      0 < γ₅ ∧ γ₅ ≤ γq ∧ γq ≤ γB ∧ γB ≤ γA ∧
      0 < cflat ∧ cflat ≤ 1 ∧ cflat ≤ crg ∧ 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∃ μ, IsEnergyMeasure M 0 μ) ∧
        (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            (∀ (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0),
              let u := inviscidSolution 0 ξ ω
              ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), MemLp u 2 (volume.restrict (Metric.ball x r)),
                MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
                  (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * lowerOscillationOrder ξ hξ ω x hx hu ∧
                MatrixChaos.upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
                  (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * upperOscillationOrder ξ hξ ω x hx hu) ∧
            (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) → ∀ x ∈ cube (0 : Vec d) (-2),
              (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * roughestExponent ξ hξ ω ≤
                MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x))) ∧
      (γ ≤ γ₅ →
        let h : ℝ := blockLength κ γ
        let P : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        let t : ℝ := (1 - h ^ (-(1 / 2 : ℝ))) * P
        3 ≤ P ∧ 2 ≤ t ∧ t < P ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ p, (p = P ∨ p = t) → ∀ (N : ℤ), 2 ≤ N →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
              Book.Ch02.vecNorm (matVecMul (matTranspose
                (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
        ∃ (ξP ξt : ℝ), IsInviscidExponent M P ξP ∧ IsInviscidExponent M t ξt ∧
          let b : ℝ := (ξP - ξt) / (P - t)
          γ * P / (d + 2) * (1 - C / Real.sqrt h) ≤ b ∧
          1 - b ≤ 1 - cflat / (d + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) ∧
          (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
            ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
              cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
              ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
                0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
                (ξP : EReal) ≤ lowerLogRate (fun k ↦ ENNReal.ofReal
                  (cellAvg {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
                    fun y ↦ Book.Ch02.vecNorm (matVecMul
                      (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ P))) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
            (((1 - Creg * Real.sqrt γ : ℝ) : EReal) ≤ roughestExponent ξ hξ ω ∧
              roughestExponent ξ hξ ω ≤ ((1 - b : ℝ) : EReal)) ∧
            let dims : Vec d → EReal := MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω))
            let dmin : EReal := ⨅ x ∈ cube (0 : Vec d) (-2), dims x
            (∃ x ∈ cube (0 : Vec d) (-2), dims x ≤ (((d : ℝ) + γ - 2 * b : ℝ) : EReal)) ∧
            (((d : ℝ) + γ - 2 * Creg * Real.sqrt γ : ℝ) : EReal) ≤ dmin ∧
            dmin ≤ (((d : ℝ) + γ - 2 * cflat / (d + 2) * (1 - C / Real.sqrt h) *
              Real.sqrt (γ / h) : ℝ) : EReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, Creg, hγ₁, hCreg, H₁⟩ := qirough_secant_ae d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := qidim_localDim_pointwise d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := qidim_integrable_cellAvg d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_isEnergyMeasure d hd cstar hcstar
  let γA : ℝ := min (min γ₁ γ₂) (min γ₃ γ₄)
  have hγA : 0 < γA := lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄)
  refine ⟨γA, Creg, hγA, hCreg, fun κ hκ₁ hκ₂ ↦ ?_⟩
  obtain ⟨γq, c₀, C, hγq, -, hc₀, hc₀₁, hC, H₅⟩ := H₁ κ ⟨hκ₁, hκ₂⟩
  obtain ⟨γ₆, c₆, hγ₆, hc₆, H₆⟩ := qidim_interior_lower_rate d hd cstar hcstar κ ⟨hκ₁, hκ₂⟩
  obtain ⟨γ₇, c₇, hγ₇, hc₇, H₇⟩ := qidim_exists_small_dim d hd cstar hcstar κ ⟨hκ₁, hκ₂⟩
  let crg : ℝ := min c₀ (min c₆ c₇)
  have hcrg : 0 < crg := lt_min hc₀ (lt_min hc₆ hc₇)
  obtain ⟨γ₅, hγ₅, -, H₅⟩ := H₅ crg hcrg (min_le_left _ _)
  let γQ : ℝ := min γA (min γq (min γ₆ γ₇))
  have hγQ : 0 < γQ := lt_min hγA (lt_min hγq (lt_min hγ₆ hγ₇))
  refine ⟨γA, γQ, min γ₅ γQ, crg, crg, C, lt_min hγ₅ hγQ, min_le_right _ _, min_le_left _ _, le_rfl,
    hcrg, (min_le_left _ _).trans hc₀₁, le_rfl, hC, fun γ hγ hle ↦ ?_⟩
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ : (γ ≤ γ₁ ∧ γ ≤ γ₂) ∧ γ ≤ γ₃ ∧ γ ≤ γ₄ := by
    simpa only [γA, le_min_iff] using hle
  refine ⟨fun M hM hrot ↦ ⟨(H₄ γ hγ hle₄ M hM hrot).1 0, fun μ hμ ↦ ?_⟩, fun hγ₅' ↦ ?_⟩
  · filter_upwards [H₂ γ hγ hle₂ M hM hrot μ hμ] with ω hω ξ hξ
    exact ⟨(hω ξ hξ).1, fun _ ↦ (hω ξ hξ).2⟩
  intro h P t
  obtain ⟨hle₅, -, -, hle₆, hle₇⟩ : γ ≤ γ₅ ∧ γ ≤ γA ∧ γ ≤ γq ∧ γ ≤ γ₆ ∧ γ ≤ γ₇ := by
    simpa only [γQ, le_min_iff] using hγ₅'
  obtain ⟨hP, ht, htP, HM⟩ := H₅ γ hγ hle₅
  refine ⟨hP, ht, htP, fun M hM hrot ↦ ?_⟩
  have hx : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) :=
    (pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 3).trans_le hP) hcrg.le).le
  have hP₆ : P ≤ c₆ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hP₇ : P ≤ c₇ * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hx
  have hP₂ : 2 ≤ P := (by norm_num : (2 : ℝ) ≤ 3).trans hP
  obtain ⟨ξP, ξt, hξP, hξt, hb₁, hb₂, Hs⟩ := HM M hM hrot
  refine ⟨fun p hp N hN e' he ↦ H₃ γ hγ hle₃ M hM hrot p ?_ N hN e' he, ξP, ξt, hξP, hξt, hb₁, hb₂,
    fun μ hμ ↦ H₆ γ hγ hle₆ M hM hrot μ hμ P ξP hP₂ hP₆ hξP, fun μ hμ ↦ ?_⟩
  · rcases hp with rfl | rfl
    exacts [hP₂, ht]
  filter_upwards [Hs μ hμ, H₂ γ hγ hle₂ M hM hrot μ hμ,
    H₇ γ hγ hle₇ M hM hrot μ hμ P t ξP ξt ht htP hP₇ hξP hξt] with ω hs hdim hsmall ξ hξ hpos
  obtain ⟨x, hx, hxd⟩ := hsmall ξ hξ hpos
  refine ⟨hs ξ hξ hpos, ⟨x, hx, hxd⟩, le_iInf₂ fun z hz ↦ ?_, (iInf₂_le x hx).trans (hxd.trans ?_)⟩
  · refine le_trans ?_ ((hdim ξ hξ).2 z hz)
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hs ξ hξ hpos).1 (by norm_num)))
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring
  · refine EReal.coe_le_coe_iff.2 ?_
    have e : 2 * crg / ((d : ℝ) + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h) =
        2 * (crg / ((d : ℝ) + 2) * (1 - C / Real.sqrt h) * Real.sqrt (γ / h)) := by ring
    rw [e]
    linarith only [hb₂]

end

end QuenchedIntermittency
