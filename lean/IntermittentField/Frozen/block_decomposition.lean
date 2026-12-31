module

import IntermittentField.Provider.block_decomposition
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.covTensor

/-! # `block_decomposition`

Source: *The intermittent field*, `sections/01-statements.tex:512-545`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 4.3, items (1)–(6) (one statement: the random matrices `T_z`, `P_i`, `Σ_i` are shared
witnesses). `H_*` plays the role of that of Proposition 4.1; here it has its own quantifier `∃ Hstar`. -/
theorem block_decomposition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∃ (T : Vec d → (ℤ → ShellField d) → Mat d)
        (P Sig : Vec d × Vec d → (ℤ → ShellField d) → Mat d),
        (∀ z, Measurable (T z)) ∧ (∀ i, Measurable (P i)) ∧ (∀ i, Measurable (Sig i)) ∧
        -- (1) Independence.
        (∀ i ∈ pairIndex d nflat L' L m,
          IndepFun (T (latticePt nflat i.1))
            (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
                cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
              cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
            M.P.toMeasure ∧
          IndepFun (P (latticePt nflat i.1, latticePt nflat i.2))
            (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
                cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.2) (L' - 2)}) ↦
              cubeMatrix M.nu_pos L' (latticePt nflat i.2) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
            M.P.toMeasure) ∧
        -- (2) Fresh factor.
        (∀ i ∈ pairIndex d nflat L' L m,
          IdentDistrib (fun ω ↦ -T (latticePt nflat i.1) ω) (T (latticePt nflat i.1))
            M.P.toMeasure M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (T (latticePt nflat i.1) ω) ^ 4)
              ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (γ * h) ^ 2) ∧
          ∀ a b c e : Fin d,
            |MatrixChaos.covTensor M.P.toMeasure (T (latticePt nflat i.1)) a b c e -
              Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L) *
                MatrixChaos.chat d a b c e| ≤ C * γ) ∧
        -- (3) Lagged factor.
        (∀ i ∈ pairIndex d nflat L' L m,
          Integrable (P (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
          ∫ ω, P (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure = 1 ∧
          ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
              (P (latticePt nflat i.1, latticePt nflat i.2) ω - 1) ^ 2) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * γ * h)) ∧
        -- (4) Remainders, (4.1) and (4.2).
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ∀ n : ℤ, nflat ≤ n → n + 2 + j₁ * h ≤ m → ∀ hn : n + 2 ≤ L',
            ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
                matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      P (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      P (latticePt n i.1.1, latticePt n i.1.2) ω) +
                matInner (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (C * γ) * structureFn M e' 2 L' n hn ∧
            ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
                matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                    cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                    cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (C * γ ^ 2) * structureFn M e' 2 L' n hn) ∧
        -- (5) Mean of the correction.
        (∀ i ∈ pairIndex d nflat L' L m,
          Integrable (Sig (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
          Book.Ch02.matrixOperatorNorm
              (∫ ω, Sig (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure) ≤
            C * γ * h ^ 4) ∧
        (∃ μ : ℝ, ((Nat.card (pairIndex d nflat L' L m) : ℝ)⁻¹ •
            ∑ᶠ i : pairIndex d nflat L' L m,
              ∫ ω, Sig (latticePt nflat i.1.1, latticePt nflat i.1.2) ω ∂M.P.toMeasure) =
            μ • (1 : Mat d) ∧
          |meanFactor M L' * μ - (meanFactor M m - meanFactor M L)| ≤ C * γ) ∧
        -- (6) Decoupling, (4.3') `e.block.decoupling`.
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.IsUniform → D.HasMarginalConstant K →
          (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
          ∀ hD : ∀ j, D.slot j + 2 ≤ L',
          ∀ (Θ : (Fin r → Mat d) × Mat d → (Fin r → Mat d)) (AΘ LΘ : ℝ), Measurable Θ →
            (∀ x, Real.sqrt (∑ j, matInner (Θ x j) (Θ x j)) ≤ AΘ) →
            (∀ U A A', Real.sqrt (∑ j, matInner (Θ (U, A) j - Θ (U, A') j)
                (Θ (U, A) j - Θ (U, A') j)) ≤
              LΘ * Real.sqrt (∑ j, matInner (U j) (U j)) *
                Book.Ch02.matrixOperatorNorm (A - A')) →
            let Ui : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) →
                cellIndex d (D.slot j) D.ambient) → (ℤ → ShellField d) → Fin r → Mat d :=
              fun i x Tq ω j ↦ (meanFactor M L)⁻¹ • cubeMatrix M.nu_pos L'
                (latticePt D.ambient i.2) (cube (latticePt D.ambient x +
                  latticePt (D.slot j) (Tq j : Fin d → ℤ)) (D.slot j)) ω
            let F : (ℤ → ShellField d) → ℝ := fun ω ↦
              pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
                ∑' Tq, (D.law Tq).toReal * ∑ j, matInner
                  (Θ (Ui i.1 x Tq ω, P (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω) j)
                  (Ui i.1 x Tq ω j * (Sig (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω -
                    ∫ ω', Sig (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
                      ∂M.P.toMeasure))
            Integrable F M.P.toMeasure ∧
              ENNReal.ofReal |∫ ω, F ω ∂M.P.toMeasure| ≤
                ENNReal.ofReal (C * K * γ * (AΘ + LΘ)) * ∑ j, structureFn M e' 2 L' (D.slot j) (hD j)) :=
  by exact IntermittentField.Provider.block_decomposition d hd cstar hcstar κ hκ

end

end IntermittentField
