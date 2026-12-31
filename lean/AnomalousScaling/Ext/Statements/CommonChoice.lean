module

public import AnomalousScaling.Ext.Increment.Recurrence.ObservedRecurrence
public import AnomalousScaling.Ext.Increment.Recurrence.ObservedChain
public import AnomalousScaling.Ext.LocalStab.Main
public import AnomalousScaling.FirstOrder.OneShell5.Main
import AnomalousScaling.Ext.Increment.Recurrence.Decoupling
import AnomalousScaling.Ext.Statements.WeightsNonempty

/-!
# One choice of the parameters for the lemmas on weights

AZ, Lemmas 14.8–14.12 (`sections/14-increments.tex:65-116`). The source fixes the parameters of
Section 8 once, and a `C₁`-weight has its moment bounds at this choice only. Here the five lemmas
are stated together at one choice `P`, any choice of the filter `LocalStability.choices`, with the
conditions on `P` and with weights for which they are not void.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm)
open AnomalousScaling.Root AnomalousScaling.SecondOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- **AZ Lemmas 14.8–14.12 at one choice of the parameters of Section 8.** For the data and all
large `J` and `j ≥ 2J + 2` the following holds for all choices `P` of the filter
`LocalStability.choices` with `N_* = j + 3J + 3`, which is proper, so that there are such choices
(`LocalStability.exists_isAdmissible_of_eventually`). A choice of the filter is taken in the order
of Appendix A: `c_T ≤ c_b`, then `E_*`, `D - 2¹² N` and `C_𝔱` are at least any numbers which depend
on the parameters before them.
* `P` satisfies the explicit conditions of Section 8 and Appendix A.
* For some `C₁` the class `LocalStability.boundedWeights P cstar C₁` of all `C₁`-weights at `P`
  contains the constant `1` and the weights of the cell vectors.
* The five lemmas hold for every family `𝒲 t` of classes of weights with the moment bounds at the
  root and at the children at `P`. The choice does not depend on the family. The constants `C` and
  `γ₀` depend on the index `t`, which has the role of `C₁`, and `c₀` does not.

For the `C₁`-weights of Definition 14.1(a) take the classes `LocalStability.boundedWeights P cstar
C₁`, `C₁ ≥ 1`; they are such a family by `LocalStability.boundedWeights_rootMomentsAt` and
`LocalStability.boundedWeights_childMomentsAt`. The notation and the hypotheses of the five parts
are explained at `so_chain_of_observed`, `FirstOrder.one_shell_changes_b_of_weight`,
`LocalStability.local_stability_of_weight`, `exists_decoupling_of_observed` and
`recurrence_of_observed`. -/
theorem exists_common_choice (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (LocalStability.choices d cstar κ (j + 3 * J + 3)).NeBot ∧
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    P.IsAdmissible d cstar κ (j + 3 * J + 3) ∧
    -- the class of the `C₁`-weights is not empty
    (∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (z : Fin d → ℤ),
        (fun _ ↦ 1) ∈ LocalStability.boundedWeights P cstar C₁ M p n r b z ∧
          LocalStability.cellWeights d κ M p n r b z ⊆
            LocalStability.boundedWeights P cstar C₁ M p n r b z) ∧
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
      LocalStability.ChildMomentsAt 𝒲 cstar P →
    -- Lemma 14.8
    (∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ (t : Λ) (C₁ : ℝ), 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ res 2 (b - 1) →
    ∀ {m L L' : ℤ}, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res ((b : ℤ) - 1) →
      L' = residueScale n (blockLength κ M.gamma) res ((b : ℤ) - 1 - j) →
    ∀ hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    let scale := soScale n L' L w
    ∀ (hl₀ : ∀ s, n + 2 ≤ scale s) (hl : ∀ s, scale s ≤ scale (s + 1)) (𝒟 : ℕ → ℝ≥0∞)
      (v : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Vec d),
    let R (s : ℕ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
      v (s + 1) y ω - matVecMul (matTranspose (1 + soFresh M (hl₀ s) (hl s) y ω)) (v s y ω)
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∀ s ≤ top, 0 < 𝒟 s ∧ 𝒟 s < ⊤) → (∀ s < top, 𝒟 s ≤ 2 * 𝒟 (s + 1)) →
    (∀ s < top, ∀ y, Measurable[sigmaLE M (scale s) Set.univ] (v s y)) →
    (∀ y, Measurable[completedSigma M] (v top y)) →
    -- (i)
    (∀ s < top, ∀ i : pairIndex d n (scale s) (scale (s + 1)) m,
      ∃ (r₀ : Fin (blockLength κ M.gamma).toNat) (a : ℕ),
        scale s = residueScale n (blockLength κ M.gamma) r₀ a ∧
        IsObservedFamily (𝒲 t) M p n r₀ a (𝒟 s) fun y : pairCells d n (scale s) i.1 ↦ v s y.1) →
    -- (ii)
    (∀ (i : I) (q : ℝ), 1 ≤ q → q ≤ p → ∫⁻ ω, ENNReal.ofReal
      (Real.exp (2 * p * matrixOperatorNorm (soFresh M (hl₀ 0) (hl 0) i.2.1 ω)) *
        vecNorm (v 0 i.2.1 ω) ^ (p - q) * vecNorm (R 0 i.2.1 ω) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C₁ * Real.sqrt (q * γ)) ^ q * 𝒟 0) →
    (∀ s, 1 ≤ s → s + 1 < top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (Real.exp
      (2 * p * matrixOperatorNorm (soFresh M (hl₀ s) (hl s) i.2.1 ω))) *
        ENNReal.ofReal (vecNorm (R s i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
          ENNReal.ofReal (C₁ * Real.sqrt (p * γ)) ^ p * 𝒟 s) →
    -- (iii)
    (∀ s, s + 2 ≤ top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top (s + 2) ω) ^ p *
      ENNReal.ofReal (vecNorm (R (s + 1) i.2.1 ω - matVecMul (matTranspose
        (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ i.2.1 ω)) (v s i.2.1 ω))) ^ p
          ∂completedLaw M) ∂ν) ≤ ENNReal.ofReal (C₁ * p * γ) ^ p * 𝒟 s) →
    -- (e.so.chain)
    (∀ s < top, ∀ q : ℝ, 0 < q → q ≤ p → (s + 1 = top → 1 ≤ q) →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hT i top (s + 1) ω ^ p * vecNorm (v s y.1 ω) ^ (p - q) *
          vecNorm (R s y.1 ω) ^ q) ∂completedLaw M ≤
        ENNReal.ofReal (C * Real.sqrt (max q 1 * γ)) ^ q * 𝒟 s) ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
      -- (e.so.sigma)
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (v (top - 1) y.1 ω) ^ p * matrixOperatorNorm (coarseSlope M hT i ω) ^ q)
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * 𝒟 (top - 1)) ∧
      -- Theorem 3.14(a)
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (v (top - 1) y.1 ω) ^ (p - q) *
          (vecNorm (matVecMul (matTranspose (1 + blockFresh M hT i ω)) (R (top - 1) y.1 ω)) +
            matrixOperatorNorm (coarseSlope M hT i ω) * vecNorm (v (top - 1) y.1 ω)) ^ q)
              ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * 𝒟 (top - 1)) ∧
    -- Lemma 14.9
    (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∀ w ∈ 𝒲 t M p n r (b - 1 - j) i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
      ∫⁻ ω, (1 + w ω) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ)) ∧
    -- Lemma 14.10
    (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      (∃ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
        (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
        (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m),
        LocalStability.modifiedMean M hlo hhi h₁ h₂ (blockFresh M hs i)
          =ᵐ[M.P.toMeasure.completion] X) ∧
    ∀ w ∈ 𝒲 t M p n r (b - 1 - j) i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
      ∫⁻ ω, (1 + w ω) * ENNReal.ofReal (matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (C * p * γ)) ∧
    -- Lemma 14.11
    (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) res (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {s : ℝ≥0∞}, 0 < s → s < ⊤ →
    ∀ η : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d,
      (∀ i, IsObservedFamily (𝒲 t) M p n res (b - 1 - j) s (η i)) →
    ∀ Φ : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Mat d → Mat d,
      (∀ i y A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ i y ω A) →
      (∀ i y, ∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ i y ω A) ≤
          Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * (s.toReal + vecNorm (η i y ω) ^ p) ∧
        matrixOperatorNorm (Φ i y ω A - Φ i y ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') * (s.toReal + vecNorm (η i y ω) ^ p)) →
      let F := fun ω ↦ pairCellAvg fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)
      Integrable F M.P.toMeasure ∧ |∫ ω, F ω ∂M.P.toMeasure| ≤ C * p * γ * s.toReal) ∧
    -- Lemma 14.12
    (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ (t : Λ) (C₁ : ℝ), 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) res (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {D' D₁ D₂ : ℝ≥0∞}, 0 < D' → D' ≤ 2 * D₁ → D₁ < ⊤ →
    ∀ (f c x v w : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d),
      (∀ i y ω, f i y ω = matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) +
        matVecMul (matTranspose (coarseSlope M hs i ω)) (x i y ω) + w i y ω) →
      (∀ i y ω, matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) =
        matVecMul (matTranspose (laggedFactor M hs i ω)) (x i y ω) + v i y ω) →
      (∀ i y, AEMeasurable (f i y) M.P.toMeasure) →
      (∀ i y, Measurable[sigmaLE M L Set.univ] (c i y)) →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (f i y ω) ^ p) ∂M.P.toMeasure = D₂ →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (c i y ω) ^ p) ∂M.P.toMeasure = D₁ →
      (∀ i, IsObservedFamily (𝒲 t) M p n res (b - 1 - j) D' (x i)) →
      (∀ i i' (T : Mat d),
        cellAvg _ (fun y ↦ ∫ ω, matInner (Proof.recurrenceTest p (x i y ω) 1) T ∂M.P.toMeasure) =
          cellAvg _ fun y ↦ ∫ ω, matInner (Proof.recurrenceTest p (x i' y ω) 1) T
            ∂M.P.toMeasure) →
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            vecNorm (x i y ω) ^ (p - q) *
              (vecNorm (v i y ω) + matrixOperatorNorm (coarseSlope M hs i ω) *
                vecNorm (x i y ω)) ^ q) ∂M.P.toMeasure) ≤
          ENNReal.ofReal ((C₁ * Real.sqrt (q * γ)) ^ q) * D') →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (w i y ω) ^ p) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((C₁ * p * γ) ^ p) * D' →
      D₂ < ⊤ ∧ |D₂.toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) * D₁.toReal -
          p * meanSlope M hs * D'.toReal| ≤ C * p ^ 2 * γ * D₁.toReal) := by
  obtain ⟨J₂, H₈⟩ := so_chain_of_observed d hd hcstar hκ
  obtain ⟨J₃, H₁₀⟩ := LocalStability.local_stability_of_weight d hd cstar hcstar κ hκ
  obtain ⟨J₄, H₁₁⟩ := exists_decoupling_of_observed d hd cstar hcstar κ hκ
  obtain ⟨J₅, H₁₂⟩ := recurrence_of_observed d hd cstar hcstar κ hκ
  refine ⟨max 1 (max J₂ (max J₃ (max J₄ J₅))), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJ₁, hJ₂, hJ₃, hJ₄, hJ₅⟩ := hJ
  refine ⟨LocalStability.choices_neBot hd hcstar.1 κ (Nat.le_add_left 1 (j + 3 * J + 2)), ?_⟩
  filter_upwards [LocalStability.eventually_isAdmissible cstar κ _,
    LocalStability.eventually_mem_boundedWeights hd hcstar hκ (Nat.le_add_left 1 (j + 3 * J + 2)),
    H₈ J j J₀ hJ₂ hj hJ₀,
    FirstOrder.one_shell_changes_b_of_weight d hd cstar hcstar κ hκ J j J₀ hJ₁ hj hJ₀,
    H₁₀ J j J₀ hJ₃ hj hJ₀, H₁₁ J j J₀ hJ₄ hj hJ₀, H₁₂ J j J₀ hJ₅ hj hJ₀]
    with P hP hw h₈ h₉ h₁₀ h₁₁ h₁₂
  exact ⟨hP, hw, fun Λ 𝒲 hr hc ↦
    ⟨h₈ Λ 𝒲 hr, h₉ Λ 𝒲 hr, h₁₀ Λ 𝒲 hc, h₁₁ Λ 𝒲 hr hc, h₁₂ Λ 𝒲 hr hc⟩⟩

end AnomalousScaling
