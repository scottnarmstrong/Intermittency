module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Levels.OneParent.Assembly
import ScalarMultifractal.Levels.OneParent.Relaxed

/-!
# One parent

Source: `sections/07-levels.tex:85-136` (Proposition 7.5). The relaxed statement at small viscosity
(`Relaxed`) is passed to the energy measure (`Assembly`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal

/-- Proposition 7.5 (one parent, `07-levels.tex:85–90`; proof `07-levels.tex:93–136`). `γ₀` is an existential
constant of the data, `q₀`, `q₁` (that of Theorem 3.7; `γ₀ ≤ γ_B` is not restated). For every law, with `ξ_p`
on `[q₀ + 1/2, 2q₁ + 1]` (value and uniqueness), the concave pressure `T` on the corresponding order window,
and `K₀ = 4·81^d`: for every compact `K ⊂ D`, every `H > d + 2 + sup_{b ∈ J} |T'_+(b) − d|`, every
`b ∈ J = (q₀, q₁)` at which `T` is differentiable (`t = T'(b)`, `s = bt − T(b)`), `η > 0` and `A > 0`, there
are `C_A`, `m₀` (law, `γ`, `K`, `H`, `A`, `η`, `b`) such that, for every energy measure, `m ≥ m₀` and cell `I`
of scale `−m` with centre in `K`, with `L = ⌊√m⌋`: the event that the implication fails is measurable, has
probability at most `C_A e^{−Am}`, and for every `σ`-field `𝒢 ⊆ 𝓕` its conditional probability given `𝒢` is at
most `e^{−Am/2}` outside an event `Γ ∈ 𝒢` of probability at most `C_A e^{−Am/2}`; and if `A > d log 3`, almost
surely the implication holds for every such cell of every sufficiently small scale. The implication,
simultaneously for `μ = τ` and every `μ = μ_ξ`: if `I` is eligible for `μ` (`μ(I) ≥ 3^{−Hm}`,
`μ(81I) ≤ K₀μ(I)`), there are at least `3^{(s−η)L}` cells `Q ∈ 𝒞_{−m−L}(27I)` with pairwise disjoint closures
`closure(81Q) ⊆ 27I`, `3^{−(t+η)L} ≤ μ(Q)/μ(I) ≤ 3^{−(t−η)L}` and `μ(81Q) ≤ K₀μ(Q)`. Masses are the cell
masses `tr M_γ(ω)(E)`, `ξ·M_γ(ω)(E)ξ` (`energyCellMass`), which are `τ(E)`, `μ_ξ(E)` on the positive
semidefinite event (`energyMeasureOf_apply`). -/
theorem one_parent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    let p0 : ℝ := q0 + 1 / 2
    let P : ℝ := 2 * q1 + 1
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc (p0 / 2) (P / 2)) T ∧
        let K0 : ℝ := 4 * 81 ^ d
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) < H →
        ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b →
        let t : ℝ := deriv T b
        let s : ℝ := b * t - T b
        ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 < A →
        ∃ CA : ℝ, 0 < CA ∧ ∃ m0 : ℕ,
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          let good : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Prop := fun m y ω ↦
            let L : ℕ := ⌊Real.sqrt m⌋₊
            let cI : Vec d := latticePt (-(m : ℤ)) y
            let n : ℤ := -((m : ℤ) + L)
            ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
              let mass : Set (Vec d) → ℝ≥0∞ := energyCellMass e (μ ω)
              ENNReal.ofReal ((3 : ℝ) ^ (-(H * m))) ≤ mass (cube cI (-(m : ℤ))) →
              mass (cube cI (4 - (m : ℤ))) ≤ ENNReal.ofReal K0 * mass (cube cI (-(m : ℤ))) →
              ∃ 𝒬 : Finset (Fin d → ℤ), (3 : ℝ) ^ ((s - η) * L) ≤ 𝒬.card ∧
                (𝒬 : Set (Fin d → ℤ)).PairwiseDisjoint
                  (fun z ↦ closure (cube (latticePt n z) (n + 4))) ∧
                ∀ z ∈ 𝒬,
                  cube (latticePt n z) n ⊆ cube cI (3 - (m : ℤ)) ∧
                  closure (cube (latticePt n z) (n + 4)) ⊆ cube cI (3 - (m : ℤ)) ∧
                  ENNReal.ofReal ((3 : ℝ) ^ (-((t + η) * L))) ≤
                    mass (cube (latticePt n z) n) / mass (cube cI (-(m : ℤ))) ∧
                  mass (cube (latticePt n z) n) / mass (cube cI (-(m : ℤ))) ≤
                    ENNReal.ofReal ((3 : ℝ) ^ (-((t - η) * L))) ∧
                  mass (cube (latticePt n z) (n + 4)) ≤
                    ENNReal.ofReal K0 * mass (cube (latticePt n z) n)
          (∀ m : ℕ, m0 ≤ m → ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K →
            MeasurableSet {ω | ¬ good m y ω} ∧
            M.P.toMeasure {ω | ¬ good m y ω} ≤ ENNReal.ofReal (CA * Real.exp (-(A * m))) ∧
            ∀ G : {G : MeasurableSpace (ℤ → ShellField d) //
                G ≤ (inferInstance : MeasurableSpace (ℤ → ShellField d))},
              ∃ Γ : Set (ℤ → ShellField d), MeasurableSet[G.1] Γ ∧
                M.P.toMeasure Γ ≤ ENNReal.ofReal (CA * Real.exp (-(A * m / 2))) ∧
                ∀ᵐ ω ∂M.P.toMeasure, ω ∉ Γ →
                  condExp G.1 M.P.toMeasure ({ω | ¬ good m y ω}.indicator fun _ ↦ (1 : ℝ)) ω ≤
                    Real.exp (-(A * m / 2))) ∧
          (d * Real.log 3 < A → ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop, ∀ y : Fin d → ℤ,
            latticePt (-(m : ℤ)) y ∈ K → good m y ω) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  obtain ⟨γ₀, hγ₀, H⟩ := Levels.OneParent.one_parent_of_relaxed d hd cstar hcstar κ hκ (fun q0 q1 h0 _ _ ↦ by
    obtain ⟨γ₀, hγ₀, H⟩ := Levels.OneParent.exists_measure_not_relaxedStatement_le d hd cstar hcstar κ hκ q0 q1 h0
    exact ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot ξe hξe ↦ H γ hγ hle M hM hrot ξe hξe _ fun _ ↦ rfl⟩) q0 q1 h0 h01 h1
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hξ, hT, H⟩ := H γ hγ hle M hM hrot
  refine ⟨ξe, hξ, hT, fun K hK hKD h hh b hb hdiff η hη A hA ↦ ?_⟩
  obtain ⟨CA, hCA, m0, H⟩ := H K hK hKD h hh b hb hdiff η hη A hA
  refine ⟨CA, hCA, m0, fun μ hμ ↦ ?_⟩
  intro good
  have e : good = fun (m : ℕ) y ω ↦ ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      Levels.Parent.Eligible h (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) y) m →
      Levels.Parent.HasChildren (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) y) m
        (b * deriv (fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)) b - ((d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)) - η)
        (deriv (fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)) b) η (Levels.Parent.doublingConst d) := by
    funext m y ω
    exact propext (forall_congr' fun _ ↦ and_imp.symm)
  rw [e]
  exact H μ hμ

end ScalarMultifractal
