module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Thin.Trees.Consequences
import ScalarMultifractal.Thin.Trees.Main

/-! # Consequences of the trees (Lemma 9.11)

Source: `sections/09-thin.tex:124-131`. The statement: Lemma 9.9 and the deterministic consequences
of one tree, with `α = d - γx` and `δ = γχ`, `χ = J_X(x) + 2v₀`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

variable {d : ℕ}

/-- Lemma 9.11 (consequences of the trees, `09-thin.tex:124–130`), on its own event (that of Lemma
9.9; the proof is Lemma 9.9 and the deterministic argument of `09-thin.tex:131`). For a compact
`X ⊂ ℝ` and `v₀ > 0`, `γ₅` is an existential constant of the data, `X`, `v₀`. For every `γ ≤ γ₅`,
every law and every energy measure, in the vector case (`X ⊂ (−1, ∞)`, `J_X = J`, almost surely on
`{τ(A_*) > 0}`) and in the scalar case (`J_X = J_e`, fixed unit `ξ`, almost surely on
`{μ_ξ(A_*) > 0}`), for every `x ∈ X`, with `χ = J_X(x) + 2v₀`: (a)
`dim_H E_μ(d − γx; A_*) ≥ d − γχ`; (b) `T̄(q; μ, A_*) ≤ q(d − γx) − d + γχ` for every real `q ≠ 0`,
and `liminf_N s_N(μ, A_*) ≥ d − γx`;
(c) for every `A < d − γx`, `liminf_N N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(A_*)} 𝟙{μ(Q) < 3^{−AN}} ≥ −γχ`. -/
theorem tree_consequences (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let xs : ℝ := -(2 / ((d : ℝ) + 2))
    ∀ X : Set ℝ, IsCompact X → ∀ v0 : ℝ, 0 < v0 →
    ∃ γ5 : ℝ, 0 < γ5 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ5 →
      let cons (ν : Measure (Vec d)) [IsFiniteMeasure ν]
          (hν : ν (closure (cube (0 : Vec d) 0))ᶜ = 0) (x χ : ℝ) : Prop :=
        (((d : ℝ) - γ * χ : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet ν (d - γ * x) (cube 0 (-2)) (cube_isDomain 0 (-2)).1) ∧
        (∀ q : ℝ, ∀ hq : q ≠ 0,
          limsup (fun N : ℕ ↦ partitionExponent ν q
              (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq
              (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
            ((q * (d - γ * x) - d + γ * χ : ℝ) : EReal)) ∧
        ((((d : ℝ) - γ * x : ℝ) : EReal) ≤
          liminf (fun N : ℕ ↦ maxCellExponent ν hν 0 (-2)
            (by
              have hz : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
                funext i
                simp [latticePt, Pi.smul_apply]
              rw [hz]
              exact cube_sub_two_subset 0 0) (N + 2) (by omega) (by omega))
            atTop) ∧
        ∀ A : ℝ, A < d - γ * x →
          ((-(γ * χ) : ℝ) : EReal) ≤ lowerLogRate (fun k : ℕ ↦
            (∑ Q ∈ cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega),
                ({Q' | ν Q' < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((k : ℝ) + 2))))} :
                  Set (Set (Vec d))).indicator (fun _ ↦ (1 : ℝ≥0∞)) Q) /
              ((cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega)).card : ℝ≥0∞))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ hX : X ⊆ Set.Ioi (-1), ∀ᵐ ω ∂M.P.toMeasure,
          ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < traceMeasure (μ ω) hA (cube 0 (-2)) → ∀ (x : ℝ) (hx : x ∈ X),
            ∃ hν : traceMeasure (μ ω) hA (closure (cube (0 : Vec d) 0))ᶜ = 0,
            cons (traceMeasure (μ ω) hA) hν x
              (sigmaOneRate (d := d) hd x (le_of_lt (Set.mem_Ioi.mp (hX hx))) + 2 * v0)) ∧
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ᵐ ω ∂M.P.toMeasure,
          0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) → ∀ x ∈ X,
            ∃ hν : slopeEnergyMeasure ξ (μ ω) (closure (cube (0 : Vec d) 0))ᶜ = 0,
            cons (slopeEnergyMeasure ξ (μ ω)) hν x (((d : ℝ) + 2) / 8 * (x - xs) ^ 2 + 2 * v0) := by
  have : NeZero d := ⟨by omega⟩
  intro xs X hX v0 hv0
  obtain ⟨γ₁, hγ₁, H₁⟩ := infinite_trees d hd cstar hcstar κ hκ X hX v0 hv0
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ?_⟩
  intro cons M hM hR μ hμ
  have hfaces := H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hR μ hμ
  obtain ⟨Hv, Hs⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hR μ hμ
  refine ⟨fun hX1 ↦ ?_, fun ξ hξ ↦ ?_⟩
  · filter_upwards [hfaces, Hv hX1] with ω ⟨hA, hF⟩ ⟨_, hω⟩
    refine ⟨hA, fun hpos x hx ↦ ?_⟩
    have hν : traceMeasure (μ ω) hA (closure (cube (0 : Vec d) 0))ᶜ = 0 := (hF none).1
    obtain ⟨N, B, b, K, C, hN, hB, hK, hC, hdim, r, zR, Tr, hR, hRpos, h0, h1, h2, h3, h4⟩ := hω hpos x hx
    exact ⟨hν, Thin.Trees.consequences_of_tree _ hν _ hN hB hK hC hdim hR hRpos h0 h1 h2 h3 h4⟩
  · filter_upwards [hfaces, Hs ξ hξ] with ω ⟨hA, hF⟩ hω hpos x hx
    have hν : slopeEnergyMeasure ξ (μ ω) (closure (cube (0 : Vec d) 0))ᶜ = 0 := (hF (some ⟨ξ, hξ⟩)).1
    obtain ⟨N, B, b, K, C, hN, hB, hK, hC, hdim, r, zR, Tr, hR, hRpos, h0, h1, h2, h3, h4⟩ := hω hpos x hx
    exact ⟨hν, Thin.Trees.consequences_of_tree _ hν _ hN hB hK hC hdim hR hRpos h0 h1 h2 h3 h4⟩

end ScalarMultifractal
