module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Model.Core.Facts
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Frozen.every_slope_v2
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Trees.Negative
import ScalarMultifractal.Thin.Trees.TreeConsequences

/-! # Proof of `thin_negative_orders`

Source: *The multifractal structure*, `sections/02-results.tex:174-181`; proof
`sections/09-thin.tex:152-154`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- The largest cell exponent decreases when the measure increases. -/
private theorem maxCellExponent_anti {d : ℕ} {ρ ν : Measure (Vec d)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (h : ρ ≤ ν) (hρ : ρ (closure (cube (0 : Vec d) 0))ᶜ = 0) (hν : ν (closure (cube (0 : Vec d) 0))ᶜ = 0)
    (z : Fin d → ℤ) (k : ℤ) (hV : cube (latticePt k z) k ⊆ cube (0 : Vec d) 0) (N : ℕ) (hN : 0 < N)
    (hn : -(N : ℤ) ≤ k) : maxCellExponent ν hν z k hV N hN hn ≤ maxCellExponent ρ hρ z k hV N hN hn := by
  refine Finset.sup'_mono_fun fun Q _ ↦ EReal.div_le_div_right_of_nonneg ?_
    (EReal.neg_le_neg_iff.2 (ENNReal.log_le_log (h Q)))
  exact EReal.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le)

/-- Theorem 3.13 (negative orders and the smallest cells, `02-results.tex:174–181`). `μ = τ` or
`μ = μ_ξ`.
(a) For every `ε ∈ (0, 1)`, `γ₀` is an existential constant of the data and `ε`: for every
`γ ≤ γ₀`, every law and every energy measure, almost surely on `{μ(A_*) > 0}`,
`liminf_N s_N(μ, A_*) ≥ d + (1 − ε)γ`; for `μ = μ_ξ` and every `C₀ > 0`, with its own `γ₀` (data,
`C₀`), the same with `d + C₀γ`.
(b) For every `q < 0` and `ε > 0`, `γ₀` is an existential constant of the data, `q`, `ε`: for every
`γ ≤ γ₀`, every law and every energy measure, almost surely on `{μ_ξ(A_*) > 0}`,
`T̄(q; μ_ξ, A_*) ≤ T₀(q) + εγ`, and almost surely on `{τ(A_*) > 0}`,
`T̄(q; τ, A_*) ≤ d(q − 1) − γK_d(q) + εγ`; `d(q − 1) − γK_d(q)` equals `T₀(q)` for `−1/2 ≤ q < 0`
and is strictly larger for `q < −1/2`.
(c) There is `γ_A > 0` (the threshold of *The intermittent field*, Theorem 3.1, existential here:
data) such that for `γ ≤ γ_A`, if the law has the property (AN) or a Gaussian component, then
`μ(A_*) > 0` almost surely. -/
theorem thin_negative_orders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let sN (ν : Measure (Vec d)) [IsFiniteMeasure ν]
        (hν : ν (closure (cube (0 : Vec d) 0))ᶜ = 0) : EReal :=
      liminf (fun k : ℕ ↦ maxCellExponent ν hν 0 (-2)
        (by
              have hz : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
                funext i
                simp [latticePt, Pi.smul_apply]
              rw [hz]
              exact cube_sub_two_subset 0 0) (k + 2) (by omega) (by omega)) atTop
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            ∃ hν : energyMeasureOf s (μ ω) hA (closure (cube (0 : Vec d) 0))ᶜ = 0,
              (((d : ℝ) + (1 - ε) * γ : ℝ) : EReal) ≤ sN (energyMeasureOf s (μ ω) hA) hν) ∧
    (∀ C0 : ℝ, 0 < C0 →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ∀ᵐ ω ∂M.P.toMeasure, 0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            ∃ hν : slopeEnergyMeasure ξ (μ ω) (closure (cube (0 : Vec d) 0))ᶜ = 0,
              (((d : ℝ) + C0 * γ : ℝ) : EReal) ≤ sN (slopeEnergyMeasure ξ (μ ω)) hν) ∧
    (∀ q : ℝ, ∀ hq : q < 0, ∀ ε : ℝ, 0 < ε →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let a : ℝ := 2 * γ / ((d : ℝ) + 2)
        let T0 : ℝ := d * (q - 1) - a * q * (q - 1)
        let Tbar : Measure (Vec d) → EReal := fun ν ↦
          limsup (fun k : ℕ ↦ partitionExponent ν q
            (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2) (by omega) hq.ne
            (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
              Tbar (slopeEnergyMeasure ξ (μ ω)) ≤ ((T0 + ε * γ : ℝ) : EReal)) ∧
          (∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
            Tbar (traceMeasure (μ ω) hA) ≤
              ((d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q + ε * γ : ℝ) : EReal)) ∧
          (-(1 / 2) ≤ q → d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q = T0) ∧
          (q < -(1 / 2) → T0 < d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q)) ∧
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) := by
  have : NeZero d := ⟨by omega⟩
  intro sN
  obtain ⟨γf, hγf, Hf⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨fun ε hε hε1 ↦ ?_, fun C0 hC0 ↦ ?_, fun q hq ε hε ↦ ?_, ?_⟩
  · have hx : -1 < -1 + ε / 2 := by linarith
    obtain ⟨γ1, h1, H⟩ := tree_consequences d hd cstar hcstar κ hκ {-1 + ε / 2} isCompact_singleton 1 one_pos
    refine ⟨min γ1 γf, lt_min h1 hγf, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
    filter_upwards [(H γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ).1 (Set.singleton_subset_iff.2 hx),
      Hf γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω ⟨hA, hω⟩ ⟨_, hF⟩
    refine ⟨hA, fun hpos ↦ ⟨(hF s).1, ?_⟩⟩
    have hs : energyMeasureOf s (μ ω) hA ≤ traceMeasure (μ ω) hA := by
      cases s with
      | none => exact le_rfl
      | some ξ => exact Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA ξ.2
    obtain ⟨hν, -, -, h, -⟩ := hω (hpos.trans_le (hs _)) _ rfl
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h.trans (liminf_le_liminf (.of_forall fun N ↦
      maxCellExponent_anti hs (hF s).1 hν _ _ _ _ _ _)))
    nlinarith
  · obtain ⟨γ1, h1, H⟩ := tree_consequences d hd cstar hcstar κ hκ {-C0} isCompact_singleton 1 one_pos
    refine ⟨γ1, h1, fun γ hγ hle M hM hrot μ hμ ξ hξ ↦ ?_⟩
    filter_upwards [(H γ hγ hle M hM hrot μ hμ).2 ξ hξ] with ω hω hpos
    obtain ⟨hν, -, -, h, -⟩ := hω hpos _ rfl
    refine ⟨hν, le_trans (EReal.coe_le_coe_iff.2 ?_) h⟩
    linarith
  · obtain ⟨γ1, h1, H1⟩ := tree_consequences d hd cstar hcstar κ hκ {(4 * q - 2) / ((d : ℝ) + 2)}
      isCompact_singleton (ε / 2) (by positivity)
    obtain ⟨-, -, Hcmp, Hτ⟩ := trace_negative_orders d hd cstar hcstar κ hκ
    obtain ⟨γ2, h2, H2⟩ := Hτ q hq ε hε
    refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle ↦ ?_⟩
    intro a T0 Tbar M hM hrot μ hμ
    refine ⟨fun ξ hξ ↦ ?_, H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ, Hcmp γ hγ q hq⟩
    filter_upwards [(H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ).2 ξ hξ] with ω hω hpos
    obtain ⟨-, -, h, -⟩ := hω hpos _ rfl
    refine (h q hq.ne).trans_eq (congrArg _ ?_)
    simp only [T0, a]
    field_simp
    ring
  · obtain ⟨γ1, h1, H⟩ := every_slope_v2 d hd cstar hcstar
    obtain ⟨_, _, _, -, -, -, -, -, H⟩ := H κ hκ
    refine ⟨min γ1 γf, lt_min h1 hγf, fun γ hγ hle M hM hrot hlaw μ hμ s ↦ ?_⟩
    obtain ⟨-, -, H⟩ := (H γ hγ (hle.trans (min_le_left _ _))).2 M hM hrot hlaw |>.2 μ hμ
    obtain ⟨-, H, -⟩ := H 0 ((3 : ℝ) ^ (-2 : ℤ) / 2) (by positivity) (Dimension.cube_eq_ball (0 : Vec d) (-2)).ge
    have hnull : M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
        vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ≤ 0} = 0 := by
      refine le_antisymm (ge_of_tendsto H ?_) zero_le
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine measure_mono fun ω ⟨ξ, hξ, h⟩ ↦ ⟨ξ, hξ, ?_⟩
      rw [← Dimension.cube_eq_ball]
      exact h.trans_lt hε
    filter_upwards [Hf γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ,
      measure_eq_zero_iff_ae_notMem.1 hnull] with ω ⟨hA, _⟩ hω
    refine ⟨hA, ?_⟩
    have hpos (ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : 0 < energyCellMass (some ξ) (μ ω) (cube 0 (-2)) :=
      ENNReal.ofReal_pos.2 (not_le.1 fun h ↦ hω ⟨ξ.1, ξ.2, h⟩)
    rw [energyMeasureOf_apply s hA (measurableSet_cube _ _)]
    cases s with
    | some ξ => exact hpos ξ
    | none =>
      exact (hpos ⟨Pi.single 0 1, bkrem_vecNorm_single 0⟩).trans_le
        (Thin.Envelope.energyCellMass_le_none _ hA (measurableSet_cube _ _))

end

end ScalarMultifractal.Provider
