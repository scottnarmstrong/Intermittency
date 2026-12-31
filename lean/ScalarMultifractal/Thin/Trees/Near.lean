module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import ScalarMultifractal.Thin.Block.Form
public import ScalarMultifractal.Thin.Trees.Convert
import IntermittentField.Corollaries.DissPair.Nest
import ScalarMultifractal.Thin.Trees.Blocks
import ScalarMultifractal.Thin.Trees.Zero

/-! # The trees for the exponents of a compact set (Lemma 9.9, Step 0)

Source: `sections/09-thin.tex:104`. For the exponents near one `x₀` the parameters `θ`, `L`, the block
length and the number of children are fixed by the bands of `x₀`; the finitely many intervals which
cover a compact set are combined. The vector case and the scalar case are the choices `S₀ = (e_a)_a`
and `S₀ = ξ` of the slopes. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

private theorem quadForm_nonneg {ι : Type} [Fintype ι] (S₀ : ι → Vec d) {A : Mat d}
    (hA : A.PosSemidef) : 0 ≤ quadForm S₀ A :=
  Finset.sum_nonneg fun a _ ↦ hA.dotProduct_mulVec_nonneg (S₀ a)

/-- **The trees for the exponents near `x₀`.** -/
private theorem exists_ae_hasTree_near (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {x₀ θ J₀ v0 : ℝ} (hJ₀ : 0 ≤ J₀) (hv0 : 0 < v0)
    (hθ : 0 < θ) (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : ∀ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J₀ + v0 / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) →
      ∀ S₀ : ι → Vec d, 0 < slopeSq S₀ → (∀ A : Mat d, A.PosSemidef → quadForm S₀ A ≤ Matrix.trace A) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ν : Measure (Vec d),
        (∀ E, MeasurableSet E → ν E = ENNReal.ofReal (quadForm S₀ (μ ω E))) →
        (∀ (n : ℤ) (y : Fin d → ℤ), ν (frontier (cube (latticePt n y) n)) = 0) →
        0 < ν (cube 0 (-2)) → ∀ x : ℝ, |x - x₀| < θ → ∀ Jx : ℝ, J₀ ≤ Jx + v0 → HasTree d γ v0 ν x Jx := by
  obtain ⟨K, A₀, hK, H⟩ := exists_ae_infinite_trees ι d hd cstar hc
  obtain ⟨L, ⟨hL, hAL, B, hB, hband⟩, hLv⟩ := ((hband A₀).and
    ((tendsto_id.const_mul_atTop hv0).eventually_ge_atTop (2 * (Real.log 2 + 1)))).exists
  obtain ⟨b, η₃, γ₁, hη₃, hγ₁, H⟩ := H θ L _ B x₀ hθ hL (Real.exp_pos (-((J₀ + v0 / 2) * L))) hB hAL
    Ω₀ P₀ G₀ hG₀ hband
  obtain ⟨γ₂, hγ₂, Hb⟩ := exists_blocks (d := d) (η := min η₃ (θ * L / 2)) (R := |x₀| + θ + 1)
    (by omega) hJ₀ hv0 hL hLv (by positivity) (by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom ↦ ?_⟩
  obtain ⟨N, hN1, hN, hNR, hB1, hdim⟩ := Hb γ hγ (hle.trans (min_le_right _ _))
  filter_upwards [H γ M hM hR (hle.trans (min_le_left _ _)) μ hμ hpsd N hN1 (hN.trans (min_le_left _ _)) S₀
    hS₀ hdom, hpsd] with ω hω hA ν hν hfr hpos x hx Jx hJx
  rw [hν _ (cube_isDomain _ _).1.measurableSet] at hpos
  obtain ⟨r, -, zR, hRsub, hRpos, hT⟩ := hω (ENNReal.ofReal_pos.1 hpos)
  have hxabs : |x| ≤ |x₀| + θ + 1 := by
    have := abs_sub_abs_le_abs_sub x x₀
    linarith only [this, hx]
  refine hasTree_of_isCellTree (f := massArray S₀ (μ ω)) (fun n y ↦ ?_) (fun n y ↦ ?_) hfr hN1 hB1 hK
    (Real.one_le_exp (by positivity)) ((sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hγ.le) _).trans hdim)
    hRsub hRpos (hT x ⟨hx.le, (mul_le_mul_of_nonneg_right hxabs (abs_nonneg _)).trans
      (hNR.trans (min_le_right _ _))⟩)
  · rw [hν _ (cube_isDomain _ _).1.measurableSet, massArray_eq, mul_inv_cancel_left₀ (by positivity)]
  · rw [massArray_eq]
    exact mul_nonneg (by positivity) (quadForm_nonneg S₀ (hA _ (cube_isDomain _ _).1.measurableSet))
  · linarith only [hJx]

/-- **The trees for the exponents of a compact set.** -/
theorem exists_ae_hasTree (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {X : Set ℝ} (hX : IsCompact X) {J : ℝ → ℝ} {v0 : ℝ}
    (hv0 : 0 < v0) (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : ∀ x₀ ∈ X, 0 ≤ J x₀ ∧ ∃ θ : ℝ, 0 < θ ∧ (∀ x ∈ X, |x - x₀| < θ → J x₀ ≤ J x + v0) ∧
      ∀ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J x₀ + v0 / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) →
      ∀ S₀ : ι → Vec d, 0 < slopeSq S₀ → (∀ A : Mat d, A.PosSemidef → quadForm S₀ A ≤ Matrix.trace A) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ν : Measure (Vec d),
        (∀ E, MeasurableSet E → ν E = ENNReal.ofReal (quadForm S₀ (μ ω E))) →
        (∀ (n : ℤ) (y : Fin d → ℤ), ν (frontier (cube (latticePt n y) n)) = 0) →
        0 < ν (cube 0 (-2)) → ∀ x ∈ X, HasTree d γ v0 ν x (J x) := by
  refine hX.induction_on (p := fun X' ↦ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) →
      ∀ S₀ : ι → Vec d, 0 < slopeSq S₀ → (∀ A : Mat d, A.PosSemidef → quadForm S₀ A ≤ Matrix.trace A) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ν : Measure (Vec d),
        (∀ E, MeasurableSet E → ν E = ENNReal.ofReal (quadForm S₀ (μ ω E))) →
        (∀ (n : ℤ) (y : Fin d → ℤ), ν (frontier (cube (latticePt n y) n)) = 0) →
        0 < ν (cube 0 (-2)) → ∀ x ∈ X', HasTree d γ v0 ν x (J x)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ .of_forall fun _ _ _ _ _ _ hx ↦ absurd hx (by simp)⟩
  · rintro s t hst ⟨γ₀, hγ₀, H⟩
    refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom ↦ ?_⟩
    filter_upwards [H γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom] with ω hω ν h1 h2 h3 x hx
    exact hω ν h1 h2 h3 x (hst hx)
  · rintro s t ⟨γ₁, hγ₁, H₁⟩ ⟨γ₂, hγ₂, H₂⟩
    refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom ↦ ?_⟩
    filter_upwards [H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hR μ hμ hpsd S₀ hS₀ hdom,
      H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hR μ hμ hpsd S₀ hS₀ hdom] with ω hω₁ hω₂ ν h1 h2 h3 x hx
    exact hx.elim (hω₁ ν h1 h2 h3 x) (hω₂ ν h1 h2 h3 x)
  · intro x₀ hx₀
    obtain ⟨hJ₀, θ, hθ, hJ, hb⟩ := hband x₀ hx₀
    obtain ⟨γ₀, hγ₀, H⟩ := exists_ae_hasTree_near ι d hd cstar hc hJ₀ hv0 hθ Ω₀ P₀ G₀ hG₀ hb
    refine ⟨X ∩ Metric.ball x₀ θ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hθ), γ₀, hγ₀,
      fun γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom ↦ ?_⟩
    filter_upwards [H γ hγ hle M hM hR μ hμ hpsd S₀ hS₀ hdom] with ω hω ν h1 h2 h3 x hx
    have hx' : |x - x₀| < θ := by rw [← Real.dist_eq]; exact hx.2
    exact hω ν h1 h2 h3 x hx' (J x) (hJ x hx.1 hx')

end ScalarMultifractal.Thin.Trees
