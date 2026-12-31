module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import ScalarMultifractal.Thin.Block.Tree

/-! # One block, survival and trees of finite height (Lemmas 9.6-9.8)

Source: `sections/09-thin.tex:71-98`. The statements of the three lemmas for the events `𝖡` of
Lemma 9.6, with the constants in the order of the source: (Q1) `K`, (Q2) `L`, (Q4) `b`, `t`,
(Q5) `u₀`, and then the bound of `γ`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

open Classical in
/-- **Survival and trees (Lemmas 9.6-9.8).** For `γ ≤ γ₄` there are events `Ev` of the blocks such that
the events `𝖲_j` depend on the shells of the scales at most `r + 2` on the closure of `W_I`, fail with
probability at most `u₀`, and carry the trees of height `j` for every slope family `S₀ ≠ 0`, every `e`
with `|e - x₀| ≤ θ`, and every block which passes the tests and is balanced, or is `A_* = □_{-2}`. -/
theorem exists_block_trees (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C Cexc : ℝ, 1 ≤ C ∧ 0 < Cexc ∧ ∀ K θ L β B x₀ : ℝ, 16 * 3 ^ d ≤ K → 0 < θ →
    0 < L → 0 < β → 0 < B → Real.log (4 * C * K / cP d) ≤ θ * L →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    (let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ → ENNReal.ofReal (100 * 3 ^ d * β) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) →
    ∃ (b₁ : ℕ) (t₁ : ℝ), 2 ≤ b₁ ∧ t₁ ∈ Set.Ioc 0 1 ∧
    ∀ (b : ℕ) (t : ℝ), b₁ ≤ b → t ∈ Set.Ioc 0 t₁ → Cexc * b * t ≤ 1 → ∀ u₀ : ℝ, 0 < u₀ → 4 * u₀ ≤ β →
    ∃ γ₄ η₃ : ℝ, 0 < γ₄ ∧ 0 < η₃ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₄ →
    ∃ Ev : ℕ → ℤ → Vec d → Set (ℤ → ShellField d),
    ∀ (j : ℕ) (Ms : ℕ → ℕ), (∀ i < j, |γ * Ms i * Real.log 3 - L| ≤ η₃) →
    ∀ (r : ℤ) (x : Vec d), r ≤ -2 → cube x r ⊆ cube 0 0 →
      molecularRatio M.nu γ cstar (treeScale r Ms j + 2) ≤ η₃ →
      (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
        MeasurableSet[sigmaLE M (r + 2) U] (survival Ev β j Ms r x)) ∧
      M.P.toMeasure (survival Ev β j Ms r x)ᶜ ≤ ENNReal.ofReal u₀ ∧
      ∀ ω ∈ survival Ev β j Ms r x, ∀ (S₀ : ι → Vec d) (e yref : ℝ), 0 < slopeSq S₀ →
        |e - x₀| ≤ θ → (∀ i < j, |e| * |γ * Ms i * Real.log 3 - L| ≤ θ * L / 2) →
        ((PassesTests γ M b t x r ω ∧ Balanced M S₀ K b x r ω ∧
        yref = cellEnergy M S₀ (cube x r) ω) ∨
      (r = -2 ∧ x = 0 ∧ yref = slopeSq S₀)) →
        ∃ 𝒯 : ℕ → Finset (Fin d → ℤ), 𝒯 0 = {0} ∧ ∀ g < j,
          𝒯 (g + 1) ⊆ cellFin d (treeScale r Ms (g + 1)) r ∧
          (∀ p ∈ 𝒯 g, ((𝒯 (g + 1)).filter fun q ↦
            cube (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ⊆
              cube (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g)).card =
                ⌊β * 3 ^ (d * Ms g)⌋₊) ∧
          (∀ q ∈ 𝒯 (g + 1), ∃ p ∈ 𝒯 g,
            cube (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ⊆
              cube (x + latticePt (treeScale r Ms g) p) (treeScale r Ms g)) ∧
          ∀ q ∈ 𝒯 (g + 1),
            PassesTests γ M b t (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ω ∧
            Balanced M S₀ K b (x + latticePt (treeScale r Ms (g + 1)) q) (treeScale r Ms (g + 1)) ω ∧
            |Real.log (cellEnergy M S₀ (cube (x + latticePt (treeScale r Ms (g + 1)) q)
                (treeScale r Ms (g + 1))) ω / yref) -
              e * ∑ i ∈ Finset.range (g + 1), γ * Ms i * Real.log 3| ≤ 8 * θ * L := by
  obtain ⟨C, Cexc, hC, hCexc, H⟩ := exists_block ι d hd cstar hc
  refine ⟨C, Cexc, hC, hCexc, fun K θ L β B x₀ hK hθ hL hβ hB hlog Ω₀ _ P₀ _ G₀ hG₀ hband ↦ ?_⟩
  obtain ⟨b₁, t₁, hb₁, ht₁, H⟩ := H K θ L β B {x₀ - 4 * θ, x₀ + 4 * θ} hK hθ hL hβ hB hlog Ω₀ P₀ G₀
    hG₀ fun S hS σ hσ ↦ hband S hS σ (by simpa using hσ)
  refine ⟨b₁, t₁, hb₁, ht₁, fun b t hb ht hbt u₀ hu huβ ↦ ?_⟩
  obtain ⟨γ₃, η₃, hγ₃, hη₃, H⟩ := H b t hb ht hbt (u₀ / 2) (half_pos hu)
  obtain ⟨γ₄, hγ₄, H'⟩ := exists_measure_survival_compl_le d hc.1 hL hβ hu huβ
  refine ⟨min γ₃ γ₄, min η₃ (L / 2), lt_min hγ₃ hγ₄, lt_min hη₃ (half_pos hL), fun γ M hM hR hγ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨Ev, hEv⟩ := H γ M hM hR (hγ.trans (min_le_left _ _))
  refine ⟨Ev, fun j Ms hMs r x hr hx hρ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := H' γ M hM (hγ.trans (min_le_right _ _)) (min η₃ (L / 2)) (min η₃ (L / 2)) Ev
    (min_le_right _ _) (fun M' r x a₁ a₂ a₃ a₄ ↦ by
      obtain ⟨-, k₁, k₂, -⟩ := hEv M' r x (a₁.trans (min_le_left _ _)) a₂ a₃
        (a₄.trans (min_le_left _ _))
      exact ⟨k₁, k₂⟩) j Ms hMs r x hr hx hρ
  refine ⟨h₁, h₂, fun ω hω S₀ e yref hS₀ he hH hroot ↦ ?_⟩
  exact exists_tree_of_mem_survival (S₀ := S₀) (η := min η₃ (L / 2)) (ρ := min η₃ (L / 2)) (x₀ := x₀)
    hβ.le hθ hL hγ0 hc.1 (fun M' r x a₁ a₂ a₃ a₄ a₅ σ hσ ↦
      (hEv M' r x (a₁.trans (min_le_left _ _)) a₂ a₃ (a₄.trans (min_le_left _ _))).2.2.2 ω a₅ S₀ hS₀ σ
        (by simpa using hσ)) he j Ms hMs hH hr hx hρ hω
    (hroot.imp id fun h ↦ ⟨h.1, h.2.1, hS₀, h.2.2⟩)

end ScalarMultifractal.Thin.Block
