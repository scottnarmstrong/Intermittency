module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
import IntermittentField.Genealogy.Hierarchical.Main
import IntermittentField.Genealogy.Hierarchical.Tail
import MatrixChaos.Frozen.identDistrib_edgeProduct_brownianSL

/-! # Proof of `IntermittentField.tendsto_cells_hierarchical` (Theorem 3.6(b), `ν > 0`)

`06:108-118`: the mean-square clause `gnhier_l2` (from `tendsto_cells_translated`) gives weak
convergence of the cell laws (`gnhier_weak`), and the moment bound `gnhier_moment` extends it to
polynomial growth (`gnhier_poly`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_cells_hierarchical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (M N).nu (γ N) cstar ((S N).scale v + 2) ≤ R)
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N)) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    let X : ℕ → (Fin V → Fin d → ℤ) × (ℤ → ShellField d) → Fin V → Mat d × Mat d :=
      fun N p v ↦
        (cubeMatrix (M N).nu_pos (S N).outer 0
            (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2,
          energyTensor (M N) (S N).outer
            (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2)
    MatrixChaos.IsTreeData lam lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree V), T.height = lam → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Y : Ω₁ → Fin V → Mat d × Mat d := fun ω v ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
          Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))
      (∀ N, AEMeasurable (X N) ((π N).toMeasure.prod (M N).P.toMeasure)) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop,
          Integrable (fun p ↦ g (X N p)) ((π N).toMeasure.prod (M N).P.toMeasure)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂(M N).P.toMeasure -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂(π N).toMeasure) atTop (𝓝 0)) := by
  have _ := hrule
  have : NeZero d := ⟨by omega⟩
  intro lam₂ X
  obtain ⟨hmono, hnn⟩ := gnhier_lam_mono (ν := fun N ↦ (M N).nu) hcstar.1 hγ S hpar hlim
  have hl2 : ∀ v w, lam₂ v w = lam ((S 0).meet v w) := fun v w ↦
    (S 0).gnhier_iSup_eq_meet hmono v w
  have hfun : lam₂ = fun v w ↦ lam ((S 0).meet v w) := funext fun v ↦ funext fun w ↦ hl2 v w
  refine ⟨by rw [hfun]; exact (S 0).gnhier_isTreeData hmono hnn, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T hTh hTb Ω₁ _ P₁ _ Ξ hΞ Y
  have hmeas : ∀ N, AEMeasurable (X N) ((π N).toMeasure.prod (M N).P.toMeasure) := fun N ↦
    gnhier_aemeasurable (S N) (hπ N) (M N)
  have hL2 := fun g ↦ gnhier_l2 hd hcstar hγ hγ0 hM hRot hroot hpar hbuf hϱ hlim hπ hl2 hG₀ hTh
    hTb hΞ g
  have hweak : ∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (X N p)
      ∂(π N).toMeasure.prod (M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁)) := fun g ↦
    gnhier_weak (X := X) hmeas g (hL2 g)
  refine ⟨hmeas, hweak, ?_, hL2⟩
  rintro g hg ⟨Cg, q, hgq⟩
  have hY : AEMeasurable Y P₁ := gnhier_aemeasurable_Y
    (MatrixChaos.identDistrib_edgeProduct_brownianSL hd hG₀ (T := T) (T' := T) rfl rfl hΞ hΞ).aemeasurable_fst lam
  obtain ⟨C, hC⟩ := gnhier_moment hd hcstar hγ hγ0 hM hRot hbuf hϱ hlim hπ
    (p := max q 0 + 1) (by positivity)
  exact gnhier_poly (ρ := fun N ↦ (π N).toMeasure.prod (M N).P.toMeasure) hmeas hY hweak g hg Cg q
    hgq ⟨C, hC⟩

end

end IntermittentField.Provider
