module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.SamplingTree_IsSamplingLaw
public import IntermittentField.Frozen.Defs.SamplingTree_buffer
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.tendsto_cells_hierarchical
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Hierarchical.Mom
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-! # Proof of `IntermittentField.tendsto_cells_hierarchical_inviscid`

Theorem 3.6(b) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:3-6`). As for the translated cells,
`tendsto_cells_hierarchical` is applied to `{M N with nu := ν_N}` and its clauses transfer by `zcells_clauses`;
the cells of positive probability lie in `□_{m-2}` (`gnhier_dens`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- A probability mass function charges almost every point of its law. -/
private theorem ae_pmf_ne_zero {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (π : PMF α) : ∀ᵐ q ∂π.toMeasure, π q ≠ 0 := by
  rw [ae_iff]
  have hs : MeasurableSet {q | ¬ π q ≠ 0} := (Set.to_countable _).measurableSet
  rw [PMF.toMeasure_apply_eq_zero_iff _ hs, Set.disjoint_left]
  exact fun q hq hq' ↦ hq' ((PMF.mem_support_iff _ _).1 hq)

theorem tendsto_cells_hierarchical_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (Kb : ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (S N).outer (Mγ N))
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height 0 (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N)) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    let X : ℕ → (Fin V → Fin d → ℤ) × (ℤ → ShellField d) → Fin V → Mat d × Mat d :=
      fun N p v ↦
        (inviscidCellMatrix (S N).outer (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v) p.2,
          ((volume (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v))).toReal)⁻¹ •
            Mγ N p.2 (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)))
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
      (∀ᶠ N in atTop, AEMeasurable (X N) ((π N).toMeasure.prod (M N).P.toMeasure)) ∧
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
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂(π N).toMeasure) atTop (𝓝 0)) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ → ℤ, ∀ N v, nb N ≤ (S N).scale v :=
    ⟨fun N ↦ Finset.univ.inf' ⟨(S N).root, Finset.mem_univ _⟩ (S N).scale,
      fun N v ↦ Finset.inf'_le _ (Finset.mem_univ v)⟩
  classical
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦ Finset.univ.biUnion fun v : Fin V ↦
    (finite_cellIndex d ((S N).scale v) ((S N).outer - 2)).toFinset.image fun y ↦ ((S N).scale v, y)
  have hmemC : ∀ N v y, y ∈ cellIndex d ((S N).scale v) ((S N).outer - 2) →
      ((S N).scale v, y) ∈ C N := fun N v y hy ↦
    Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩⟩
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 ((S N).outer) := fun N s hs ↦ by
    obtain ⟨v, -, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact (gncells_cube_sub ((S N).scale_le v) (by simpa using hy)).trans
      (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M (fun N ↦ (S N).outer) nb Mγ C
    hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (nb N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hϱ : ∀ N v, molecularRatio (Mν N).nu (γ N) cstar ((S N).scale v + 2) ≤ R := fun N v ↦
    (zcells_molecularRatio_mono (hγ N) hcstar.1 (hnb N v)).trans (hR N)
  have hlim' : ∀ v, Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)) := fun v ↦
    zcells_tendsto_of_close (hlim v) (hν.mono fun N hN ↦ hN.2.1 _ (hnb N v) ((S N).scale_le v))
  have key := tendsto_cells_hierarchical d hd cstar hcstar V R Kb γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) S hroot hpar hrule hbuf hϱ lam
    hlim' π hπ
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  intro lam₂ X
  refine ⟨key.1, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T hT1 hT2 Ω₁ _ P₁ _ Ξ hΞ Y
  obtain ⟨hae, h2, h3, h4⟩ := key.2 Ω₀ P₀ G₀ hG₀ T hT1 hT2 Ω₁ P₁ Ξ hΞ
  have hcell : ∀ N q, π N q ≠ 0 → ∀ v,
      q v ∈ cellIndex d ((S N).scale v) ((S N).outer - 2) := fun N q hq v ↦ by
    rw [← gndesc_cellIndex_eq ((S N).scale_le v)]
    exact ((S N).gnhier_dens (hπ N) le_rfl hq).1 v
  have hmeas : ∀ᶠ N in atTop, AEMeasurable (X N) ((π N).toMeasure.prod (M N).P.toMeasure) := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN
    refine gnhier_aemeasurable_countable (π N).toMeasure (M N).P.toMeasure
      (fun q ω ↦ X N (q, ω)) fun q hq ↦ ?_
    have hq' : π N q ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton _ q (measurableSet_singleton q)] at hq
    refine aemeasurable_pi_iff.2 fun v ↦ ?_
    exact (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (S N).outer ((S N).scale v) (q v)
      ((gncells_cube_sub ((S N).scale_le v) (hcell N q hq' v)).trans
        (gnsplit_cube_mono (by omega)))).prodMk
      ((hE.2.1 (cube (latticePt ((S N).scale v) (q v)) ((S N).scale v))
        (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (latticePt ((S N).scale v) (q v)) ((S N).scale v))).toReal)⁻¹).aemeasurable
  have hpt : ∀ N, ∀ᵐ p ∂(π N).toMeasure.prod (M N).P.toMeasure, ‖(fun v ↦
      (cubeMatrix (ν N).2 (S N).outer 0
        (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2,
        energyTensor (Mν N) (S N).outer
          (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2)) - X N p‖ ≤
      zcomp_delta (M N) (S N).outer (Mγ N) (C N) (ν N) p.2 := fun N ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pmf_ne_zero (π N))] with p hp
    exact zcells_norm_le_delta (M N) (S N).outer (Mγ N) (C N) (ν N) p.2 (S N).scale p.1
      fun v ↦ hmemC N v _ (hcell N p.1 hp v)
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (zcomp_delta (M N) (S N).outer (Mγ N) (C N) (ν N)) (ENNReal.ofReal q)
        (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hclose := fun q (hq : 1 ≤ q) ↦ zcells_tendsto_lintegral (fun N ↦ (π N).toMeasure)
    (fun N ↦ (M N).P.toMeasure) (fun N p v ↦ (cubeMatrix (ν N).2 (S N).outer 0
      (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2,
      energyTensor (Mν N) (S N).outer
        (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2)) X
    (fun N ↦ zcomp_delta (M N) (S N).outer (Mγ N) (C N) (ν N)) (hν.mono fun N hN ↦ hN.2.2.1)
    (Eventually.of_forall hpt) hnorm hq
  obtain ⟨c2, c3, c4⟩ := zcells_clauses (fun N ↦ (π N).toMeasure) (fun N ↦ (M N).P.toMeasure)
    (fun N p v ↦ (cubeMatrix (ν N).2 (S N).outer 0
      (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2,
      energyTensor (Mν N) (S N).outer
        (cube (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v)) p.2)) X
    (Eventually.of_forall hae) hmeas hclose P₁ Y h2 h3 h4
  exact ⟨hmeas, c2, c3, c4⟩

end

end IntermittentField.Provider
