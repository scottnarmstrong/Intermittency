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
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.pairScale
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Hierarchical.Cmp
import IntermittentField.Genealogy.Descent.Point
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-! # Proof of `IntermittentField.tendsto_cells_translated_inviscid`

Theorem 3.6(a) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:3-6`). `tendsto_cells_translated` is applied to the
models `{M N with nu := ν_N}` of the comparison sequence `zcells_sequence` (`R` bounding the molecular ratios, the
same `λ`'s: the heights at the pair scales are within `1/(2N)`); its three clauses transfer by `zcells_clauses`
since the tuples are `L^q`-close (`zcells_norm_le_delta`, `zcells_tendsto_lintegral`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_cells_translated_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height 0 (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → Vec d × (ℤ → ShellField d) → Fin k → Mat d × Mat d := fun N p i ↦
      (inviscidCellMatrix (m N) (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i) p.2,
        ((volume (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i))).toReal)⁻¹ •
          Mγ N p.2 (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)))
    MatrixChaos.IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
          Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((μ N).prod (M N).P.toMeasure)) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (M N).P.toMeasure)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω)) ∂(M N).P.toMeasure -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ → ℤ, ∀ N i, nb N ≤ n N i :=
    ⟨fun N ↦ Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (n N),
      fun N i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  classical
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦ Finset.univ.biUnion fun i : Fin k ↦
    (finite_cellIndex d (n N i) (m N - 2)).toFinset.image fun y ↦ (n N i, y)
  have hmemC : ∀ N i y, y ∈ cellIndex d (n N i) (m N - 2) → (n N i, y) ∈ C N := fun N i y hy ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩⟩
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨i, -, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact (gncells_cube_sub (hn N i) (by simpa using hy)).trans (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m nb Mγ C hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (nb N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hϱ : ∀ N i, molecularRatio (Mν N).nu (γ N) cstar (n N i + 2) ≤ R := fun N i ↦
    (zcells_molecularRatio_mono (hγ N) hcstar.1 (hnb N i)).trans (hR N)
  have hps : ∀ N i j, nb N ≤ pairScale (m N) (r N i) (r N j) (n N i) (n N j) ∧
      pairScale (m N) (r N i) (r N j) (n N i) (n N j) ≤ m N - 2 := fun N i j ↦
    ⟨(hnb N i).trans (gnhier_le_pairScale (hn N i) (le_max_of_le_left (le_max_left _ _))),
      min_le_left _ _⟩
  have hlim' : ∀ i j, Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)) := fun i j ↦
    zcells_tendsto_of_close (hlim i j) (hν.mono fun N hN ↦ hN.2.1 _ (hps N i j).1 (hps N i j).2)
  have key := tendsto_cells_translated d hd cstar hcstar k hk K R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn hϱ μ hμ hdens r hr0 hr
    lam hlim'
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  intro X
  refine ⟨key.1, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T hT1 hT2 Ω₁ _ P₁ _ Ξ hΞ Y
  obtain ⟨hae, h2, h3, h4⟩ := key.2 Ω₀ P₀ G₀ hG₀ T hT1 hT2 Ω₁ P₁ Ξ hΞ
  have hmeas : ∀ᶠ N in atTop, AEMeasurable (X N) ((μ N).prod (M N).P.toMeasure) := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    refine gncells_aemeasurable_cell (μ := μ N) (M N) (hn N i) (r N i) (hr N i)
      (G := fun y ω ↦ (inviscidCellMatrix (m N) (latticePt (n N i) y) (n N i) ω,
        ((volume (cube (latticePt (n N i) y) (n N i))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N i) y) (n N i)))) fun y hy ↦ ?_
    exact (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n N i) y
      (gncells_cube_sub (by linarith [hn N i]) hy)).prodMk
      ((hE.2.1 (cube (latticePt (n N i) y) (n N i)) (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (latticePt (n N i) y) (n N i))).toReal)⁻¹).aemeasurable
  have hpt : ∀ N, ∀ᵐ p ∂(μ N).prod (M N).P.toMeasure, ‖(fun i ↦
      (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i))
        p.2, energyTensor (Mν N) (m N)
        (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2)) - X N p‖ ≤
      zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) p.2 := fun N ↦ by
    have hall : ∀ᵐ p ∂(μ N).prod (M N).P.toMeasure, ∀ i, p.1 + r N i ∈ cube 0 (m N - 2) :=
      ae_all_iff.2 fun i ↦ Measure.quasiMeasurePreserving_fst.ae (hr N i)
    filter_upwards [hall] with p hp
    exact zcells_norm_le_delta (M N) (m N) (Mγ N) (C N) (ν N) p.2 (n N)
      (fun i ↦ cellOf (n N i) (p.1 + r N i))
      fun i ↦ hmemC N i _ (gndesc_cellOf_mem (hn N i) (hp i))
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (ENNReal.ofReal q)
        (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hclose := fun q (hq : 1 ≤ q) ↦ zcells_tendsto_lintegral (fun N ↦ μ N)
    (fun N ↦ (M N).P.toMeasure) (fun N p i ↦ (cubeMatrix (ν N).2 (m N) 0
      (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2, energyTensor (Mν N) (m N)
        (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2)) X
    (fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (hν.mono fun N hN ↦ hN.2.2.1)
    (Eventually.of_forall hpt) hnorm hq
  obtain ⟨c2, c3, c4⟩ := zcells_clauses (fun N ↦ μ N) (fun N ↦ (M N).P.toMeasure)
    (fun N p i ↦ (cubeMatrix (ν N).2 (m N) 0
      (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2, energyTensor (Mν N) (m N)
        (cube (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i)) p.2)) X
    (Eventually.of_forall hae) hmeas hclose P₁ Y h2 h3 h4
  exact ⟨hmeas, c2, c3, c4⟩

end

end IntermittentField.Provider
