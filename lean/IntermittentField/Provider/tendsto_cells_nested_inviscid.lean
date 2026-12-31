module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import AnomalousScaling.SecondOrder.Crude.Chain
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Zero.Corollaries.Diff
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Corollaries.Nested.Cells
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.tendsto_cells_nested

/-! # Proof of `IntermittentField.tendsto_cells_nested_inviscid`

Corollary 3.7(b) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:4-6`). `tendsto_cells_nested` is applied to the
comparison sequence `{M N with nu := ν_N}`; the cell of scale `n_j` containing the cell `y` of the finest scale is
`cellOf (n_j) (latticePt n_r y)` (`latticePt_soCentre_cellOf`), a cell of `□_{m-2}`; the three limit clauses
transfer by `zcor_transfer_cellAvg`, and the clause for differences by `zcor_tendsto_cellAvg_pow` since
`‖B_i⁰ - B_j⁰‖ ≤ ‖B_i^ν - B_j^ν‖ + 2 δ(ν)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_cells_nested_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j))) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin r → Mat d × Mat d := fun N y ω j ↦
      (inviscidCellMatrix (m N) (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j) ω,
        ((volume (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j))).toReal)⁻¹ •
            Mγ N ω (cube (latticePt (n N ⟨r - 1, by omega⟩)
          (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)))
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin r → Ω₁ → Mat d), iIndepFun Xl P₁ →
      (∀ j : Fin r, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀
        (lam j - if (j : ℕ) = 0 then 0 else lam ⟨j - 1, by omega⟩).toNNReal) P₁ P₀) →
      let Y : Ω₁ → Fin r → Mat d × Mat d := fun ω j ↦
        ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
          Real.exp (-lam j) •
            ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
              (((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
      (∀ g : (Fin r → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N ⟨r - 1, by omega⟩)
          (m N - 2)) fun y ↦ Book.Ch02.matrixOperatorNorm ((X N y ω i).1 - (X N y ω j).1) ^ p)
          ∂(M N).P.toMeasure) atTop (𝓝 0)) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  have hnr : ∀ N j, n N ⟨r - 1, by omega⟩ ≤ n N j := fun N j ↦
    hanti N (Fin.le_def.2 (by simp; omega))
  have hn' : ∀ N j, n N j ≤ m N - 2 := fun N j ↦ (hanti N (Fin.le_def.2 (by simp))).trans (hn N)
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦ Finset.univ.biUnion fun j : Fin r ↦
    (finite_cellIndex d (n N j) (m N - 2)).toFinset.image fun z ↦ (n N j, z)
  have hmemC : ∀ N j z, z ∈ cellIndex d (n N j) (m N - 2) → (n N j, z) ∈ C N := fun N j z hz ↦
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨z, by simpa using hz, rfl⟩⟩
  have hsub : ∀ N j z, z ∈ cellIndex d (n N j) (m N - 2) →
      cube (latticePt (n N j) z) (n N j) ⊆ cube 0 (m N) := fun N j z hz ↦
    (gncells_cube_sub (hn' N j) hz).trans (gnsplit_cube_mono (by omega))
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    exact hsub N j z (by simpa using hz)
  -- the cell of scale `n_j` containing the cell `y` of the finest scale
  have hw : ∀ N j y, y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2) →
      cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y) ∈ cellIndex d (n N j) (m N - 2) ∧
      latticePt (n N ⟨r - 1, by omega⟩) (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y) =
        latticePt (n N j) (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y)) := fun N j y hy ↦
    ⟨gndesc_cellOf_mem (hn' N j) (Dimension.latticePt_mem_cube_zero hy),
      Corollaries.Nested.latticePt_soCentre_cellOf (hnr N j) (gnsplit_cellOf_latticePt _ y)⟩
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m
    (fun N ↦ n N ⟨r - 1, by omega⟩) Mγ C hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound
    (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N ⟨r - 1, by omega⟩ + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim' : ∀ j, Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N j)) atTop
      (𝓝 (lam j)) := fun j ↦
    zcells_tendsto_of_close (hlim j) (hν.mono fun N hN ↦ hN.2.1 _ (hnr N j) (hn' N j))
  have key := IntermittentField.tendsto_cells_nested d hd cstar hcstar r hr R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hanti hn hR lam hlam hlim'
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  intro X Ω₀ _ P₀ _ G₀ hG₀ Ω₁ _ P₁ _ Xl hind hlaw Y
  obtain ⟨hae, h2, h3, h4⟩ := key Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind hlaw
  let Z : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin r → Mat d × Mat d := fun N y ω j ↦
    (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N ⟨r - 1, by omega⟩)
        (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω,
      energyTensor (Mν N) (m N) (cube (latticePt (n N ⟨r - 1, by omega⟩)
        (SecondOrder.soCentre (n N ⟨r - 1, by omega⟩) (n N j + 2) y)) (n N j)) ω)
  have hXe : ∀ N y j ω, y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2) →
      X N y ω j = (inviscidCellMatrix (m N) (latticePt (n N j)
          (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y))) (n N j) ω,
        ((volume (cube (latticePt (n N j) (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y)))
          (n N j))).toReal)⁻¹ • Mγ N ω (cube (latticePt (n N j)
          (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y))) (n N j))) :=
    fun N y j ω hy ↦ by simp only [X]; rw [(hw N j y hy).2]
  have hcell : ∀ N y j ω, y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2) →
      Book.Ch02.matrixOperatorNorm ((Z N y ω j).1 - (X N y ω j).1) +
        Book.Ch02.matrixOperatorNorm ((Z N y ω j).2 - (X N y ω j).2) ≤
        zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) ω := fun N y j ω hy ↦ by
    rw [hXe N y j ω hy]
    simp only [Z]
    rw [(hw N j y hy).2]
    exact zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N j _ (hw N j y hy).1) (ν N) ω
  have hmeas : ∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2),
      AEMeasurable (X N y) (M N).P.toMeasure := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN y hy
    refine aemeasurable_pi_iff.2 fun j ↦ ?_
    have h := (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n N j) _
      (hsub N j _ (hw N j y hy).1)).prodMk
      ((hE.2.1 (cube (latticePt (n N j) (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y)))
        (n N j)) (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (latticePt (n N j) (cellOf (n N j) (latticePt (n N ⟨r - 1, by omega⟩) y)))
          (n N j))).toReal)⁻¹).aemeasurable
    exact h.congr (Eventually.of_forall fun ω ↦ (hXe N y j ω hy).symm)
  have hZm : ∀ N, ∀ y ∈ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2),
      AEMeasurable (Z N y) (M N).P.toMeasure := fun N y hy ↦ hae N y hy
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (ENNReal.ofReal q)
        (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hI : ∀ N, (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2)).Finite := fun N ↦
    finite_cellIndex d _ _
  have hne : ∀ N, (cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2)).Nonempty := fun N ↦
    zcor_cellIndex_nonempty (hn' N _)
  obtain ⟨c2, c3⟩ := zcor_transfer_cellAvg (fun N ↦ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2))
    hI hne (fun N ↦ (M N).P.toMeasure) Z X (Eventually.of_forall hZm) hmeas
    (fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (hν.mono fun N hN ↦ hN.2.2.1)
    (Eventually.of_forall fun N y hy ↦ ae_of_all _ fun ω ↦
      (pi_norm_le_iff_of_nonneg (zcomp_delta_nonneg _ _ _ _ _ _)).2 fun j ↦
        (zcells_norm_pair_le _ _).trans (hcell N y j ω hy))
    hnorm P₁ Y h2 fun g hg hgr ↦ by
      obtain ⟨h31, h32, h33⟩ := h3 g hg hgr
      exact ⟨h31.mono fun N h y hy ↦ h y hy, h32, h33⟩
  refine ⟨hmeas, c2, c3, fun i j hij p hp ↦ ?_⟩
  refine zcor_tendsto_cellAvg_pow (fun N ↦ cellIndex d (n N ⟨r - 1, by omega⟩) (m N - 2)) hI hne
    (fun N ↦ (M N).P.toMeasure)
    (fun N y ω ↦ Book.Ch02.matrixOperatorNorm ((Z N y ω i).1 - (Z N y ω j).1))
    (fun N y ω ↦ Book.Ch02.matrixOperatorNorm ((X N y ω i).1 - (X N y ω j).1))
    (fun _ _ _ ↦ Book.Ch02.matrixOperatorNorm_nonneg _)
    (fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N))
    (fun N ω ↦ zcomp_delta_nonneg _ _ _ _ _ _) (hν.mono fun N hN ↦ hN.2.2.1) hnorm
    (Eventually.of_forall fun N y hy ↦ ae_of_all _ fun ω ↦ ?_)
    (fun _ _ _ ↦ Book.Ch02.matrixOperatorNorm_nonneg _) hp (h4 i j hij p hp)
  have := zcor_opnorm_diff_le (Z N y ω i).1 (Z N y ω j).1 (X N y ω i).1 (X N y ω j).1
  linarith [hcell N y i ω hy, hcell N y j ω hy, Book.Ch02.matrixOperatorNorm_nonneg ((Z N y ω i).2 - (X N y ω i).2),
    Book.Ch02.matrixOperatorNorm_nonneg ((Z N y ω j).2 - (X N y ω j).2)]

end

end IntermittentField.Provider
