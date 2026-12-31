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
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Zero.Corollaries.Average
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.tendsto_cell_uniform

/-! # Proof of `IntermittentField.tendsto_cell_uniform_inviscid`

Corollary 3.7(a) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:4-6`). The comparison sequence `zcells_sequence`
gives `{M N with nu := ν_N}`, to which `tendsto_cell_uniform` is applied; the clauses transfer by
`zcor_transfer_cellAvg`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_cell_uniform_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    let X : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun N y ω ↦
      (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω,
        ((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N)))
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Y : Ω₀ → Mat d × Mat d := fun ω ↦
        (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
            MatrixChaos.brownianSL hG₀ lam.toNNReal ω))
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (X N y) (M N).P.toMeasure) ∧
      (∀ g : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) ∧
      (∀ g : Mat d × Mat d → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (n N) (m N - 2)).toFinset.image fun y ↦ (n N, y)
  have hmemC : ∀ N y, y ∈ cellIndex d (n N) (m N - 2) → (n N, y) ∈ C N := fun N y hy ↦
    Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩
  have hsub : ∀ N y, y ∈ cellIndex d (n N) (m N - 2) → cube (latticePt (n N) y) (n N) ⊆ cube 0 (m N) :=
    fun N y hy ↦ (gncells_cube_sub (hn N) hy).trans (gnsplit_cube_mono (by omega))
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact hsub N y (by simpa using hy)
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n Mγ C hγ hγ0
    hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) :=
    zcells_tendsto_of_close hlim (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn N))
  have key := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn hR
    lam hlam hlim'
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  intro X Ω₀ _ P₀ _ G₀ hG₀ Y
  obtain ⟨hae, h2, h3⟩ := key Ω₀ P₀ G₀ hG₀
  have hmeas : ∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2),
      AEMeasurable (X N y) (M N).P.toMeasure := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN y hy
    exact (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n N) y (hsub N y hy)).prodMk
      ((hE.2.1 (cube (latticePt (n N) y) (n N)) (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (latticePt (n N) y) (n N))).toReal)⁻¹).aemeasurable
  have hZ : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (fun ω ↦
      (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
        energyTensor (Mν N) (m N) (cube (latticePt (n N) y) (n N)) ω)) (M N).P.toMeasure :=
    fun N y hy ↦ hae N y hy
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (ENNReal.ofReal q)
        (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  obtain ⟨c2, c3⟩ := zcor_transfer_cellAvg (fun N ↦ cellIndex d (n N) (m N - 2))
    (fun N ↦ finite_cellIndex d (n N) (m N - 2)) (fun N ↦ zcor_cellIndex_nonempty (hn N))
    (fun N ↦ (M N).P.toMeasure)
    (fun N y ω ↦ (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
        energyTensor (Mν N) (m N) (cube (latticePt (n N) y) (n N)) ω)) X
    (Eventually.of_forall hZ) hmeas (fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N))
    (hν.mono fun N hN ↦ hN.2.2.1)
    (Eventually.of_forall fun N y hy ↦ ae_of_all _ fun ω ↦
      (zcells_norm_pair_le (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) y) (n N)) ω -
        inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) _).trans
        (zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N y hy) (ν N) ω))
    hnorm P₀ Y h2 fun g hg hgr ↦ by
      obtain ⟨h31, h32, h33⟩ := h3 g hg hgr
      exact ⟨h31.mono fun N h y hy ↦ h y hy, h32, h33⟩
  exact ⟨hmeas, c2, c3⟩

end

end IntermittentField.Provider
