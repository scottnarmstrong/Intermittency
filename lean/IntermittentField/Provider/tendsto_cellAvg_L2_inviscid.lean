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
import IntermittentField.Zero.LLN.Transfer
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Zero.Cells.Close
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.tendsto_cellAvg_L2

/-! # Proof of `IntermittentField.tendsto_cellAvg_L2_inviscid`

Corollary 3.12(a) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:6`, "with those given the shells, which for one
uniform cell are the averages in (e.lln.limit)"). `tendsto_cellAvg_L2` is applied to the comparison sequence of
viscosities (`zcells_sequence`), for `g` and for `‖·‖^r`; the second gives the moment bounds of the viscous array on
the mixture of the cells and the shells (`zlln_moment_bound`), the comparison sequence the `L^q`-closeness of the
viscous and the inviscid arrays (`zlln_close_of_delta`), and `zlln_tendsto_eLpNorm` transfers the `L²` convergence
of the cell averages.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_cellAvg_L2_inviscid (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      Integrable (fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
        ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω))) P₀ ∧
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
          g (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω,
            ((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N)))) -
          ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
            ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
              MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀) 2 (M N).P.toMeasure)
        atTop (𝓝 0) := by
  have hNZ : NeZero d := ⟨by omega⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ g hg hgr
  classical
  let T : ℕ → Finset (Fin d → ℤ) := fun N ↦ (finite_cellIndex d (n N) (m N - 2)).toFinset
  have hT : ∀ N, (T N).Nonempty := fun N ↦ Finset.card_pos.1 (by
    have := Corollaries.LLN.card_toFinset_cellIndex (d := d) (hn N)
    exact_mod_cast this.symm ▸ (by positivity : (0 : ℝ) < 3 ^ (d * (m N - 2 - n N).toNat)))
  have hmemT : ∀ N y, y ∈ T N ↔ y ∈ cellIndex d (n N) (m N - 2) := fun N y ↦
    Set.Finite.mem_toFinset _
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦ (T N).image fun y ↦ (n N, y)
  have hsubT : ∀ N, ∀ y ∈ T N, cube (latticePt (n N) y) (n N) ⊆ cube 0 (m N) := fun N y hy ↦
    (gncells_cube_sub (hn N) ((hmemT N y).1 hy)).trans (gnsplit_cube_mono (by omega))
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact hsubT N y hy
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar
    hcstar γ M m n Mγ C hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) :=
    zcells_tendsto_of_close hlim (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn N))
  have hX' := IntermittentField.tendsto_cellAvg_L2 d hd cstar hcstar R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn hR lam hlam hlim'
    Ω₀ P₀ G₀ hG₀
  -- the viscous and the inviscid arrays on `cells × shells`
  let Z : ∀ _ : ℕ, (Fin d → ℤ) × (ℤ → ShellField d) → Mat d × Mat d := fun N p ↦
    (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) p.1) (n N)) p.2,
      energyTensor (Mν N) (m N) (cube (latticePt (n N) p.1) (n N)) p.2)
  let Z₀ : ∀ _ : ℕ, (Fin d → ℤ) × (ℤ → ShellField d) → Mat d × Mat d := fun N p ↦
    (inviscidCellMatrix (m N) (latticePt (n N) p.1) (n N) p.2,
      ((volume (cube (latticePt (n N) p.1) (n N))).toReal)⁻¹ • Mγ N p.2 (cube (latticePt (n N) p.1) (n N)))
  have key : ∀ (F : (Fin d → ℤ) × (ℤ → ShellField d) → ℝ) (N : ℕ) (ω : ℤ → ShellField d),
      cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ F (y, ω)) = (∑ y ∈ T N, F (y, ω)) / (T N).card :=
    fun F N ω ↦ Corollaries.LLN.cellAvg_eq_sum (finite_cellIndex d (n N) (m N - 2))
      (fun y ↦ F (y, ω))
  have hZ : ∀ N, ∀ y ∈ T N, AEMeasurable (fun ω ↦ Z N (y, ω)) (M N).P.toMeasure := fun N y hy ↦ by
    refine (gndesc_aemeasurable_cubeMatrix (Mν N) (m N) 0 (AnomalousScaling.measurableSet_cube _ _)
      (hsubT N y hy)).prodMk ?_
    refine aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦ ?_
    exact (gncells_measurable_energyTensor (Mν N) (m N) (n N) (latticePt (n N) y) (hsubT N y hy) a b).aemeasurable
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  have hZ₀ : ∀ᶠ N in atTop, ∀ y ∈ T N, AEMeasurable (fun ω ↦ Z₀ N (y, ω)) (M N).P.toMeasure := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN y hy
    exact (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n N) y (hsubT N y hy)).prodMk
      ((hE.2.1 (cube (latticePt (n N) y) (n N)) (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (latticePt (n N) y) (n N))).toReal)⁻¹).aemeasurable
  have hδ : ∀ N, ∀ y ∈ T N, ∀ ω, ‖Z N (y, ω) - Z₀ N (y, ω)‖ ≤
      zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) ω := fun N y hy ω ↦ by
    have := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (Finset.mem_image_of_mem
      (fun y ↦ (n N, y)) hy) (ν N) ω
    refine le_trans ?_ this
    exact zcells_norm_pair_le (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) y) (n N)) ω -
      inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) _
  have hclose := fun q (hq : 1 ≤ q) ↦ zlln_close_of_delta (fun N ↦ (M N).P.toMeasure) T hT Z Z₀
    (fun N ω ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) ω) (hν.mono fun N hN ↦ hN.2.2.1) hδ
    (fun q hq ↦ by
      filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
      exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)) hq
  -- the clause of `hX` as a statement on cell averages written as sums
  have hcv : ∀ (G : Mat d × Mat d → ℝ) (c : ℝ),
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
        G (cubeMatrix (Mν N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
          energyTensor (Mν N) (m N) (cube (latticePt (n N) y) (n N)) ω)) - c) 2 (M N).P.toMeasure)
        atTop (𝓝 0) →
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ (∑ y ∈ T N, G (Z N (y, ω))) / (T N).card - c) 2
        (M N).P.toMeasure) atTop (𝓝 0) := fun G c h ↦ h.congr fun N ↦ by
    congr 1; ext ω; exact congrArg (· - c) (key (fun p ↦ G (Z N p)) N ω)
  refine ⟨(hX' g hg hgr).1, ?_⟩
  have hmom : ∀ r : ℝ, 0 ≤ r → ∃ c : ℝ, Tendsto (fun N ↦ eLpNorm
      (fun ω ↦ (∑ y ∈ T N, ‖Z N (y, ω)‖ ^ r) / (T N).card - c) 2 (M N).P.toMeasure) atTop (𝓝 0) :=
    fun r hr ↦ ⟨_, hcv (fun x ↦ ‖x‖ ^ r) _ (hX' (fun x ↦ ‖x‖ ^ r)
      (continuous_norm.rpow_const fun _ ↦ Or.inr hr) ⟨1, r, fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; linarith⟩).2⟩
  have := zlln_tendsto_eLpNorm (fun N ↦ (M N).P.toMeasure) T hT Z Z₀ (Eventually.of_forall hZ) hZ₀
    hclose hmom hg hgr _ (hcv g _ (hX' g hg hgr).2)
  refine this.congr fun N ↦ ?_
  congr 1; ext ω; rw [← key (fun p ↦ g (Z₀ N p)) N ω]

end

end IntermittentField.Provider
