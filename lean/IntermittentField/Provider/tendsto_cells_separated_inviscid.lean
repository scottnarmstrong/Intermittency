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
import IntermittentField.Corollaries.Separated.Law
import IntermittentField.Frozen.SamplingTree_exists_isSamplingLaw
import IntermittentField.Genealogy.Hierarchical.Ref
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Frozen.tendsto_cells_separated

/-! # Proof of `IntermittentField.tendsto_cells_separated_inviscid`

Corollary 3.7(c) at `ν = 0` from `ν > 0` (`sections/09-zero.tex:4-6`). The average `E N g ω` over the pairs is the
integral against the probability measure `sepBeta` (`sepBeta_integral`), whose atoms are the triples `(p, c₁, c₂)`
with `c ∈ Pairs N p`; the cells of an atom lie in `□_{m-2}` since `sepBeta ≤ 25 ×` the sampling law of `sepST`
(`gnhier_dens`). The comparison sequence and the transfer `zcor_transfer` are as for
`tendsto_cell_uniform_inviscid`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction
open AnomalousScaling IntermittentField.Corollaries.Separated

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_cells_separated_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) →
        (Mat d × Mat d) × (Mat d × Mat d) :=
      fun N c ω ↦
        ((inviscidCellMatrix (m N) (latticePt (n₂ N) c.1) (n₂ N) ω,
            ((volume (cube (latticePt (n₂ N) c.1) (n₂ N))).toReal)⁻¹ •
              Mγ N ω (cube (latticePt (n₂ N) c.1) (n₂ N))),
          (inviscidCellMatrix (m N) (latticePt (n₂ N) c.2) (n₂ N) ω,
            ((volume (cube (latticePt (n₂ N) c.2) (n₂ N))).toReal)⁻¹ •
              Mγ N ω (cube (latticePt (n₂ N) c.2) (n₂ N))))
    let E : ℕ → ((Mat d × Mat d) × (Mat d × Mat d) → ℝ) → (ℤ → ShellField d) → ℝ := fun N g ω ↦
      cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, g (X N c ω)) / Nat.card (Pairs N p)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
        ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
          (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
      (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
        AEMeasurable (X N c) (M N).P.toMeasure) ∧
      (∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X N c ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) :=
  by
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  have hn₂ : ∀ N, n₂ N ≤ m N - 2 := fun N ↦ (hn N).1.le.trans (hn N).2
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (n₂ N) (m N - 2)).toFinset.image fun z ↦ (n₂ N, z)
  have hmemC : ∀ N z, z ∈ cellIndex d (n₂ N) (m N - 2) → (n₂ N, z) ∈ C N := fun N z hz ↦
    Finset.mem_image.2 ⟨z, by simpa using hz, rfl⟩
  have hsub : ∀ N z, z ∈ cellIndex d (n₂ N) (m N - 2) →
      cube (latticePt (n₂ N) z) (n₂ N) ⊆ cube 0 (m N) := fun N z hz ↦
    (gncells_cube_sub (hn₂ N) hz).trans (gnsplit_cube_mono (by omega))
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    exact hsub N z (by simpa using hz)
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n₂ Mγ C hγ hγ0
    hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n₂ N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim₁' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁) :=
    zcells_tendsto_of_close hlim₁ (hν.mono fun N hN ↦ hN.2.1 _ (hn N).1.le (hn N).2)
  have hlim₂' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂) :=
    zcells_tendsto_of_close hlim₂ (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn₂ N))
  have key := IntermittentField.tendsto_cells_separated d hd cstar hcstar R α hα γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n₁ n₂ hn hR lam₁ lam₂ hlam
    hlim₁' hlim₂'
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  intro Pairs X E Ω₀ _ P₀ _ G₀ hG₀ Ω₁ _ P₁ _ Xl hind h0 h1 h2 Y
  obtain ⟨hae, h2', h3⟩ := key Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind h0 h1 h2
  let β : ℕ → Measure (Fin 3 → Fin d → ℤ) := fun N ↦ sepBeta d (hn N).1.le (hn N).2 α
  have hat : ∀ N q, β N {q} ≠ 0 ↔ q 0 ∈ cellIndex d (n₁ N) (m N - 2) ∧
      (q 1, q 2) ∈ Pairs N (q 0) := fun N q ↦ by
    simp only [β]
    rw [sepBeta_singleton (hn N).1 (hn N).2 q]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))⟩
    · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h').elim⟩
  choose π hπ using fun N ↦
    SamplingTree.exists_isSamplingLaw (sepST d (m N) (n₁ N) (n₂ N) (hn N))
  have hcell : ∀ N q, β N {q} ≠ 0 → q 1 ∈ cellIndex d (n₂ N) (m N - 2) ∧
      q 2 ∈ cellIndex d (n₂ N) (m N - 2) := fun N q hq ↦ by
    have hπq : π N q ≠ 0 := by
      intro h0
      refine hq (le_antisymm ?_ zero_le)
      have := Measure.le_iff'.1 (sepBeta_le (hn N) hα.2 (hπ N)) {q}
      rwa [Measure.smul_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), h0,
        smul_zero] at this
    have hd := (sepST d (m N) (n₁ N) (n₂ N) (hn N)).gnhier_dens (hπ N) le_rfl hπq
    rw [← gndesc_cellIndex_eq (hn₂ N)]
    exact ⟨hd.1 1, hd.1 2⟩
  have hfin : ∀ N, {q | β N {q} ≠ 0}.Finite := fun N ↦ by
    refine (((finite_cellIndex d (n₁ N) (m N - 2)).prod ((finite_cellIndex d (n₂ N) (m N - 2)).prod
      (finite_cellIndex d (n₂ N) (m N - 2)))).image fun t ↦
        (![t.1, t.2.1, t.2.2] : Fin 3 → Fin d → ℤ)).subset fun q hq ↦ ?_
    exact ⟨(q 0, q 1, q 2), ⟨((hat N q).1 hq).1, (hcell N q hq).1, (hcell N q hq).2⟩, by
      ext i; fin_cases i <;> rfl⟩
  have hqc : ∀ N p c, p ∈ cellIndex d (n₁ N) (m N - 2) → c ∈ Pairs N p →
      β N {sepQ p c} ≠ 0 := fun N p c hp hc ↦ (hat N _).2 ⟨hp, hc⟩
  let Zv : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) →
      (Mat d × Mat d) × (Mat d × Mat d) := fun N c ω ↦
    ((cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.1) (n₂ N)) ω,
        energyTensor (Mν N) (m N) (cube (latticePt (n₂ N) c.1) (n₂ N)) ω),
      (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.2) (n₂ N)) ω,
        energyTensor (Mν N) (m N) (cube (latticePt (n₂ N) c.2) (n₂ N)) ω))
  have hmeas : ∀ᶠ N in atTop, ∀ q, β N {q} ≠ 0 →
      AEMeasurable (X N (q 1, q 2)) (M N).P.toMeasure := by
    filter_upwards [hMγ, hγ0.eventually (Iic_mem_nhds hγ₃)] with N hE hγN q hq
    have hc := fun (z : Fin d → ℤ) (hz : z ∈ cellIndex d (n₂ N) (m N - 2)) ↦
      (H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n₂ N) z (hsub N z hz)).prodMk
        ((hE.2.1 (cube (latticePt (n₂ N) z) (n₂ N))
          (AnomalousScaling.measurableSet_cube _ _)).const_smul
          ((volume (cube (latticePt (n₂ N) z) (n₂ N))).toReal)⁻¹).aemeasurable
    exact (hc _ (hcell N q hq).1).prodMk (hc _ (hcell N q hq).2)
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)) (ENNReal.ofReal q)
        (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hEβ : ∀ N (h : (Fin d → ℤ) × (Fin d → ℤ) → ℝ),
      ∫ q, h (q 1, q 2) ∂β N = cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, h c) / Nat.card (Pairs N p) := fun N h ↦
    sepBeta_integral (hn N).1 (hn N).2 hα.2 h
  have hβp : ∀ N, IsProbabilityMeasure (β N) := fun N ↦ sepBeta_isProb (hn N).1 (hn N).2 hα.2
  have hβp : ∀ N, IsProbabilityMeasure (β N) := fun N ↦ sepBeta_isProb (hn N).1 (hn N).2 hα.2
  have hEβ : ∀ N (h : (Fin d → ℤ) × (Fin d → ℤ) → ℝ),
      ∫ q, h (q 1, q 2) ∂β N = cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, h c) / Nat.card (Pairs N p) := fun N h ↦
    sepBeta_integral (hn N).1 (hn N).2 hα.2 h
  have hZ : ∀ N q, β N {q} ≠ 0 → AEMeasurable (fun ω ↦ Zv N (q 1, q 2) ω) (M N).P.toMeasure :=
    fun N q hq ↦ by
      obtain ⟨h1, h2⟩ := (hat N q).1 hq
      exact hae N _ h1 _ h2
  have hδ : ∀ N q, β N {q} ≠ 0 → ∀ᵐ ω ∂(M N).P.toMeasure, ‖Zv N (q 1, q 2) ω - X N (q 1, q 2) ω‖ ≤
      zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) ω := fun N q hq ↦ ae_of_all _ fun ω ↦
      (Prod.norm_def _).trans_le (max_le
        ((zcells_norm_pair_le _ _).trans (zcomp_err_le_delta (M N) (m N) (Mγ N) (C N)
          (hmemC N _ (hcell N q hq).1) (ν N) ω))
        ((zcells_norm_pair_le _ _).trans (zcomp_err_le_delta (M N) (m N) (Mγ N) (C N)
          (hmemC N _ (hcell N q hq).2) (ν N) ω)))
  have h2c : ∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, ∫ q, g (Zv N (q 1, q 2) ω) ∂β N ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ ω, g (Y ω) ∂P₁)) := fun g ↦
    (h2' g).congr fun N ↦ integral_congr_ae (ae_of_all _ fun ω ↦
      (hEβ N fun c ↦ g (Zv N c ω)).symm)
  have h3c : ∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
      (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, ∀ q, β N {q} ≠ 0 →
        Integrable (fun ω ↦ g (Zv N (q 1, q 2) ω)) (M N).P.toMeasure) ∧
      Integrable (fun ω ↦ g (Y ω)) P₁ ∧
      Tendsto (fun N ↦ ∫ ω, ∫ q, g (Zv N (q 1, q 2) ω) ∂β N ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ ω, g (Y ω) ∂P₁)) := fun g hg hgr ↦ by
    obtain ⟨h31, h32, h33⟩ := h3 g hg hgr
    refine ⟨h31.mono fun N h q hq ↦ ?_, h32, h33.congr fun N ↦ integral_congr_ae
      (ae_of_all _ fun ω ↦ (hEβ N fun c ↦ g (Zv N c ω)).symm)⟩
    obtain ⟨h1, h2⟩ := (hat N q).1 hq
    exact h _ h1 _ h2
  obtain ⟨c2, c3⟩ := zcor_transfer β hfin (fun N ↦ (M N).P.toMeasure)
    (fun N q ω ↦ Zv N (q 1, q 2) ω) (fun N q ω ↦ X N (q 1, q 2) ω)
    (Eventually.of_forall hZ) hmeas (fun N ω ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) ω)
    (hν.mono fun N hN ↦ hN.2.2.1) (Eventually.of_forall hδ) hnorm P₁ Y h2c h3c
  have hat2 : ∀ N (F : (Fin d → ℤ) × (Fin d → ℤ) → Prop), (∀ q, β N {q} ≠ 0 → F (q 1, q 2)) →
      ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p, F c := fun N F h p hp c hc ↦
    h (sepQ p c) (hqc N p c hp hc)
  refine ⟨hmeas.mono fun N h ↦ hat2 N (fun c ↦ AEMeasurable (X N c) (M N).P.toMeasure) h, fun g ↦
    (c2 g).congr fun N ↦ integral_congr_ae (ae_of_all _ fun ω ↦ hEβ N fun c ↦ g (X N c ω)),
    fun g hg hgr ↦ ?_⟩
  obtain ⟨ci, ci1, ct⟩ := c3 g hg hgr
  exact ⟨ci.mono fun N h ↦ hat2 N (fun c ↦ Integrable (fun ω ↦ g (X N c ω)) (M N).P.toMeasure) h, ci1,
    ct.congr fun N ↦ integral_congr_ae (ae_of_all _ fun ω ↦ hEβ N fun c ↦ g (X N c ω))⟩

end

end IntermittentField.Provider
