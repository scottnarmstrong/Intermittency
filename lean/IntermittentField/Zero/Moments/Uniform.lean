module

public import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.tendsto_cell_uniform
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Zero.Moments.Slice
import IntermittentField.Zero.Transfer.CellAvg
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Hierarchical.Mom
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.SecondOrder.Slopes.Data

/-! # The cell-uniform theorem at `ν = 0` from `ν > 0` (09:4–6)

`zmom_cellUniform` shows from `tendsto_cell_uniform` (Corollary 3.7(a)) that the inviscid cell matrices `𝔹_Q^{(m,0)}`, `Q ∈ 𝒞_n(□_{m-2})`,
have the same limits as the viscous ones, for bounded continuous test functions and for continuous
functions of polynomial growth (cell averages, `Z ↦ ∫ cellAvg`).  The comparison viscosities `ν_N`
come from `zcells_sequence` (energy measures from `exists_isEnergyMeasure`);
`tendsto_cell_uniform` is applied to the models `{M N with nu := ν_N}`, and the
limits transfer along `L^q`-closeness on `uniformOn 𝒞_n(□_{m-2}) ⊗ ℙ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The operator norm dominates the elementwise norm. -/
theorem zmom_norm_le_opNorm [NeZero d] (A : Mat d) : ‖A‖ ≤ Book.Ch02.matrixOperatorNorm A :=
  (Matrix.norm_le_iff (Book.Ch02.matrixOperatorNorm_nonneg A)).2 fun i j ↦ by
    rw [Real.norm_eq_abs]; exact Book.Ch02.abs_entry_le_matrixOperatorNorm A i j

theorem zmom_cellUniform (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2),
        AEMeasurable (inviscidCellMatrix (m N) (latticePt (n N) y) (n N)) (M N).P.toMeasure) ∧
      (∀ g : Mat d →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω))
          ∂(M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀))) ∧
      (∀ g : Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable
          (fun ω ↦ g (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω)) (M N).P.toMeasure) ∧
        Integrable (fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω))
          ∂(M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀))) := by
  have hNZ : NeZero d := ⟨by omega⟩
  -- energy measures
  obtain ⟨γA, hγA, HX⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  classical
  have hex : ∀ N, ∃ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      γ N ≤ γA → IsEnergyMeasure (M N) (m N) μ := fun N ↦ by
    by_cases h : γ N ≤ γA
    · obtain ⟨μ, hμ⟩ := (HX (γ N) (hγ N) h (M N) (hM N) (hRot N)).1 (m N)
      exact ⟨μ, fun _ ↦ hμ⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Mγ hMγ using hex
  have hMγ' : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N) := by
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγA)] with N hN using hMγ N hN
  -- the finite sets of cells and the comparison sequence
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (n N) (m N - 2)).toFinset.image fun y ↦ (n N, y)
  have hmemC : ∀ N y, y ∈ cellIndex d (n N) (m N - 2) → (n N, y) ∈ C N := fun N y hy ↦
    Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact (gncells_cube_sub (hn N) (by simpa using hy)).trans (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n Mγ C hγ hγ0 hM hRot hMγ' hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) :=
    zcells_tendsto_of_close hlim (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn N))
  intro Ω₀ _ P₀ _ G₀ hG₀
  obtain ⟨hmeas, hbdd, hpoly⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn (fun N ↦ hR N) lam hlam
    hlim' Ω₀ P₀ G₀ hG₀
  -- the product form: `uniformOn 𝒞_n(□_{m-2}) ⊗ ℙ`
  let I : ℕ → Set (Fin d → ℤ) := fun N ↦ cellIndex d (n N) (m N - 2)
  have hI : ∀ N, (I N).Finite := fun N ↦ finite_cellIndex d _ _
  have hρ : ∀ N, IsProbabilityMeasure (uniformOn (I N)) := fun N ↦
    isProbabilityMeasure_uniformOn (hI N) ⟨0, SecondOrder.so_zero_mem_cellIndex _ _⟩
  have hat : ∀ N y, uniformOn (I N) {y} ≠ 0 ↔ y ∈ I N := fun N y ↦ zmom_atom_uniformOn (hI N)
  have hae : ∀ N, ∀ᵐ c ∂uniformOn (I N), c ∈ I N := fun N ↦ by
    rw [ae_iff, uniformOn_eq_zero_iff (hI N)]
    ext c; simp
  let μ : ∀ N, Measure ((Fin d → ℤ) × (ℤ → ShellField d)) := fun N ↦
    (uniformOn (I N)).prod (M N).P.toMeasure
  have hμ : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ by
    have := hρ N; infer_instance
  let Z : ∀ N, (Fin d → ℤ) × (ℤ → ShellField d) → Mat d := fun N p ↦
    cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) p.1) (n N)) p.2
  let Z₀ : ∀ N, (Fin d → ℤ) × (ℤ → ShellField d) → Mat d := fun N p ↦
    inviscidCellMatrix (m N) (latticePt (n N) p.1) (n N) p.2
  have hmeas' : ∀ N, ∀ y ∈ I N, AEMeasurable (fun ω ↦ Z N (y, ω)) (M N).P.toMeasure := fun N y hy ↦
    measurable_fst.comp_aemeasurable (hmeas N y hy)
  have hZ : ∀ N, AEMeasurable (Z N) (μ N) := fun N ↦ by
    have := hρ N
    exact gnhier_aemeasurable_countable (uniformOn (I N)) (M N).P.toMeasure
      (fun y ω ↦ Z N (y, ω)) fun y hy ↦ hmeas' N y ((hat N y).1 hy)
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  have hZ₀sl : ∀ᶠ N in atTop, ∀ y ∈ I N,
      AEMeasurable (fun ω ↦ Z₀ N (y, ω)) (M N).P.toMeasure := by
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγ₃)] with N hN y hy
    exact H₃ (γ N) (hγ N) hN (M N) (hM N) (hRot N) (m N) (n N) y
      ((gncells_cube_sub (hn N) hy).trans (gnsplit_cube_mono (by omega)))
  have hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N) := hZ₀sl.mono fun N h ↦ by
    have := hρ N
    exact gnhier_aemeasurable_countable (uniformOn (I N)) (M N).P.toMeasure
      (fun y ω ↦ Z₀ N (y, ω)) fun y hy ↦ h y ((hat N y).1 hy)
  -- the limits of the viscous family in product form
  have hcell : ∀ (N : ℕ) (f : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ),
      (∀ y ∈ I N, Integrable (f y) (M N).P.toMeasure) →
      ∫ ω, cellAvg (I N) (fun y ↦ f y ω) ∂(M N).P.toMeasure = ∫ p, f p.1 p.2 ∂μ N :=
    fun N f hf ↦ zlim_cellAvg_eq_integral (M N).P.toMeasure (I N) (hI N) f hf
  have hbdI : ∀ (g : Mat d →ᵇ ℝ) {W : (ℤ → ShellField d) → Mat d} (N : ℕ),
      AEMeasurable W (M N).P.toMeasure → Integrable (fun ω ↦ g (W ω)) (M N).P.toMeasure :=
    fun g W N hW ↦ Integrable.of_bound (g.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
      ‖g‖ (ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
  have h2 : ∀ g : Mat d →ᵇ ℝ, Tendsto (fun N ↦ ∫ p, g (Z N p) ∂μ N) atTop
      (𝓝 (∫ ω, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀)) := fun g ↦ by
    refine (hbdd (g.compContinuous ⟨Prod.fst, continuous_fst⟩)).congr fun N ↦ ?_
    exact hcell N (fun y ω ↦ g (Z N (y, ω))) fun y hy ↦ hbdI g N (hmeas' N y hy)
  have h3 : ∀ g : Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun p ↦ g (Z N p)) (μ N)) ∧
        Tendsto (fun N ↦ ∫ p, g (Z N p) ∂μ N) atTop
          (𝓝 (∫ ω, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀)) := fun g hg hgr ↦ by
    obtain ⟨C, q, hC0, hq1, hb⟩ := zlim_exists_growth hg hgr
    obtain ⟨hev, -, ht⟩ := hpoly (fun x ↦ g x.1) (hg.comp continuous_fst)
      ⟨C, q, fun x ↦ (hb x.1).trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le x) (by linarith)) _) hC0)⟩
    have hsl : ∀ᶠ N in atTop, ∀ y ∈ I N,
        Integrable (fun ω ↦ g (Z N (y, ω))) (M N).P.toMeasure := hev
    refine ⟨hsl.mono fun N h ↦ zmom_integrable_prod (uniformOn (I N)) (M N).P.toMeasure (hI N)
      (fun y hy ↦ (hat N y).1 hy) (hg.measurable.comp_aemeasurable (hZ N)).aestronglyMeasurable
      fun y hy ↦ h y ((hat N y).1 hy), ht.congr' ?_⟩
    filter_upwards [hsl] with N h
    exact hcell N (fun y ω ↦ g (Z N (y, ω))) h
  -- closeness
  let δ : ∀ N, (ℤ → ShellField d) → ℝ := fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)
  have hpt : ∀ N, ∀ᵐ p ∂μ N, ‖Z N p - Z₀ N p‖ ≤ δ N p.2 := fun N ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae N)] with p hp
    exact (zmom_norm_le_opNorm _).trans ((le_add_of_nonneg_right
      (zcomp_errY_nonneg (M N) (m N) (Mγ N) (n N, p.1) (ν N) p.2)).trans
      (zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N p.1 hp) (ν N) p.2))
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hclose := fun q (hq : 1 ≤ q) ↦ zcells_tendsto_lintegral (fun N ↦ uniformOn (I N))
    (fun N ↦ (M N).P.toMeasure) Z Z₀ δ (hν.mono fun N hN ↦ hN.2.2.1) (Eventually.of_forall hpt)
    hnorm hq
  let L : (Mat d → ℝ) → ℝ := fun g ↦ ∫ ω, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω) ∂P₀
  have hZe : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N) := Eventually.of_forall hZ
  have hprob := zlim_prob_of_hclose μ Z Z₀ hZe hZ₀ hclose
  have htight := zlim_tight_of_hlim μ Z hZe L h3
  have R2 := zlim_tendsto_bcf_of_moment_close μ Z Z₀ hZe hZ₀ hprob htight L h2
  have R3 := zlim_tendsto_of_moment_close μ Z Z₀ hZe hZ₀ hclose L h3
  -- back to the cell averages
  have hmB : ∀ᶠ N in atTop, ∀ y ∈ I N,
      AEMeasurable (inviscidCellMatrix (m N) (latticePt (n N) y) (n N)) (M N).P.toMeasure :=
    hZ₀sl
  refine ⟨hmB, fun g ↦ (R2 g).congr' ?_, fun g hg hgr ↦ ?_⟩
  · filter_upwards [hmB] with N h
    exact (hcell N (fun y ω ↦ g (Z₀ N (y, ω))) fun y hy ↦ hbdI g N (h y hy)).symm
  · obtain ⟨hi, ht⟩ := R3 g hg hgr
    obtain ⟨-, hY, -⟩ := hpoly (fun x ↦ g x.1) (hg.comp continuous_fst) (by
      obtain ⟨C, q, hC0, hq1, hb⟩ := zlim_exists_growth hg hgr
      exact ⟨C, q, fun x ↦ (hb x.1).trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le x) (by linarith)) _) hC0)⟩)
    have hsl : ∀ᶠ N in atTop, ∀ y ∈ I N,
        Integrable (fun ω ↦ g (Z₀ N (y, ω))) (M N).P.toMeasure := hi.mono fun N h y hy ↦
      zmom_integrable_slice (uniformOn (I N)) (M N).P.toMeasure h ((hat N y).2 hy)
    exact ⟨hsl, hY, ht.congr' (hsl.mono fun N h ↦ (hcell N (fun y ω ↦ g (Z₀ N (y, ω))) h).symm)⟩

end

end IntermittentField
