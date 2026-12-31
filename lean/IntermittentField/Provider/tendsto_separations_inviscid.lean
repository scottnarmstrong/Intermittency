module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.height
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Frozen.tendsto_separations
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Zero.Separations.Diff
import IntermittentField.Zero.Separations.Lip
import IntermittentField.Corollaries.Separations.Meas
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-! # Proof of `IntermittentField.tendsto_separations_inviscid`

Corollary 3.11 at `ν = 0` (`sections/01-statements.tex:373-382`) from `tendsto_separations` (`ν > 0`). The
comparison sequence `zcells_sequence` (`exists_isEnergyMeasure` and `isEnergyMeasure_properties`) gives
viscosities `ν_N → 0` whose cell matrices on the cells of `□_{m-2}` are within `δ_N` of the inviscid ones,
`‖δ_N‖_{L¹} ≤ 1/N`; the statement applies to `{M N with nu := ν_N}`, and the two integrals differ by at most
`K ∫ δ_N` (`zsep_diff_le`), `K` the Lipschitz constant of `ψ` (`zsep_psi_lipschitz`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

open Classical in
/-- Corollary 3.11 at `ν = 0`: several separations (0-based: `s l`, `θ l` for `l < r − 1`). The
marks all have height `λ♭`, and `λ_ij = min_{i ≤ l < j} θ_l` for `i < j`. `x₁` uniform in
`□_{m−2}`, `N_l` independent standard Gaussian vectors, `x_j = x₁ + √2 ∑_{l<j} 3^{s_l} N_l`,
`Z_i` independent standard Gaussians; `Q_j` the cell of scale `n` containing `x_j` (`cellOf`), on
`𝒢 = {x_j ∈ □_{m−2} ∀ j}`. -/
theorem tendsto_separations_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 2 ≤ r)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (lamb : ℝ) (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, 0 < θ l ∧ θ l < lamb)
    (hlimb : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lamb))
    (hlim : ∀ l, Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l')
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (Φ : Fin r → ℝ → ℝ) (CΦ : ℝ) (LΦ : ℝ≥0)
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦl : ∀ i, LipschitzWith LΦ (Φ i)) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin r → Fin r → ℝ := fun i j ↦ if i = j then lamb else
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l
    let x : ℕ → Vec d → (Fin (r - 1) → Vec d) → Fin r → Vec d := fun N x₁ G j ↦
      x₁ + Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s N l • G l else 0
    let gauss : Measure (Vec d) := Measure.pi fun _ ↦ gaussianReal 0 1
    let unif : ℕ → Measure (Vec d) := fun N ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) • volume.restrict (cube 0 (m N - 2))
    MatrixChaos.IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      Tendsto (fun N ↦ ∫ ω, ∫ x₁, ∫ G, ∫ Z,
          (if ∀ j, x N x₁ G j ∈ cube 0 (m N - 2) then
            ∏ i, Φ i (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix (m N)
              (latticePt (n N) (cellOf (n N) (x N x₁ G i))) (n N) ω) ξ) * Z i)
          else 0)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss)
          ∂unif N ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ ω, ∫ Z, ∏ i, Φ i (Real.sqrt 2 * Book.Ch02.vecNorm
            (matVecMul (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ξ) * Z i)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  have hNZ : NeZero d := ⟨by omega⟩
  intro lam₂ x gauss unif
  classical
  have hr1 : 0 < r - 1 := by omega
  have hnm : ∀ N, n N ≤ m N - 2 := fun N ↦ (hs N ⟨0, hr1⟩).1.le.trans (hs N ⟨0, hr1⟩).2.le
  have hΦc : ∀ i, Continuous (Φ i) := fun i ↦ (hΦl i).continuous
  obtain ⟨γA, hγA, HE⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  let Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d) := fun N ↦
    if h : ∃ μ, IsEnergyMeasure (M N) (m N) μ then h.choose else fun _ ↦ 0
  have hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N) := by
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγA)] with N hN
    have h : ∃ μ, IsEnergyMeasure (M N) (m N) μ :=
      (HE (γ N) (hγ N) hN (M N) (hM N) (hRot N)).1 (m N)
    simpa [Mγ, h] using h.choose_spec
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (n N) (m N - 2)).toFinset.image fun y ↦ (n N, y)
  have hmemC : ∀ N y, y ∈ cellIndex d (n N) (m N - 2) → (n N, y) ∈ C N := fun N y hy ↦
    Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩
  have hC : ∀ N, ∀ t ∈ C N, cube (latticePt t.1 t.2) t.1 ⊆ cube 0 (m N) := fun N t ht ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    exact (gncells_cube_sub (hnm N) (by simpa using hy)).trans
      (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n Mγ C hγ hγ0
    hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlimb' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lamb) :=
    zcells_tendsto_of_close hlimb (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hnm N))
  have hlim' : ∀ l, Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)) :=
    fun l ↦ zcells_tendsto_of_close (hlim l)
      (hν.mono fun N hN ↦ hN.2.1 _ (hs N l).1.le (hs N l).2.le)
  have key := IntermittentField.tendsto_separations d hd cstar hcstar r hr R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n s hs hR lamb θ hθ hlimb'
    hlim' hsθ ξ hξ Φ CΦ LΦ hΦb hΦl
  refine ⟨key.1, fun Ω₀ _ P₀ _ G₀ hG₀ T hT1 hT2 Ω₁ _ P₁ _ Ξ hΞ ↦ ?_⟩
  have hA : Tendsto (fun N ↦ zsepI (Mν N).P.toMeasure Φ ξ (m N) (n N) (s N) fun z ω ↦
      cubeMatrix (Mν N).nu_pos (m N) 0 (cube (latticePt (n N) z) (n N)) ω) atTop (𝓝 _) :=
    key.2 Ω₀ P₀ G₀ hG₀ T hT1 hT2 Ω₁ P₁ Ξ hΞ
  obtain ⟨K, hK⟩ := zsep_psi_lipschitz hΦb hΦl hξ
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  have hdiff : ∀ᶠ N in atTop, |zsepI (Mν N).P.toMeasure Φ ξ (m N) (n N) (s N) (fun z ω ↦
      cubeMatrix (Mν N).nu_pos (m N) 0 (cube (latticePt (n N) z) (n N)) ω) - zsepI (M N).P.toMeasure
      Φ ξ (m N) (n N) (s N) (fun z ω ↦ inviscidCellMatrix (m N) (latticePt (n N) z) (n N) ω)|
      ≤ |K| * (1 / N) := by
    filter_upwards [hν, hγ0.eventually (Iic_mem_nhds hγ₃), eventually_ge_atTop 1] with N hN hγN hN1
    set δ := zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) with hδ
    have hδ0 : ∀ ω, 0 ≤ δ ω := fun ω ↦ zcomp_delta_nonneg _ _ _ _ _ _
    have hε : (0 : ℝ) ≤ 1 / N := by positivity
    obtain ⟨hδi, hδint⟩ := zsep_integral_le (M N).P.toMeasure hδ0 hN.2.2.1 hε (by
      simpa using hN.2.2.2 1 le_rfl (by exact_mod_cast hN1))
    have hmeas : ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable
        (fun ω ↦ inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) (M N).P.toMeasure :=
      fun y hy ↦ H₃ (γ N) (hγ N) hγN (M N) (hM N) (hRot N) (m N) (n N) y
        ((gncells_cube_sub (hnm N) hy).trans (gnsplit_cube_mono (by omega)))
    have := zsep_diff_le (M N).P.toMeasure hΦb hΦc ξ (m N) (n N) (s N) hK
      (fun z ω ↦ cubeMatrix (Mν N).nu_pos (m N) 0 (cube (latticePt (n N) z) (n N)) ω)
      (fun z ω ↦ inviscidCellMatrix (m N) (latticePt (n N) z) (n N) ω)
      (crsepnC (Mν N) (m N) (n N))
      (zsepMk (M N).P.toMeasure fun z ω ↦ inviscidCellMatrix (m N) (latticePt (n N) z) (n N) ω)
      (crsepnC_measurable (Mν N) (m N) (n N)) (measurable_zsepMk _ _)
      (crsepnC_ae (Mν N) (hnm N))
      (by
        filter_upwards [zsepMk_ae (M N).P.toMeasure (fun z ω ↦
          inviscidCellMatrix (m N) (latticePt (n N) z) (n N) ω) _ hmeas] with ω hω x hx
        exact hω _ (gndesc_cellOf_mem (hnm N) hx)) hδi
      (Filter.Eventually.of_forall fun ω x hx ↦ by
        have h1 := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N)
          (hmemC N _ (gndesc_cellOf_mem (hnm N) hx)) (ν N) ω
        have h2 := zcomp_errY_nonneg (M N) (m N) (Mγ N) (n N, cellOf (n N) x) (ν N) ω
        exact (show _ ≤ zcomp_errB (m N) (n N, cellOf (n N) x) (ν N) ω from le_rfl).trans
          (by linarith))
    refine this.trans ?_
    calc K * ∫ ω, δ ω ∂(M N).P.toMeasure ≤ |K| * ∫ ω, δ ω ∂(M N).P.toMeasure :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (integral_nonneg hδ0)
      _ ≤ |K| * (1 / N) := mul_le_mul_of_nonneg_left hδint (abs_nonneg K)
  have hBA : Tendsto (fun N : ℕ ↦ zsepI (M N).P.toMeasure Φ ξ (m N) (n N) (s N) (fun z ω ↦
      inviscidCellMatrix (m N) (latticePt (n N) z) (n N) ω) - zsepI (Mν N).P.toMeasure Φ ξ (m N)
      (n N) (s N) (fun z ω ↦ cubeMatrix (Mν N).nu_pos (m N) 0 (cube (latticePt (n N) z) (n N)) ω))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ ↦ |K| * (1 / (N : ℝ))) (hdiff.mono fun N hN ↦ ?_) (by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |K|)
    rwa [Real.norm_eq_abs, abs_sub_comm]
  have := hA.add hBA
  simp only [add_zero, add_sub_cancel] at this
  exact this

end

end IntermittentField.Provider
