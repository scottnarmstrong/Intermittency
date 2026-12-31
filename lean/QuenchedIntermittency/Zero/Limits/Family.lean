module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Zero.Comparison.Limit
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.TwoLevel.Window.Objects
import QuenchedIntermittency.Common.Rates.OpenFatou

/-!
# Zero viscosity at a fixed depth (`06-zero.tex`, Step 1 of the proof of Theorem 3.3)

For `N ≥ 2` let `V_N` be the finite-dimensional space of the families
`Θ = ((𝔹_Q, 𝕐_Q)_{Q ∈ 𝒞_{-N}(A_*)}, 𝕐_{A_*})` of matrices (`qizeroFam` at viscosity `ν`, `qizeroLim`
at `ν = 0`, with `𝕐_Q = |Q|⁻¹ M_γ(Q)`).  `qizero_open_transfer`: by `L¹` convergence of the cell
matrices and energy tensors (`zcomp_tendsto_delta`) and Fatou along a sequence `ν_j ↓ 0`
(`qicommon_measure_open_le_liminf`), a bound `P[Θ_ν ∈ O] ≤ b` for small `ν` passes to `ν = 0` for open `O`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Zero

noncomputable section

variable {d : ℕ}

/-- The families of pairs of matrices on the cells with indices in `S`, and one more matrix. -/
abbrev qizeroVAt (S : Set (Fin d → ℤ)) : Type := (S → Mat d × Mat d) × Mat d

/-- The space `V_N` of the families (Step 1). -/
abbrev qizeroV (d N : ℕ) : Type := (cellIndex d (-(N : ℤ)) (-2) → Mat d × Mat d) × Mat d

/-- The cell `Q = 3^{-N} y + □_{-N}` of `𝒞_{-N}(A_*)`. -/
abbrev qizeroCell (N : ℕ) (y : Fin d → ℤ) : Set (Vec d) :=
  cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))

/-- The matrices `𝔹_Q`, `𝕐_Q` of the cells of depth `N` with indices in `S`, and the energy tensor of `V`, for the law
`M` at viscosity `ν`. -/
@[expose] def qizeroFamAt [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (N : ℕ)
    (S : Set (Fin d → ℤ)) (V : Set (Vec d)) (ω : ℤ → ShellField d) : qizeroVAt S :=
  let M' := { M with nu := ν.1, nu_pos := ν.2 }
  (fun y ↦ (cubeMatrix ν.2 0 0 (qizeroCell N (y : Fin d → ℤ)) ω, energyTensor M' 0 (qizeroCell N (y : Fin d → ℤ)) ω),
    energyTensor M' 0 V ω)

/-- The family `qizeroFamAt` at `ν = 0`. -/
@[expose] def qizeroLimAt [NeZero d] (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (N : ℕ)
    (S : Set (Fin d → ℤ)) (V : Set (Vec d)) (ω : ℤ → ShellField d) : qizeroVAt S :=
  (fun y ↦ (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)) ω,
      (volume (qizeroCell N (y : Fin d → ℤ))).toReal⁻¹ • μ ω (qizeroCell N (y : Fin d → ℤ))),
    (volume V).toReal⁻¹ • μ ω V)

/-- The family of the cell matrices `𝔹_Q^{(0,ν)}`, energy tensors `𝕐_Q^{(0,ν)}` of the cells of `𝒞_{-N}(A_*)`,
and `𝕐_{A_*}^{(0,ν)}`, for the law `M` at viscosity `ν`. -/
@[expose] def qizeroFam [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (N : ℕ)
    (ω : ℤ → ShellField d) : qizeroV d N :=
  qizeroFamAt M ν N (cellIndex d (-(N : ℤ)) (-2)) (cube 0 (-2)) ω

/-- The same family at `ν = 0`: `𝔹_Q^{(0,0)}` and `𝕐_Q = |Q|⁻¹ M_γ(Q)`. -/
@[expose] def qizeroLim [NeZero d] (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (N : ℕ)
    (ω : ℤ → ShellField d) : qizeroV d N :=
  qizeroLimAt μ N (cellIndex d (-(N : ℤ)) (-2)) (cube 0 (-2)) ω

/-- Entrywise convergence from convergence in operator norm. -/
theorem qizero_tendsto_mat {ι : Type*} {l : Filter ι} {A : ι → Mat d} {A₀ : Mat d} {e : ι → ℝ}
    (h : ∀ i, matrixOperatorNorm (A i - A₀) ≤ e i) (he : Tendsto e l (𝓝 0)) :
    Tendsto A l (𝓝 A₀) := by
  refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) he)
  rw [Real.dist_eq]
  exact (abs_entry_le_matrixOperatorNorm (A i - A₀) a b).trans (h i)

private theorem qizero_measurable_energyTensor (M : ABKModel d) (m l : ℤ) (x : Vec d)
    (hQ : cube x l ⊆ cube 0 m) : Measurable fun ω ↦ energyTensor M m (cube x l) ω :=
  measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
    gncells_measurable_energyTensor M m l x hQ a b

/-- Cells of `𝒞_{-N}(A_*)` lie in `□_0`. -/
theorem qizero_cell_sub {N : ℕ} (hN : 2 ≤ N) {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-(N : ℤ)) (-2)) :
    cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)) ⊆ cube 0 0 :=
  extwo_cell_sub (by exact_mod_cast hN) (by simpa using hy)

/-- The central ninth `A_*` lies in `□_0`. -/
theorem qizero_ninth_sub (d : ℕ) : cube (0 : Vec d) (-2) ⊆ cube 0 0 := by
  rw [zcomp_cube_eq_ball, zcomp_cube_eq_ball]
  refine Metric.ball_subset_ball (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **Step 1** (`06-zero.tex:20`) on a finite set `S` of cells of `□_0` and a triadic cube `V ⊆ □_0`: for open `O`,
`P[Θ_0 ∈ O] ≤ b` if `P[Θ_ν ∈ O] ≤ b` for all small `ν > 0`. -/
theorem qizero_open_transfer_at (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℕ) (T : Set (Fin d → ℤ)), T.Finite → (∀ y ∈ T, qizeroCell N y ⊆ cube 0 0) →
      ∀ (l : ℤ) (z : Fin d → ℤ), cube (latticePt l z) l ⊆ cube 0 0 →
      ∀ O : Set (qizeroVAt T), IsOpen O →
      ∀ b : ENNReal,
      (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        M.P.toMeasure (qizeroFamAt M ν N T (cube (latticePt l z) l) ⁻¹' O) ≤ b) →
      M.P.toMeasure (qizeroLimAt μ N T (cube (latticePt l z) l) ⁻¹' O) ≤ b := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := zcomp_tendsto_delta d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcomp_aemeasurable_delta_all d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    fun γ hγ hle M hM hrot μ hμ N T hT hcells l z hA O hO b hb ↦ ?_⟩
  have hle₁ : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hle₂ : γ ≤ γ₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let F := hT.toFinset
  let S : Finset (ℤ × (Fin d → ℤ)) := insert (l, z) (F.image fun y ↦ (-(N : ℤ), y))
  have hSub : ∀ s ∈ S, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 0 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hA
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
      exact hcells y (hT.mem_toFinset.1 hy)
  have hmδ : ∀ ν, AEMeasurable (zcomp_delta M 0 μ S ν) M.P.toMeasure :=
    H₂ γ hγ hle₂ M hM hrot 0 μ hμ S hSub
  have hδ := H₁ γ hγ hle₁ M hM hrot 0 μ hμ S hSub 1 le_rfl
  have hTM : TendstoInMeasure M.P.toMeasure
      (fun (ν : {v : ℝ // 0 < v}) ω ↦ zcomp_delta M 0 μ S ν ω)
      (comap Subtype.val (𝓝[>] 0)) (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hδ.congr fun ν ↦ ?_)
    rw [eLpNorm_one_eq_lintegral_enorm
      ((hmδ ν).aestronglyMeasurable.sub aestronglyMeasurable_const)]
    refine lintegral_congr fun ω ↦ ?_
    simp [Real.enorm_eq_ofReal (zcomp_delta_nonneg M 0 μ S ν ω)]
  have := ivlim_neBot
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae'
  -- almost sure convergence of the families along `ν_j`
  have hconv : ∀ᵐ ω ∂M.P.toMeasure,
      Tendsto (fun j ↦ qizeroFamAt M (ns j) N T (cube (latticePt l z) l) ω) atTop (𝓝 (qizeroLimAt μ N T (cube (latticePt l z) l) ω)) := by
    filter_upwards [hae] with ω hω
    have hb (s : ℤ × (Fin d → ℤ)) (hs : s ∈ S) :
        Tendsto (fun j ↦ (cubeMatrix (ns j).2 0 0 (cube (latticePt s.1 s.2) s.1) ω,
          energyTensor { M with nu := (ns j).1, nu_pos := (ns j).2 } 0 (cube (latticePt s.1 s.2) s.1) ω))
          atTop (𝓝 (inviscidCellMatrix 0 (latticePt s.1 s.2) s.1 ω,
            (volume (cube (latticePt s.1 s.2) s.1)).toReal⁻¹ • μ ω (cube (latticePt s.1 s.2) s.1))) := by
      have h1 := fun j ↦ zcomp_err_le_delta M 0 μ S hs (ns j) ω
      refine Tendsto.prodMk_nhds (qizero_tendsto_mat (fun j ↦ ?_) hω) (qizero_tendsto_mat (fun j ↦ ?_) hω)
      · exact (le_add_of_nonneg_right (zcomp_errY_nonneg M 0 μ s (ns j) ω)).trans (h1 j)
      · exact (le_add_of_nonneg_left (zcomp_errB_nonneg 0 s (ns j) ω)).trans (h1 j)
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun y ↦ ?_) ?_
    · exact hb (-(N : ℤ), y) (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨y, hT.mem_toFinset.2 y.2, rfl⟩))
    · exact (hb (l, z) (Finset.mem_insert_self _ _)).snd_nhds
  -- measurability
  have hQ (y : T) := hcells y y.2
  have := hT.countable.to_subtype
  have hFam (ν : {v : ℝ // 0 < v}) : AEMeasurable (qizeroFamAt M ν N T (cube (latticePt l z) l)) M.P.toMeasure := by
    refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun y ↦ AEMeasurable.prodMk ?_ ?_) ?_
    · exact gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } 0 0
        (measurableSet_cube _ _) (hQ y)
    · exact (qizero_measurable_energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 _ _ (hQ y)).aemeasurable
    · exact (qizero_measurable_energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 _ _ hA).aemeasurable
  have hLim : AEMeasurable (qizeroLimAt μ N T (cube (latticePt l z) l)) M.P.toMeasure := by
    refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun y ↦ AEMeasurable.prodMk ?_ ?_) ?_
    · exact H₃ γ hγ hle₃ M hM hrot 0 _ _ (hQ y)
    · exact (extwo_energyMeasure_meas hμ.2.1 _ (measurableSet_cube _ _)).aemeasurable
    · exact (extwo_energyMeasure_meas hμ.2.1 _ (measurableSet_cube _ _)).aemeasurable
  have h1 := QuenchedIntermittency.Common.qicommon_measure_open_le_liminf M.P.toMeasure (l := atTop)
    (Θ := fun j ↦ qizeroFamAt M (ns j) N T (cube (latticePt l z) l)) hO
    (fun j ↦ (hFam _).nullMeasurableSet_preimage hO.measurableSet)
    (hLim.nullMeasurableSet_preimage hO.measurableSet) hconv
  exact h1.trans (liminf_le_of_frequently_le' ((hns.eventually hb).frequently))

/-- **Step 1** (`06-zero.tex:20`): for open `O ⊆ V_N`, `P[Θ_0 ∈ O] ≤ b` if `P[Θ_ν ∈ O] ≤ b` for all small
`ν > 0`. -/
theorem qizero_open_transfer (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ N : ℕ, 2 ≤ N →
      ∀ O : Set (qizeroV d N), IsOpen O →
      ∀ b : ENNReal,
      (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        M.P.toMeasure (qizeroFam M ν N ⁻¹' O) ≤ b) →
      M.P.toMeasure (qizeroLim μ N ⁻¹' O) ≤ b := by
  obtain ⟨γA, hγA, H⟩ := qizero_open_transfer_at d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ N hN O hO b hb ↦ ?_⟩
  have h := H γ hγ hle M hM hrot μ hμ N _ (finite_cellIndex d (-(N : ℤ)) (-2))
    (fun y hy ↦ qizero_cell_sub hN hy) (-2) 0
  rw [TwoLevel.latticePt_zero] at h
  exact h (qizero_ninth_sub d) O hO b hb

end

end QuenchedIntermittency.Zero
