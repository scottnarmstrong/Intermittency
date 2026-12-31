module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Corollaries.DissPair.Box
import IntermittentField.Zero.Dissipation.Equi
import IntermittentField.Zero.Dissipation.ProdClose
import IntermittentField.Zero.Dissipation.Algebra
import IntermittentField.Zero.Dissipation.Moment
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Equipartition.Measurable
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Model.Core.Facts

/-! # The box property of the children of a cell at `ν = 0` (09:10)

For the energy measure `𝓜 = M_{γ,m}` and the children `Q = 3^{n-j} z + □_{n-j}` of the cells of scale
`n`, put `X⁰_z = e·(|Q|⁻¹ 𝓜(Q)) e`.  By the comparison sequence `ν_N` of `zcells_sequence`
(with `‖δ(ν_N)‖_{L²} ≤ 1/N`), `X⁰_z` is within `δ(ν_N)` of the viscous cell energy `e·𝕐_Q e` of the
model `{M N with nu := ν_N}`, for which `dpair_box` gives the limit of the cell average of
`E[X_a X_{a'}]`; the product estimate `zdiss_cellAvg_close` transfers it to `X⁰`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The density `e·(|Q|⁻¹ 𝓜(Q)) e` of the energy measure on the child `Q` of scale `k = n - j`
indexed by `dpairIota j y a`. -/
@[expose] def zdissX0 (k : ℤ) (Mγ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (e : Vec d)
    (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  vecDot e (matVecMul (((volume (cube (latticePt k z) k)).toReal)⁻¹ • Mγ ω (cube (latticePt k z) k)) e)

/-- **The box property at `ν = 0`**: for each `j` and `ε > 0`, eventually in `N`, for every pair of
children `(a, a')` of the cells of scale `n_N`, the cell average of `E[X⁰_a X⁰_{a'}]` is within `ε` of
`e^{4bλ}` and the products are integrable. -/
theorem zdiss_box0 (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ᶠ N in atTop, ∀ a ∈ cellIndex d (n N - j) (n N), ∀ a' ∈ cellIndex d (n N - j) (n N),
      (∀ y ∈ cellIndex d (n N) (m N - 2),
        Integrable (fun ω ↦ zdissX0 (n N - j) (Mγ N) e (dpairIota j y a) ω *
          zdissX0 (n N - j) (Mγ N) e (dpairIota j y a') ω) (M N).P.toMeasure) ∧
      |cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          zdissX0 (n N - j) (Mγ N) e (dpairIota j y.1 a) ω *
            zdissX0 (n N - j) (Mγ N) e (dpairIota j y.1 a') ω ∂(M N).P.toMeasure) -
        Real.exp (4 * MatrixChaos.bK d 1 * lam)| ≤ ε := by
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  let nb : ℕ → ℤ := fun N ↦ n N - j
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (nb N) (m N - 2)).toFinset.image fun y ↦ (nb N, y)
  have hmemC : ∀ N y, y ∈ cellIndex d (nb N) (m N - 2) → (nb N, y) ∈ C N := fun N y hy ↦
    Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩
  have hnb : ∀ N, nb N ≤ m N - 2 := fun N ↦ by have := hn N; simp only [nb]; omega
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact (gncells_cube_sub (hnb N) (by simpa using hy)).trans (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m nb Mγ C hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  have hϱ : ∀ᶠ N in atTop, molecularRatio (ν N).1 (γ N) cstar (n N + 2) ≤ 1 := by
    filter_upwards [hν, eventually_ge_atTop 1] with N h h1
    refine (zcells_molecularRatio_mono (hγ N) (by linarith [hcstar.1]) (show nb N ≤ n N by
      simp only [nb]; omega)).trans (h.1.trans ?_)
    rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1
  obtain ⟨R, hR⟩ := zcells_exists_bound hϱ
  have hlim' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) :=
    zcells_tendsto_of_close hlim (hν.mono fun N hN ↦ hN.2.1 _ (by simp only [nb]; omega) (hn N))
  set Es := Real.exp (4 * MatrixChaos.bK d 1 * lam) with hEs
  have hEs0 : 0 < Es := Real.exp_pos _
  have hBox := dpair_box d hd cstar hcstar R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn (fun N ↦ hR N) lam hlam
    hlim' e he j (half_pos hε)
  -- the error `δ(ν_N)`
  set δ : ℕ → (ℤ → ShellField d) → ℝ := fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) with hδdef
  have hδ0 : ∀ N ω, 0 ≤ δ N ω := fun N ω ↦ zcomp_delta_nonneg _ _ _ _ _ _
  set θ := ε / (4 * (Es + ε)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hsm : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hsmall := hsm.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 / (1 / θ + 1) by positivity))
  filter_upwards [hBox, hν, hsmall, hMγ, eventually_ge_atTop 2] with N hB hνN hsN hMN hN2
  have hδL2 : eLpNorm (δ N) (ENNReal.ofReal 2) (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) :=
    hνN.2.2.2 2 (by norm_num) (by exact_mod_cast hN2)
  obtain ⟨hδi, hδb⟩ := zdiss_integral_sq_le (hδ0 N) hνN.2.2.1 (by positivity) hδL2
  have hmem : ∀ z ∈ cellIndex d (nb N) (m N - 2), cube (latticePt (nb N) z) (nb N) ⊆ cube 0 (m N) :=
    fun z hz ↦ (gncells_cube_sub (hnb N) hz).trans (gnsplit_cube_mono (by omega))
  have hι : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N),
      dpairIota j y b ∈ cellIndex d (nb N) (m N - 2) := fun y hy b hb ↦
    dpair_iota_mem j rfl (hn N) hy hb
  intro a ha a' ha'
  set P := (M N).P.toMeasure with hPdef
  have hu : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N),
      AEMeasurable (dpairX (Mν N) (m N) (n N - j) e (dpairIota j y b)) P := fun y hy b hb ↦
    (equi_measurable_energyTensor (Mν N) (m N) (n N - j) (latticePt (n N - j) (dpairIota j y b)) e
      (hmem _ (hι y hy b hb))).aemeasurable
  have hv : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N),
      AEMeasurable (zdissX0 (n N - j) (Mγ N) e (dpairIota j y b)) P := fun y hy b hb ↦ by
    refine ((zdiss_continuous_quad e).measurable.comp ?_).aemeasurable
    exact (hMN.2.1 _ (AnomalousScaling.measurableSet_cube _ _)).const_smul
      ((volume (cube (latticePt (n N - j) (dpairIota j y b)) (n N - j))).toReal⁻¹)
  have hpt : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N), ∀ ω,
      |dpairX (Mν N) (m N) (n N - j) e (dpairIota j y b) ω -
        zdissX0 (n N - j) (Mγ N) e (dpairIota j y b) ω| ≤ δ N ω := fun y hy b hb ω ↦ by
    have h1 := zdiss_abs_vecDot_sub_le (energyTensor (Mν N) (m N)
      (cube (latticePt (nb N) (dpairIota j y b)) (nb N)) ω)
      ((volume (cube (latticePt (nb N) (dpairIota j y b)) (nb N))).toReal⁻¹ •
        Mγ N ω (cube (latticePt (nb N) (dpairIota j y b)) (nb N))) he
    have h2 := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N _ (hι y hy b hb)) (ν N) ω
    have h3 := zcomp_errB_nonneg (m N) (nb N, dpairIota j y b) (ν N) ω
    exact h1.trans ((le_add_of_nonneg_left h3).trans h2)
  have hS := finite_cellIndex d (n N) (m N - 2)
  have hIu : ∀ b ∈ cellIndex d (n N - j) (n N),
      (∀ y ∈ cellIndex d (n N) (m N - 2),
        Integrable (fun ω ↦ dpairX (Mν N) (m N) (n N - j) e (dpairIota j y b) ω ^ 2) P) ∧
        cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairX (Mν N) (m N) (n N - j) e (dpairIota j y.1 b) ω ^ 2 ∂P) ≤ Es + ε / 2 := by
    intro b hb
    obtain ⟨h1, h2⟩ := hB b hb b hb
    refine ⟨fun y hy ↦ by simpa [sq] using h1 y hy, ?_⟩
    have := (abs_le.1 h2).2
    simpa [sq] using by linarith
  have hcl := zdiss_cellAvg_close (P := P) (S := cellIndex d (n N) (m N - 2)) hS
    (u := fun y ω ↦ dpairX (Mν N) (m N) (n N - j) e (dpairIota j y a) ω)
    (u' := fun y ω ↦ dpairX (Mν N) (m N) (n N - j) e (dpairIota j y a') ω)
    (v := fun y ω ↦ zdissX0 (n N - j) (Mγ N) e (dpairIota j y a) ω)
    (v' := fun y ω ↦ zdissX0 (n N - j) (Mγ N) e (dpairIota j y a') ω)
    (δ := δ N) (θ := θ) (Es := Es) (η := ε / 2) (Q := Es + ε / 2) (b := (1 / (N : ℝ)) ^ 2) hθ0
    (fun y hy ↦ hu y hy a ha) (fun y hy ↦ hu y hy a' ha') (fun y hy ↦ hv y hy a ha)
    (fun y hy ↦ hv y hy a' ha') (hIu a ha).1 (hIu a' ha').1
    hδi hδb (fun y hy ↦ Eventually.of_forall (hpt y hy a ha))
    (fun y hy ↦ Eventually.of_forall (hpt y hy a' ha')) (hIu a ha).2 (hIu a' ha').2
    (by simpa using (hB a ha a' ha').2)
  refine ⟨hcl.1, hcl.2.trans ?_⟩
  have h1 : θ * (Es + ε / 2) ≤ ε / 4 := by
    rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (1 / θ + 1) * (1 / (N : ℝ)) ^ 2 ≤ ε / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 / θ + 1)).1 hsN
    nlinarith
  linarith

end

end IntermittentField
