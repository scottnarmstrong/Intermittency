module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Zero.Dissipation.Transfer
import IntermittentField.Zero.Dissipation.Moment
import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.tendsto_dissipation_equipartition
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Equipartition.Measurable
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-! # Corollary 3.9(a) at `ν = 0` from `ν > 0` (09:6)

The comparison sequence `ν_N` of `zcells_sequence` (energy measures from `exists_isEnergyMeasure`,
`isEnergyMeasure_properties`) and `ν > 0` equipartition `tendsto_dissipation_equipartition` for the models
`{M N with nu := ν_N}` (the same `λ`; `R` from `zcells_exists_bound`, bounding the molecular ratios of the
`ν_N`).
The two limits transfer by `zdiss_tendsto_integral` and `zdiss_transfer`: the values at `ν_N` and
at `0` differ by at most `δ(ν_N)`, `‖δ(ν_N)‖_{L^q} ≤ 1/N`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The quadratic form `A ↦ e·Ae` is continuous. -/
theorem zdiss_continuous_quad (e : Vec d) : Continuous fun A : Mat d ↦ vecDot e (matVecMul A e) := by
  unfold vecDot matVecMul
  fun_prop

/-- The norm `A ↦ |A e|` is continuous. -/
theorem zdiss_continuous_vecNorm (e : Vec d) :
    Continuous fun A : Mat d ↦ Book.Ch02.vecNorm (matVecMul A e) := by
  refine Fresh.Vector.continuous_euclideanVecNorm.comp (continuous_pi fun i ↦ ?_)
  unfold matVecMul
  fun_prop

/-- Corollary 3.9(a) at `ν = 0` (the statement of `tendsto_dissipation_equipartition_inviscid`). -/
theorem zdiss_equi (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫ ω, vecDot e (matVecMul (((volume (cube (0 : Vec d) (m N - 2))).toReal)⁻¹ •
      Mγ N ω (cube 0 (m N - 2)))
      e)
      ∂(M N).P.toMeasure) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |vecDot e (matVecMul (((volume (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))).toReal)⁻¹ •
          Mγ N ω (cube (latticePt (n N) (y : Fin d → ℤ)) (n N))) e) -
          Real.exp (-lam) * Book.Ch02.vecNorm (matVecMul
            (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) e) ^ 2|) ∂(M N).P.toMeasure)
      atTop (𝓝 0) := by
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    insert (m N - 2, 0) ((finite_cellIndex d (n N) (m N - 2)).toFinset.image fun y ↦ (n N, y))
  have hmemC : ∀ N y, y ∈ cellIndex d (n N) (m N - 2) → (n N, y) ∈ C N := fun N y hy ↦
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩)
  have hC0 : ∀ N, (m N - 2, (0 : Fin d → ℤ)) ∈ C N := fun N ↦ Finset.mem_insert_self _ _
  have hC : ∀ N, ∀ s ∈ C N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N) := fun N s hs ↦ by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · simp only [TwoLevel.latticePt_zero]
      exact gnsplit_cube_mono (by omega)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
      exact (gncells_cube_sub (hn N) (by simpa using hy)).trans (gnsplit_cube_mono (by omega))
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n Mγ C hγ hγ0 hM hRot hMγ hC
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) :=
    zcells_tendsto_of_close hlim (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn N))
  have hV := tendsto_dissipation_equipartition d hd cstar hcstar R γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n hn (fun N ↦ hR N) lam hlam
    hlim' e he
  -- the error `δ(ν_N)`
  set δ : ℕ → (ℤ → ShellField d) → ℝ := fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N) with hδdef
  have hδ0 : ∀ N ω, 0 ≤ δ N ω := fun N ω ↦ zcomp_delta_nonneg _ _ _ _ _ _
  have hq : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hmδ : ∀ᶠ N in atTop, AEMeasurable (δ N) (M N).P.toMeasure := hν.mono fun N h ↦ h.2.2.1
  have hδq : ∀ q : ℝ, 1 ≤ q → Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (δ N ω ^ q)
      ∂(M N).P.toMeasure) atTop (𝓝 0) := fun q hq1 ↦ by
    have hq0 : 0 < q := by linarith
    have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 / (N : ℝ)) ^ q)) atTop (𝓝 0) := by
      have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := q)
        (Or.inr hq0.le))
      rw [Real.zero_rpow hq0.ne'] at this
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hmδ, hq q hq1, eventually_ge_atTop 1] with N h1 h2 h3
    exact zdiss_lintegral_rpow_le (hδ0 N) h1 hq0 (by positivity) h2
  refine ⟨?_, ?_⟩
  · refine zdiss_tendsto_integral (Z := fun N ω ↦ vecDot e (matVecMul (energyTensor (Mν N) (m N)
      (cube 0 (m N - 2)) ω) e)) (δ := δ) hV.1 ?_ hδ0 hmδ ?_ ?_
    · refine hMγ.mono fun N h ↦ ?_
      refine ((zdiss_continuous_quad e).measurable.comp ?_).aestronglyMeasurable
      exact (h.2.1 _ (AnomalousScaling.measurableSet_cube _ _)).const_smul
        ((volume (cube (0 : Vec d) (m N - 2))).toReal⁻¹)
    · intro N ω
      have h1 := zdiss_abs_vecDot_sub_le (energyTensor (Mν N) (m N) (cube 0 (m N - 2)) ω)
        ((volume (cube (0 : Vec d) (m N - 2))).toReal⁻¹ • Mγ N ω (cube 0 (m N - 2))) he
      have h2 := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hC0 N) (ν N) ω
      simp only [zcomp_errY, TwoLevel.latticePt_zero] at h2
      have h3 := zcomp_errB_nonneg (m N) (m N - 2, (0 : Fin d → ℤ)) (ν N) ω
      exact h1.trans (by linarith [h2, h3])
    · filter_upwards [hq 1 le_rfl] with N h
      simpa using h
  · have hmem : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2),
        cube (latticePt (n N) y) (n N) ⊆ cube 0 (m N) := fun N y hy ↦
      (gncells_cube_sub (hn N) hy).trans (gnsplit_cube_mono (by omega))
    have hYmeas : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (fun ω ↦ vecDot e
        (matVecMul (energyTensor (Mν N) (m N) (cube (latticePt (n N) y) (n N)) ω) e))
        (M N).P.toMeasure := fun N y hy ↦
      (equi_measurable_energyTensor (Mν N) (m N) (n N) (latticePt (n N) y) e (hmem N y hy)).aemeasurable
    have hbmeas : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (fun ω ↦ Book.Ch02.vecNorm
        (matVecMul (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n N) y) (n N)) ω) e))
        (M N).P.toMeasure := fun N y hy ↦
      (zdiss_continuous_vecNorm e).measurable.comp_aemeasurable
        (gndesc_aemeasurable_cubeMatrix (Mν N) (m N) 0 (AnomalousScaling.measurableSet_cube _ _)
          (hmem N y hy))
    refine zdiss_transfer (P := fun N ↦ (M N).P.toMeasure)
      (I := fun N ↦ cellIndex d (n N) (m N - 2)) (fun N ↦ finite_cellIndex d _ _)
      (Y0 := fun N y ω ↦ vecDot e (matVecMul (((volume (cube (latticePt (n N) y) (n N))).toReal)⁻¹ •
        Mγ N ω (cube (latticePt (n N) y) (n N))) e))
      (Yν := fun N y ω ↦ vecDot e (matVecMul (energyTensor (Mν N) (m N)
        (cube (latticePt (n N) y) (n N)) ω) e))
      (b0 := fun N y ω ↦ Book.Ch02.vecNorm (matVecMul
        (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) e))
      (bν := fun N y ω ↦ Book.Ch02.vecNorm (matVecMul (cubeMatrix (ν N).2 (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) e))
      (δ := δ) (c := Real.exp (-lam)) (Real.exp_pos _).le
      (fun N y ω ↦ Book.Ch02.vecNorm_nonneg _) (fun N y ω ↦ Book.Ch02.vecNorm_nonneg _)
      (fun N ω y hy ↦ ?_) (fun N ω y hy ↦ ?_) hmδ
      (Eventually.of_forall hYmeas) (Eventually.of_forall fun N y hy ↦
        continuous_abs.measurable.comp_aemeasurable
          ((hYmeas N y hy).sub (((hbmeas N y hy).pow_const 2).const_mul _)))
      (by simpa using hδq 1 le_rfl) (by simpa [Real.rpow_two] using hδq 2 (by norm_num))
      hV.2.1 (C := 2) ?_ hδ0
    · have h1 := zdiss_abs_vecDot_sub_le (energyTensor (Mν N) (m N)
        (cube (latticePt (n N) y) (n N)) ω) ((volume (cube (latticePt (n N) y) (n N))).toReal⁻¹ •
          Mγ N ω (cube (latticePt (n N) y) (n N))) he
      have h2 := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N y hy) (ν N) ω
      have h3 := zcomp_errB_nonneg (m N) (n N, y) (ν N) ω
      exact h1.trans ((le_add_of_nonneg_left h3).trans h2)
    · have h1 := zdiss_abs_vecNorm_sub_le (cubeMatrix (ν N).2 (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) (inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω) he
      have h2 := zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N y hy) (ν N) ω
      have h3 := zcomp_errY_nonneg (M N) (m N) (Mγ N) (n N, y) (ν N) ω
      exact h1.trans ((le_add_of_nonneg_right h3).trans h2)
    · have hint : ∀ᶠ N in atTop, Integrable (fun ω ↦ vecDot e (matVecMul
          (energyTensor (Mν N) (m N) (cube 0 (m N - 2)) ω) e)) (M N).P.toMeasure := by
        filter_upwards [hV.1.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0))] with N hN
        by_contra hc
        exact hN (integral_undef hc)
      filter_upwards [hint, hV.1.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with N hi hlt
      have hnn : 0 ≤ᵐ[(M N).P.toMeasure] fun ω ↦ vecDot e (matVecMul
          (energyTensor (Mν N) (m N) (cube 0 (m N - 2)) ω) e) :=
        Eventually.of_forall fun ω ↦ equi_energy_nonneg (Mν N) (m N) (m N - 2) 0 e
          (gnsplit_cube_mono (by omega)) ω
      simp_rw [equi_cellAvg_energyTensor (Mν N) (m N) (m N - 2) (n N) (by omega) (hn N) _ e]
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
      exact ENNReal.ofReal_le_ofReal hlt.le

end

end IntermittentField
