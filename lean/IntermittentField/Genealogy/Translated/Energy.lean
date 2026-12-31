module

public import IntermittentField.Genealogy.Translated.Cell
public import IntermittentField.Genealogy.Translated.Polar
public import IntermittentField.Frozen.tendsto_dissipation_equipartition
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average

/-! # (e.gen.energy): the energy tensor of the cell is `e^{-λ} 𝔹ᵗ𝔹` (`06:100-102`)

The second limit of `tendsto_dissipation_equipartition` (Corollary 3.9(a)), polarized over the directions
`e_a`, `(e_a ± e_b)/√2` (`gncells_norm_le`), and the point law of density at most `K`
(`gncells_lintegral_cell`) give `E |𝕐_{Q} - e^{-λ} 𝔹_Qᵗ 𝔹_Q| → 0`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- **(e.gen.energy)** for one cell: `E |𝕐_{Q} - e^{-λ} 𝔹_Qᵗ 𝔹_Q| → 0` for the cell `Q` of scale `n N` of the
point `u + r N`, `u ∼ μ N`. -/
theorem gncells_energy_l1 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    {K : ℝ} (hK : 0 ≤ K) (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube (0 : Vec d) (m N - 2)))
    (r : ℕ → Vec d) (hr : ∀ N, ∀ᵐ u ∂μ N, u + r N ∈ cube (0 : Vec d) (m N - 2)) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal ‖energyTensor (M N) (m N)
        (cube (latticePt (n N) (cellOf (n N) (p.1 + r N))) (n N)) p.2 -
      Real.exp (-lam) • ((cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) (cellOf (n N) (p.1 + r N))) (n N)) p.2).transpose *
        cubeMatrix (M N).nu_pos (m N) 0
          (cube (latticePt (n N) (cellOf (n N) (p.1 + r N))) (n N)) p.2)‖
      ∂(μ N).prod (M N).P.toMeasure) atTop (𝓝 0) := by
  have hne : NeZero d := ⟨by omega⟩
  -- the directional error at the cell `y`
  set ε : ℕ → Fin d × Fin d × Bool → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N ι y ω ↦
    |vecDot (gncellsDir ι.1 ι.2.1 ι.2.2) (matVecMul (energyTensor (M N) (m N)
        (cube (latticePt (n N) y) (n N)) ω) (gncellsDir ι.1 ι.2.1 ι.2.2)) -
      Real.exp (-lam) * vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) (gncellsDir ι.1 ι.2.1 ι.2.2)) ^ 2| with hε
  have hmeas : ∀ N ι, ∀ y ∈ cellIndex d (n N) (m N), AEMeasurable (ε N ι y) (M N).P.toMeasure :=
    fun N ι y hy ↦ by
      have hsub := gncells_cube_sub (by linarith [hn N]) hy
      have hQ := (equi_measurable_energyTensor (M N) (m N) (n N) (latticePt (n N) y)
        (gncellsDir ι.1 ι.2.1 ι.2.2) hsub).aemeasurable (μ := (M N).P.toMeasure)
      have hB := gndesc_aemeasurable_cubeMatrix (M N) (m N) 0 (gnsplit_measurableSet_cube _ _) hsub
      have hG : Measurable fun B : Mat d ↦ vecNorm (matVecMul B (gncellsDir ι.1 ι.2.1 ι.2.2)) ^ 2 := by
        simp only [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot, matVecMul]; fun_prop
      exact continuous_abs.measurable.comp_aemeasurable (hQ.sub ((hG.comp_aemeasurable hB).const_mul _))
  have hι : ∀ ι : Fin d × Fin d × Bool, Tendsto (fun N ↦ ∫⁻ p, ENNReal.ofReal
      (ε N ι (cellOf (n N) (p.1 + r N)) p.2) ∂(μ N).prod (M N).P.toMeasure) atTop (𝓝 0) := fun ι ↦ by
    have h0 := (tendsto_dissipation_equipartition d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam
      hlam hlim (gncellsDir ι.1 ι.2.1 ι.2.2) (gncells_vecNorm_dir _ _ _)).2.1
    have h1 : Tendsto (fun N ↦ ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
        fun y ↦ ε N ι y ω) ∂(M N).P.toMeasure) atTop (𝓝 (ENNReal.ofReal K * 0)) :=
      ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun N ↦ ?_
    have := hμ N
    exact gncells_lintegral_cell (M N) hK (hn N) (hdens N) (r N) (hr N) (ε N ι)
      (fun y hy ↦ hmeas N ι y (gncells_cellIndex_mono (hn N) hy)) fun _ _ ↦ abs_nonneg _
  have hsum := tendsto_finsetSum Finset.univ fun ι _ ↦ hι ι
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) fun N ↦ ?_
  have := hμ N
  calc _ ≤ ∫⁻ p, ∑ ι : Fin d × Fin d × Bool, ENNReal.ofReal
        (ε N ι (cellOf (n N) (p.1 + r N)) p.2) ∂(μ N).prod (M N).P.toMeasure := by
        refine lintegral_mono fun p ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal (gncells_norm_le _ _
          (gncells_energyTensor_symm (M N) (m N) _ p.2) _)
    _ = _ := lintegral_finsetSum' _ fun ι _ ↦ ?_
  exact (gncells_aemeasurable_cell (M N) (hn N) (r N) (hr N) (ε N ι) (hmeas N ι)).ennreal_ofReal

end IntermittentField
