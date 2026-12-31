module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Ext.Energy.Trace
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Second.Pass2.Sphere
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Zero.Dissipation.Sandwich
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# The total energy by boundary-null tiling (08:249–250, `(e.ex.total)`, second assertion)

The cells of `𝒞_{-N}(A_*)` tile `A_*` up to their faces, which are `𝓜`-null almost surely (Theorem 3.1(d)):
`ξ·𝓜(A_*)ξ = ∑_Q ξ·𝓜(Q)ξ` (`exenergy_tiling`, `exenergy_ae_tiling`), hence
`𝒟_1(N) = 𝔼 tr 𝓜(A_*) / (d |A_*|)` for every `N ≥ 2` (`exenergy_dissipation_one`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField.Dimension
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- **Tiling of `A_*` by the cells of `𝒞_{-N}(A_*)`**, for a positive semidefinite vector measure whose cell
faces are null: `ξ·𝓜(A_*)ξ = ∑_Q ξ·𝓜(Q)ξ`. -/
private theorem exenergy_tiling (μ : VectorMeasure (Vec d) (Mat d)) (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    {N : ℤ} (hN : 2 ≤ N)
    (hfr : ∀ y ∈ cellIndex d (-N) (-2), μ (frontier (cube (latticePt (-N) y) (-N))) = 0) (ξ : Vec d) :
    vecDot ξ (matVecMul (μ (cube 0 (-2))) ξ) =
      ∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset,
        vecDot ξ (matVecMul (μ (cube (latticePt (-N) y) (-N))) ξ) := by
  set F := (finite_cellIndex d (-N) (-2)).toFinset with hF
  set Q : (Fin d → ℤ) → Set (Vec d) := fun y ↦ cube (latticePt (-N) y) (-N) with hQ
  have hle : -N ≤ -2 := by omega
  obtain ⟨m, hfin, hm⟩ := quenched_psd_measure μ hpsd ξ
  have hmQ : ∀ E, MeasurableSet E → m E = ENNReal.ofReal (vecDot ξ (matVecMul (μ E) ξ)) := hm
  have hq : ∀ E, MeasurableSet E → vecDot ξ (matVecMul (μ E) ξ) = (m E).toReal := fun E hE ↦ by
    rw [hmQ E hE, ENNReal.toReal_ofReal (extwo_quad_nonneg (hpsd E hE) ξ)]
  have hU : MeasurableSet (⋃ y ∈ F, Q y) := Finset.measurableSet_biUnion F fun y _ ↦ measurableSet_cube _ _
  have hsub : (⋃ y ∈ F, Q y) ⊆ cube (0 : Vec d) (-2) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    exact (quenched_cells_subset hle ((finite_cellIndex d _ _).mem_toFinset.1 hy)) |> fun h ↦ by
      simpa [latticePt] using h hxy
  have hS0 : m (cube (0 : Vec d) (-2) \ ⋃ y ∈ F, Q y) = 0 := by
    refine measure_mono_null ?_ (measure_biUnion_null_iff F.countable_toSet |>.2 fun y hy ↦ ?_ :
      m (⋃ y ∈ (F : Set (Fin d → ℤ)), frontier (Q y)) = 0)
    · have := zdiss_sdiff_subset_frontier (0 : Vec d) (n := -2) (n' := -N) hle
      simp only [dpairIdx, dpairQ, zero_add, hF] at this ⊢
      simpa using this
    · rw [hmQ _ isClosed_frontier.measurableSet, hfr y ((finite_cellIndex d _ _).mem_toFinset.1 hy)]
      simp [vecDot, matVecMul]
  have hdisj : Set.PairwiseDisjoint (↑F) Q := by
    rw [hF, (finite_cellIndex d _ _).coe_toFinset]
    simpa [hQ] using quenched_cells_disjoint (d := d) hle
  have hA : MeasurableSet (cube (0 : Vec d) (-2)) := measurableSet_cube _ _
  have h1 : m (cube (0 : Vec d) (-2)) = ∑ y ∈ F, m (Q y) := by
    have h := measure_add_sdiff (μ := m) hU.nullMeasurableSet (cube (0 : Vec d) (-2))
    rw [hS0, add_zero, Set.union_eq_self_of_subset_left hsub] at h
    rw [← h, measure_biUnion_finset hdisj fun y _ ↦ measurableSet_cube _ _]
  rw [hq _ hA, h1, ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _]
  exact Finset.sum_congr rfl fun y _ ↦ (hq _ (measurableSet_cube _ _)).symm

/-- Almost surely, the tiling of `A_*` by the cells of `𝒞_{-N}(A_*)` holds for all `ξ`. -/
private theorem exenergy_ae_tiling (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℤ), 2 ≤ N → ∀ᵐ ω ∂M.P.toMeasure, (∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧ ∀ ξ : Vec d,
        vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) =
          ∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset,
            vecDot ξ (matVecMul (μ ω (cube (latticePt (-N) y) (-N))) ξ) := by
  obtain ⟨C0, γ₀, -, hγ₀, H⟩ := isEnergyMeasure_properties d hd cstar hc
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot μ hμ N hN ↦ ?_⟩
  obtain ⟨hpsd, hfr, -⟩ := H γ hγ hle M hM hrot μ hμ
  have hle2 : -N ≤ -2 := by omega
  have hcells : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cellIndex d (-N) (-2),
      μ ω (frontier (cube (latticePt (-N) y) (-N))) = 0 := by
    refine (ae_ball_iff (finite_cellIndex d _ _).countable).2 fun y hy ↦ ?_
    have hsub : cube (latticePt (-N) y) (-N) ⊆ cube 0 0 :=
      (quenched_cells_subset hle2 hy).trans (TwoLevel.chainA_cube_subset _ (by omega))
    rw [cube_eq_ball] at hsub ⊢
    exact (hfr _ _ (by positivity) (hsub.trans subset_closure)).2
  filter_upwards [hpsd, hcells] with ω hω hfω
  exact ⟨hω, exenergy_tiling (μ ω) hω hN hfω⟩

/-- `∑_Q tr 𝓜(Q) = tr 𝓜(A_*)` from the tiling. -/
private theorem exenergy_tiling_trace (μ : VectorMeasure (Vec d) (Mat d)) {N : ℤ}
    (h : ∀ ξ : Vec d, vecDot ξ (matVecMul (μ (cube 0 (-2))) ξ) =
      ∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset,
        vecDot ξ (matVecMul (μ (cube (latticePt (-N) y) (-N))) ξ)) :
    Matrix.trace (μ (cube 0 (-2))) =
      ∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset, Matrix.trace (μ (cube (latticePt (-N) y) (-N))) := by
  simp_rw [exenergy_trace_eq, h]
  exact Finset.sum_comm

/-- **(e.ex.total), second assertion.** `𝒟_1(N) = 𝔼 tr 𝓜(A_*) / (d |A_*|)` for every `N ≥ 2`. -/
theorem exenergy_dissipation_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℤ) (hN : 2 ≤ N), dissipationMoment M μ 1 N hN =
        ∫⁻ ω, ENNReal.ofReal (Matrix.trace (μ ω (cube 0 (-2))) /
          (d * (volume (cube (0 : Vec d) (-2))).toReal)) ∂M.P.toMeasure := by
  obtain ⟨γ₀, h0, H⟩ := exenergy_ae_tiling d hd cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle M hM hrot μ hμ N hN ↦ ?_⟩
  unfold dissipationMoment
  refine lintegral_congr_ae ?_
  filter_upwards [H γ hγ hle M hM hrot μ hμ N hN] with ω hω
  congr 1
  set S := cellIndex d (-N) (-2) with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have hjk : -N ≤ -2 := by omega
  set V : ℝ := ((3 : ℝ) ^ (-N)) ^ d with hV
  have hV0 : 0 < V := by positivity
  have hcell : ∀ y : Fin d → ℤ, (volume (cube (latticePt (-N) y) (-N))).toReal = V := fun y ↦
    TwoLevel.chain_volume_cube _ _
  have hint : ∀ y : Fin d → ℤ, ∫ ξ : USphere d, vecDot (WithLp.ofLp ξ.1) (matVecMul
      ((volume (cube (latticePt (-N) y) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) y) (-N)))
        (WithLp.ofLp ξ.1)) ^ (1 : ℝ) ∂sphereProb d =
      V⁻¹ * Matrix.trace (μ ω (cube (latticePt (-N) y) (-N))) / d := fun y ↦ by
    simp only [Real.rpow_one, extwo_sphere_quad (Nat.pos_of_neZero d), hcell, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hint]
  have hn : (S.ncard : ℝ) * V = ((3 : ℝ) ^ (-2 : ℤ)) ^ d := by
    rw [hS, TwoLevel.ncard_cellIndex_eq_pow hjk, hV]
    push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1
    have : ((d * (-2 - -N).toNat : ℕ) : ℤ) = (d : ℤ) * (N - 2) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; ring
    rw [this]; ring
  have hnc : 0 < (S.ncard : ℝ) := by
    by_contra h
    have : (S.ncard : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hn
    have : (0 : ℝ) < ((3 : ℝ) ^ (-2 : ℤ)) ^ d := by positivity
    exact this.ne hn
  rw [quenched_cellAvg_eq hSf (fun y ↦ V⁻¹ * Matrix.trace (μ ω (cube (latticePt (-N) y) (-N))) / d),
    exenergy_tiling_trace (μ ω) hω.2, TwoLevel.chain_volume_cube, ← hn, ← Finset.sum_div, ← Finset.mul_sum]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp

end IntermittentField
