module

public import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# Quenched exponents, Step 3: the upper bound (08:300-303)

Almost surely, for all large `j`, all `k ∈ {-2, -1, 0}` (`U = □_k`, `U = A_*` or `D`) and all unit `v`,
`⨍_{Q ∈ 𝒞_{-j}(□_k)} |𝔹_Q v|² ≤ C (j+3)^{12} 3^{γj} · 9^d ‖𝓜(D)‖`: average the first line of (e.ex.as)
over the cells, and use `∑_Q 𝓜(Q) ≤ 𝓜(D)` for the positive semidefinite measure.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

theorem quenched_vecDot_smul {d : ℕ} (c : ℝ) (A : Mat d) (v : Vec d) :
    vecDot v (matVecMul (c • A) v) = c * vecDot v (matVecMul A v) := by
  simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem quenched_upper (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ m : ℝ, ∀ᶠ j : ℕ in atTop, ∀ k : ℤ, -2 ≤ k → k ≤ 0 →
        ∀ v : Vec d, vecNorm v = 1 →
          cellAvg (cellIndex d (-(j : ℤ)) k) (fun y ↦ vecNormSq (matVecMul
            (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) v)) ≤
            C * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) * m := by
  obtain ⟨C, γ₁, hC, hγ₁, H⟩ := quenched_as_B d hd cstar hc
  obtain ⟨C0, γ₂, -, hγ₂, H2⟩ := isEnergyMeasure_properties d hd cstar hc
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  have hpsd := (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1
  filter_upwards [H γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ, hpsd] with ω hω hψ
  refine ⟨9 ^ d * matrixOperatorNorm (μ ω (cube 0 0)), ?_⟩
  filter_upwards [hω, eventually_ge_atTop 2] with j hj hj2 k hk1 hk2 v hv
  set S := cellIndex d (-(j : ℤ)) k with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have hjk : -(j : ℤ) ≤ k := by omega
  have hD : MeasurableSet (cube (0 : Vec d) 0) := measurableSet_cube _ _
  set Kj : ℝ := C * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) with hKj
  have hK0 : 0 ≤ Kj := by positivity
  set m₀ : ℝ := matrixOperatorNorm (μ ω (cube 0 0)) with hm₀
  have hV : ∀ y : Fin d → ℤ, (volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal =
      ((3 : ℝ) ^ (-(j : ℤ))) ^ d := fun y ↦ TwoLevel.chain_volume_cube _ _
  set V : ℝ := ((3 : ℝ) ^ (-(j : ℤ))) ^ d with hVdef
  have hV0 : 0 < V := by positivity
  -- the energy of the cells
  have hen : ∑ y ∈ hSf.toFinset, vecDot v (matVecMul (μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) v) ≤ m₀ := by
    refine (quenched_energy_sum (μ ω) hψ (s := hSf.toFinset)
      (Q := fun y ↦ cube (latticePt (-(j : ℤ)) y) (-(j : ℤ))) ?_ (fun y _ ↦ measurableSet_cube _ _) hD
      (fun y hy ↦ (quenched_cells_subset hjk (hSf.mem_toFinset.1 hy)).trans
        (TwoLevel.chainA_cube_subset _ hk2)) v).trans ?_
    · rw [hSf.coe_toFinset]; exact quenched_cells_disjoint hjk
    · have h2 := abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq (μ ω (cube 0 0)) v
      rw [← vecNorm_sq_eq_vecNormSq, hv, one_pow, mul_one] at h2
      exact (le_abs_self _).trans h2
  have hsum : ∑ y ∈ hSf.toFinset, vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) v) ≤
      Kj * V⁻¹ * m₀ := by
    calc _ ≤ ∑ y ∈ hSf.toFinset, Kj * (V⁻¹ * vecDot v (matVecMul (μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) v)) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have h1 := hj y (quenched_cellIndex_mono hk2 (hSf.mem_toFinset.1 hy)) v
          refine h1.trans (le_of_eq ?_)
          rw [hV y, quenched_vecDot_smul]
      _ = Kj * V⁻¹ * ∑ y ∈ hSf.toFinset, vecDot v (matVecMul (μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) v) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
      _ ≤ Kj * V⁻¹ * m₀ := mul_le_mul_of_nonneg_left hen (by positivity)
  rw [quenched_cellAvg_eq hSf (fun y ↦ vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) v))]
  have hn : (S.ncard : ℝ) * V = (3 : ℝ) ^ ((d : ℤ) * k) := by
    rw [hS, TwoLevel.ncard_cellIndex_eq_pow hjk, hVdef]
    push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1
    have : ((d * (k - -(j : ℤ)).toNat : ℕ) : ℤ) = (d : ℤ) * (k + j) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; ring
    rw [this]; ring
  have hn0 : 0 < (S.ncard : ℝ) * V := by rw [hn]; positivity
  have hnc : 0 < (S.ncard : ℝ) := by
    by_contra h
    have : (S.ncard : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hn0; exact lt_irrefl _ hn0
  have h9 : (9 : ℝ) ^ d * ((3 : ℝ) ^ ((d : ℤ) * k)) ≥ 1 := by
    have : (9 : ℝ) ^ d = (3 : ℝ) ^ ((2 * d : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]; norm_num
    rw [this, ← zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) d])
  rw [div_le_iff₀ hnc]
  calc _ ≤ Kj * V⁻¹ * m₀ := hsum
    _ = Kj * m₀ * (V⁻¹) := by ring
    _ ≤ Kj * m₀ * (9 ^ d * (S.ncard : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK0 (matrixOperatorNorm_nonneg _))
        rw [inv_le_iff_one_le_mul₀ hV0, show 9 ^ d * (S.ncard : ℝ) * V = 9 ^ d * ((S.ncard : ℝ) * V) by ring, hn]
        exact h9
    _ = _ := by ring
