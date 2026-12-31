module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Exponents.Projections.Face
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Step4.ProbY
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Pressure.Energy.Compare

/-!
# The events of the two cell inequalities

Source: `sections/08-points.tex:37-41` (Step 1 of the proof of Proposition 8.1, (e.pt.cell)). Off an event of
probability at most `C 3^{-2N}` the two cell inequalities hold with the constant `A (l + 3)^{24}` in all cells of `D`
of the scales `-l`, `l ≥ N/2`, and for all unit vectors. The tail bounds of *The intermittent field* are used with `t`
proportional to `l`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- A union of events of probabilities `ncard · C exp(-t_l)` over the scales `l ≥ N/2`. -/
private theorem measure_iUnion_scales_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {C : ℝ} (hC : 0 ≤ C)
    {F : ℕ → Set Ω} (hF : ∀ l, P (F l) ≤ ((cellIndex d (-(l : ℤ)) 0).ncard : ℝ≥0∞) *
      ENNReal.ofReal (C * Real.exp (-(((d : ℝ) + 5) * Real.log 3 * (l + 1))))) (N : ℕ) :
    P (⋃ l, ⋃ (_ : N ≤ 2 * l), F l) ≤ ENNReal.ofReal (2 * C * (3 : ℝ) ^ (-(2 * (N : ℝ)))) := by
  have h1 (l : ℕ) : P (⋃ (_ : N ≤ 2 * l), F l) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * (N : ℝ))) * (1 / 3) ^ l) := by
    by_cases h : N ≤ 2 * l
    swap
    · simp [h]
    simp only [h, Set.iUnion_true]
    refine (hF l).trans ?_
    have hn : (cellIndex d (-(l : ℤ)) 0).ncard = 3 ^ (d * l) := by
      rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)]
      congr 2
      omega
    rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(((d : ℝ) + 5) * Real.log 3 * (l + 1))) = (3 : ℝ) ^ (-(((d : ℝ) + 5) * (l + 1))) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    have e2 : ((3 ^ (d * l) : ℕ) : ℝ) = (3 : ℝ) ^ ((d : ℝ) * l) := by
      rw [← Nat.cast_mul, Real.rpow_natCast]
      norm_num
    have e3 : ((1 : ℝ) / 3) ^ l = (3 : ℝ) ^ (-(l : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [e1, e2, e3, mul_left_comm, mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hC
    have h2 : (N : ℝ) ≤ 2 * l := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h1).trans ?_)
  have hs : Summable fun l : ℕ ↦ ((1 : ℝ) / 3) ^ l := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) (hs.mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ C * (3 : ℝ) ^ (-(2 * (N : ℝ))) := by positivity
  norm_num
  linarith

/-- The tail parameter is at most linear in the scale. -/
private theorem one_add_le {θ : ℝ} (hθ : 0 ≤ θ) (l : ℕ) : 1 + θ * ((l : ℝ) + 1) ≤ (1 + θ) * ((l : ℝ) + 3) := by
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

/-- The constant of the first cell inequality. -/
private theorem const_B_le {C θ : ℝ} (hθ : 0 ≤ θ) (l : ℕ) :
    4 * (C * (1 + θ * ((l : ℝ) + 1)) ^ 6) ^ 2 ≤ 4 * C ^ 2 * (1 + θ) ^ 24 * ((l : ℝ) + 3) ^ 24 := by
  have hl := Nat.cast_nonneg (α := ℝ) l
  have h0 : 1 ≤ 1 + θ * ((l : ℝ) + 1) := by nlinarith
  calc 4 * (C * (1 + θ * ((l : ℝ) + 1)) ^ 6) ^ 2 = 4 * C ^ 2 * (1 + θ * ((l : ℝ) + 1)) ^ 12 := by ring
    _ ≤ 4 * C ^ 2 * (1 + θ * ((l : ℝ) + 1)) ^ 24 := by gcongr; norm_num
    _ ≤ 4 * C ^ 2 * ((1 + θ) * ((l : ℝ) + 3)) ^ 24 := by gcongr; exact one_add_le hθ l
    _ = _ := by rw [mul_pow]; ring

/-- The constant of the second cell inequality. -/
private theorem const_Y_le {C C' θ : ℝ} (hC' : 0 ≤ C') (hθ : 0 ≤ θ) (l : ℕ) :
    C' * (C * (1 + θ * ((l : ℝ) + 1)) ^ 6) ^ 4 ≤ C' * C ^ 4 * (1 + θ) ^ 24 * ((l : ℝ) + 3) ^ 24 := by
  have hl := Nat.cast_nonneg (α := ℝ) l
  calc C' * (C * (1 + θ * ((l : ℝ) + 1)) ^ 6) ^ 4 = C' * C ^ 4 * (1 + θ * ((l : ℝ) + 1)) ^ 24 := by ring
    _ ≤ C' * C ^ 4 * ((1 + θ) * ((l : ℝ) + 3)) ^ 24 := by gcongr; exact one_add_le hθ l
    _ = _ := by rw [mul_pow]; ring

/-- The exceptional event of the first cell inequality at the scale `-l`, with the constant `K`. -/
private def badB (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (γ K : ℝ) [NeZero d] (l : ℕ) :
    Set (ℤ → ShellField d) :=
  {ω | ∃ y ∈ cellIndex d (-(l : ℤ)) 0, ∃ ξ : Vec d,
    4 * (3 : ℝ) ^ (γ * l) * K ^ 2 * vecDot ξ (matVecMul ((volume (cube (latticePt (-(l : ℤ)) y) (-(l : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(l : ℤ)) y) (-(l : ℤ)))) ξ) <
      vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(l : ℤ)) y) (-(l : ℤ)) ω) ξ)}

/-- The exceptional event of the second cell inequality at the scale `-l`, with the constants `C`, `K`. -/
private def badY (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (γ C K : ℝ) [NeZero d]
    (l : ℕ) : Set (ℤ → ShellField d) :=
  {ω | 2 ≤ l ∧ ∃ y ∈ cellIndex d (-(l : ℤ)) 0, cube (latticePt (-(l : ℤ)) y) (-(l : ℤ) + 2) ⊆ cube 0 0 ∧
    ∃ ξ : Vec d, C * (3 : ℝ) ^ (-(γ * l)) * K ^ 4 *
      cubeOscillation (cube (latticePt (-(l : ℤ)) y) (-(l : ℤ) + 2)) (-(l : ℤ) + 2) (inviscidSolution 0 ξ ω) ^ 2 <
      vecDot ξ (matVecMul ((volume (cube (latticePt (-(l : ℤ)) y) (-(l : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(l : ℤ)) y) (-(l : ℤ)))) ξ)}

/-- The density of `μ_ξ` on a cell, in the notation of the tail bounds. -/
private theorem density_eq {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (ξ c : Vec d) (n : ℤ) : slopeEnergyMeasure ξ A (cube c n) / volume (cube c n) =
      ENNReal.ofReal (vecDot ξ (matVecMul ((volume (cube c n)).toReal⁻¹ • A (cube c n)) ξ)) := by
  have hv : 0 < (volume (cube c n)).toReal := ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
  rw [slopeEnergyMeasure_apply hA ξ (measurableSet_cube _ _), ← ENNReal.ofReal_toReal (volume_cube_lt_top c n).ne,
    ← ENNReal.ofReal_div_of_pos hv, ENNReal.toReal_ofReal hv.le]
  congr 1
  simp only [vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem density_nonneg {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (ξ c : Vec d) (n : ℤ) : 0 ≤ vecDot ξ (matVecMul ((volume (cube c n)).toReal⁻¹ • A (cube c n)) ξ) := by
  have h := ((hA _ (measurableSet_cube c n)).smul
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume (cube c n))))).dotProduct_mulVec_nonneg ξ
  simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using h

private theorem mem_index {l : ℕ} {z : Fin d → ℤ} (hz : cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0) :
    z ∈ cellIndex d (-(l : ℤ)) 0 := by
  rw [mem_cellIndex_iff_cube]
  refine hz ?_
  rw [Dimension.cube_eq_ball]
  exact Metric.mem_ball_self (by positivity)

/-- The first cell inequality off its exceptional event. -/
private theorem grad_le_of_notMem [NeZero d] {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} {γ K A' : ℝ} {l : ℕ}
    {ω : ℤ → ShellField d} (hpsd : ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    (h : ω ∉ badB μ γ K l) (hA' : 0 ≤ A') (hK : 4 * K ^ 2 ≤ A') (ξ : Vec d) (z : Fin d → ℤ)
    (hz : cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0) :
    ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) (inviscidSolution 0 ξ ω))) ≤
      ENNReal.ofReal (A' * (3 : ℝ) ^ (γ * l)) * (slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
        volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)))) := by
  have h' : vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ω) ξ) ≤ _ :=
    not_lt.1 fun hlt ↦ h ⟨z, mem_index hz, ξ, hlt⟩
  rw [exosc_faceGrad_inviscid ξ (exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) hlin ξ), density_eq hpsd,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h'.trans (mul_le_mul_of_nonneg_right ?_ (density_nonneg hpsd _ _ _)))
  calc 4 * (3 : ℝ) ^ (γ * l) * K ^ 2 = 4 * K ^ 2 * (3 : ℝ) ^ (γ * l) := by ring
    _ ≤ _ := by gcongr

/-- The second cell inequality off its exceptional event. -/
private theorem mass_le_of_notMem [NeZero d] {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} {γ C K A' : ℝ} {l : ℕ}
    {ω : ℤ → ShellField d} (hpsd : ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (h : ω ∉ badY μ γ C K l) (hl : 2 ≤ l) (hA' : 0 ≤ A') (hK : C * K ^ 4 ≤ A') (ξ : Vec d) (z : Fin d → ℤ)
    (hz : cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2) ⊆ cube 0 0) :
    slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
        volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) ≤
      ENNReal.ofReal (A' * (3 : ℝ) ^ (-(γ * l))) * ENNReal.ofReal
        (cubeOscillation (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2)) (-(l : ℤ) + 2)
          (inviscidSolution 0 ξ ω)) ^ (2 : ℝ) := by
  have hz' : cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 :=
    (TwoLevel.chainA_cube_subset _ (by omega)).trans hz
  have h' : vecDot ξ (matVecMul ((volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)))).toReal⁻¹ •
        μ ω (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)))) ξ) ≤ _ :=
    not_lt.1 fun hlt ↦ h ⟨hl, z, mem_index hz', hz, ξ, hlt⟩
  rw [density_eq hpsd, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (exosc_cubeOscillation_nonneg _ _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  calc C * (3 : ℝ) ^ (-(γ * l)) * K ^ 4 = C * K ^ 4 * (3 : ℝ) ^ (-(γ * l)) := by ring
    _ ≤ _ := by gcongr

/-- **The events of the cell inequalities.** -/
theorem exists_bad_events (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ A C γ₀ : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∃ B : ℕ → Set (ℤ → ShellField d),
        (∀ N, M.P.toMeasure (B N) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * (N : ℝ))))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ N : ℕ, 3 ≤ N → ω ∉ B N → ∀ ξ : Vec d,
          (∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
            ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) (inviscidSolution 0 ξ ω))) ≤
              ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
                (slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
                  volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) ∧
          ∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2) ⊆ cube 0 0 →
            slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) /
                volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) ≤
              ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * l))) * ENNReal.ofReal
                (cubeOscillation (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2)) (-(l : ℤ) + 2)
                  (inviscidSolution 0 ξ ω)) ^ (2 : ℝ) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H₁⟩ := quenched_prob_B d hd cstar hc
  obtain ⟨C₂, C₃, γ₂, hC₂, hC₃, hγ₂, H₂⟩ := quenched_prob_Y d hd cstar hc
  obtain ⟨γ₃, hγ₃, H₃⟩ := ivlim_ae_inviscidSolution d hd cstar hc.1
  obtain ⟨γ₄, hγ₄, H₄⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hc
  set θ : ℝ := ((d : ℝ) + 5) * Real.log 3 with hθd
  have hlog : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hθ1 : 1 ≤ θ := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hθ : 0 ≤ θ := by linarith
  set A : ℝ := max (4 * C₁ ^ 2 * (1 + θ) ^ 24) (C₃ * C₂ ^ 4 * (1 + θ) ^ 24) with hA
  have hA0 : 0 ≤ A := le_max_of_le_left (by positivity)
  refine ⟨A, 2 * C₁ + 2 * C₂, min (min γ₁ γ₂) (min γ₃ γ₄), hA0, by positivity,
    lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  have ht (l : ℕ) : 1 ≤ θ * ((l : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hP₁ (l : ℕ) : M.P.toMeasure (badB μ γ (C₁ * (1 + θ * ((l : ℝ) + 1)) ^ 6) l) ≤ _ :=
    H₁ γ hγ hle1 M hM hrot μ hμ l _ (ht l)
  have hP₂ (l : ℕ) : M.P.toMeasure (badY μ γ C₃ (C₂ * (1 + θ * ((l : ℝ) + 1)) ^ 6) l) ≤
      ((cellIndex d (-(l : ℤ)) 0).ncard : ℝ≥0∞) * ENNReal.ofReal (C₂ * Real.exp (-(θ * ((l : ℝ) + 1)))) := by
    by_cases hl : 2 ≤ l
    · exact (measure_mono fun ω hω ↦ hω.2).trans (H₂ γ hγ hle2 M hM hrot μ hμ l _ hl (ht l))
    · simp [badY, hl]
  refine ⟨fun N ↦ (⋃ l : ℕ, ⋃ (_ : N ≤ 2 * l), badB μ γ (C₁ * (1 + θ * ((l : ℝ) + 1)) ^ 6) l) ∪
    ⋃ l : ℕ, ⋃ (_ : N ≤ 2 * l), badY μ γ C₃ (C₂ * (1 + θ * ((l : ℝ) + 1)) ^ 6) l, fun N ↦ ?_, ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add (measure_iUnion_scales_le M.P.toMeasure hC₁.le hP₁ N)
      (measure_iUnion_scales_le M.P.toMeasure hC₂.le hP₂ N)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  obtain ⟨α, -, H₃⟩ := H₃ γ hγ hle3
  filter_upwards [(H₃ M hM hrot).2, H₄ γ hγ hle4 M hM hrot μ hμ] with ω hlin hF N hN hB ξ
  obtain ⟨hpsd, -⟩ := hF
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hB
  refine ⟨fun l hl ↦ grad_le_of_notMem hpsd (hlin 0) (hB.1 l hl) (by positivity) ((const_B_le hθ l).trans ?_) ξ,
    fun l hl ↦ mass_le_of_notMem hpsd (hB.2 l hl) (by omega) (by positivity) ((const_Y_le hC₃.le hθ l).trans ?_) ξ⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ScalarMultifractal.Points
