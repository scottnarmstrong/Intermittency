module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.Trace
import QuenchedIntermittency.Ext.UpdB.LocalDim.CellMass
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Oscillation.Recursion.Iterate
import ScalarMultifractal.Oscillation.Recursion.Neighbour

/-!
# Power sums of the energy masses of the cells near a compact set, one slope

`sections/07-levels.tex:18-23` (proof of Lemma 7.1). The mass `μ_ξ(Q)` of a cell of scale `-N` is at most
`C (N+3)^24 3^{-(d+γ)N} M(9Q; u_ξ)^2` (*Quenched intermittency*, `qidim_cell_mass_le_oscillation`). The mean of the
sum of the powers `M(9Q; u_ξ)^{2b}` over the cells `Q` which meet `K` is bounded by the oscillation moment near `K` at
the depth `N - 2` (`sum_oscillation_le_oscMoment`) and so by the structure function (`exists_oscMoment_le`). Markov's
inequality and the Borel-Cantelli lemma give the almost sure bound.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal

namespace ScalarMultifractal.Levels.Upper

variable {d : ℕ}

/-- The enlargement of a cell of scale `-(j+2)` which meets `K` is near `K`. -/
private theorem enlarged_subset_cthickening {K : Set (Vec d)} {δ : ℝ} {j : ℕ} (hj : 5 * (3 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ δ)
    {y : Fin d → ℤ} (hy : (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ)) ∩ K).Nonempty) :
    cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ)) ⊆ Metric.cthickening δ K := by
  obtain ⟨x, hx, hxK⟩ := hy
  intro z hz
  rw [Dimension.cube_eq_ball, Metric.mem_ball] at hx hz
  have h9 : (3 : ℝ) ^ (-(j : ℤ)) = 9 * (3 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) := by
    rw [show -(j : ℤ) = 2 + -((j + 2 : ℕ) : ℤ) by omega, zpow_add₀ (by norm_num)]
    norm_num
  refine Metric.mem_cthickening_of_dist_le z x δ K hxK ?_
  have := dist_triangle_right z x (latticePt (-((j + 2 : ℕ) : ℤ)) y)
  rw [h9] at hz
  linarith

/-- The power of a mass which is bounded by the square of an oscillation. -/
private theorem ofReal_rpow_le_of_le_sq {m D n E o b : ℝ} {c : Vec d} {N : ℕ} (hb : 0 < b) (hD : 0 ≤ D) (hn : 0 < n)
    (ho : 0 ≤ o) (h : m ≤ D * n ^ 24 * (3 : ℝ) ^ (-(E * N)) * o ^ 2) :
    ENNReal.ofReal m ^ b ≤ ENNReal.ofReal (D ^ b * n ^ (24 * b) * (3 : ℝ) ^ (-((E * b - d) * N))) *
      (volume (cube c (-(N : ℤ))) * ENNReal.ofReal o ^ (2 * b)) := by
  have hn24 : 0 ≤ n ^ 24 := by positivity
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hb.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hb.le, ENNReal.ofReal_rpow_of_nonneg ho (by positivity),
    Cells.volume_cube_eq_ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hD hn24, ← Real.rpow_natCast n 24, ← Real.rpow_mul hn.le, ← Real.rpow_mul h3.le,
    ← Real.rpow_natCast o 2, ← Real.rpow_mul ho]
  have e : (3 : ℝ) ^ (-(E * N) * b) = (3 : ℝ) ^ (-((E * b - d) * N)) * (3 : ℝ) ^ ((d : ℝ) * ((-(N : ℤ) : ℤ) : ℝ)) := by
    rw [← Real.rpow_add h3]
    congr 1
    push_cast
    ring
  rw [e]
  push_cast
  ring

/-- **The mean of the oscillation sums** on the enlargements of the cells which meet `K`, `sections/07-levels.tex:18-23`. -/
private theorem exists_lintegral_sum_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
      ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      (∀ y ∈ cellsNear (j + 2) K, cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ)) ⊆ cube 0 0) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p ∈ Set.Icc 1 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∑ y ∈ (finite_cellsNear (j + 2) K).toFinset,
          volume (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ))) *
            ENNReal.ofReal (cubeOscillation (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ))) (-(j : ℤ))
              (inviscidSolution 0 ξ ω)) ^ p
        AEMeasurable F M.P.toMeasure ∧
        ∫⁻ ω, F ω ∂M.P.toMeasure ≤ ENNReal.ofReal ((6 ^ d) ^ p * (C * (((j + 2 : ℕ) : ℝ) + 3) ^ C)) *
          inviscidStructureFn M e' p ((j + 2 : ℕ) : ℤ) (by omega) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_oscMoment_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_aemeasurable_ediam d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, H₃⟩ := QuenchedIntermittency.order_aemeasurable_oscillation d hd cstar hcstar.1
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle K hK hKD ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open (cube_isDomain (0 : Vec d) 0).1 hKD
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ hle.1 _ hK.cthickening hδK
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 5 by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine ⟨C, hC, r, fun j hj ↦ ?_⟩
  have hj5 : 5 * (3 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ δ := by
    have h : (3 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (3 : ℝ)⁻¹ ^ r := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hsub (y) (hy : y ∈ cellsNear (j + 2) K) :
      cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ)) ⊆ Metric.cthickening δ K := enlarged_subset_cthickening hj5 hy.2
  refine ⟨fun y hy ↦ (hsub y hy).trans hδK, fun M hM hrot ξ hξ p hp e' he' ↦ ?_⟩
  intro F
  constructor
  · refine Finset.aemeasurable_fun_sum _ fun y hy ↦ (((H₃ γ hγ hle.2.2 M hM hrot ξ _ _ ?_).ennreal_ofReal).pow_const p).const_mul _
    exact (hsub y ((finite_cellsNear _ _).mem_toFinset.1 hy)).trans hδK
  · have h := sum_oscillation_le_oscMoment M ξ hp.1 (H₂ γ hγ hle.2.1 M hM hrot ξ) (m := j + 2) (m' := j)
      (l := -((j + 2 : ℕ) : ℤ)) (by omega) (by omega) (K := Metric.cthickening δ K) (finite_cellsNear (j + 2) K).toFinset id
      (fun y _ i ↦ by
        change |(3 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) * (y i : ℝ) - _| ≤ _
        rw [id, sub_self, abs_zero]
        positivity)
      (fun y hy ↦ by
        have := hsub y ((finite_cellsNear _ _).mem_toFinset.1 hy)
        exact ⟨this.trans hδK, this⟩)
      (fun y ↦ volume (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ)))) (A := 1) (fun y _ ↦ by rw [one_mul])
    refine h.trans ((mul_le_mul' le_rfl (H₁ M hM hrot ξ hξ p hp e' he' j (j + 2) (by omega) (by omega))).trans_eq ?_)
    rw [one_mul, ← mul_assoc, ENNReal.ofReal_mul (p := (6 ^ d) ^ p) (by positivity), ← ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **The power sums of the masses near a compact set**, for one slope and one order (`sections/07-levels.tex:18-23`):
if `x` is the exponent of `𝒮⁰_{2b}(N)`, then almost surely, for every `t < (d + γ) b - d - x` and all large `N`, the sum
of `μ_ξ(Q)^b` over the cells of scale `-N` which meet `K` is at most `3^{-tN}`. -/
theorem exists_ae_sum_mass_rpow_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ b : ℝ, 2 * b ∈ Set.Icc 1 P →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        (∀ k : ℕ, 0 < inviscidStructureFn M e' (2 * b) (k + 2) (by omega) ∧
          inviscidStructureFn M e' (2 * b) (k + 2) (by omega) < ⊤) →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * b) (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) → ∀ t : ℝ, t < (d + γ) * b - d - x →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∑ y ∈ (finite_cellsNear N K).toFinset,
          ENNReal.ofReal (vecDot ξ (matVecMul (μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ)) ^ b ≤
            ENNReal.ofReal ((3 : ℝ) ^ (-(t * N))) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_lintegral_sum_le d hd cstar hcstar P hP
  obtain ⟨γ₂, C₂, hγ₂, hC₂, H₂⟩ := QuenchedIntermittency.qidim_cell_mass_le_oscillation d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot μ hμ K hK hKD ξ hξ b hb e' he' x hS hx t ht ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C, hC, j₀, H₁⟩ := H₁ γ hγ hle.1 K hK hKD
  have hb0 : 0 < b := by linarith [hb.1]
  set ε := (d + γ) * b - d - x - t with hε
  have hε0 : 0 < ε := by linarith
  let F (j : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ := ∑ y ∈ (finite_cellsNear (j + 2) K).toFinset,
    volume (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ))) *
      ENNReal.ofReal (cubeOscillation (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ))) (-(j : ℤ))
        (inviscidSolution 0 ξ ω)) ^ (2 * b)
  have hFtop (j : ℕ) (ω) : F j ω ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ ↦
    ENNReal.mul_ne_top (volume_cube_lt_top _ _).ne (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have key : ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, (F (N - 2) ω).toReal ≤ (3 : ℝ) ^ ((N : ℝ) * (x + ε / 2)) := by
    refine quenched_ae_eventually_le M.P.toMeasure (X := fun N ω ↦ (F (N - 2) ω).toReal) ?_ x (by positivity) ?_
    · filter_upwards [eventually_ge_atTop (j₀ + 2)] with N hN
      exact ((H₁ (N - 2) (by omega)).2 M hM hrot ξ hξ (2 * b) hb e' he').1.ennreal_toReal
    · have h2 := (tendsto_sub_atTop_nat 2).eventually
        (hx.eventually (gt_mem_nhds (show x < x + ε / 8 by linarith)))
      filter_upwards [h2, quenched_poly_le_exp ((6 ^ d) ^ (2 * b) * C) C (ε / 8) (by linarith),
        eventually_ge_atTop (j₀ + 2)] with N h2 h3 hN
      obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
      simp only [Nat.add_sub_cancel] at h2 ⊢
      simp only [ENNReal.ofReal_toReal (hFtop j _)]
      refine ((H₁ j (by omega)).2 M hM hrot ξ hξ (2 * b) hb e' he').2.trans ?_
      have h4 : inviscidStructureFn M e' (2 * b) ((j + 2 : ℕ) : ℤ) (by omega) ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((x + ε / 8) * ((j : ℝ) + 2))) := by
        refine (ENNReal.le_ofReal_iff_toReal_le (hS j).2.ne (by positivity)).2 ?_
        exact ((Real.logb_lt_iff_lt_rpow (by norm_num) (ENNReal.toReal_pos (hS j).1.ne' (hS j).2.ne)).1
          ((div_lt_iff₀ (by positivity)).1 h2)).le
      rw [mul_assoc] at h3
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) h4).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
  filter_upwards [key, (H₂ γ hγ hle.2 M hM hrot μ hμ).mono fun _ h ↦ h.2] with ω hF hm
  filter_upwards [hF, hm, quenched_poly_le_exp ((81 * C₂) ^ b) (24 * b) (ε / 2) (by linarith),
    eventually_ge_atTop (j₀ + 2)] with N hF hm hpoly hN
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hF
  have hj2 : 2 - ((j + 2 : ℕ) : ℤ) = -(j : ℤ) := by omega
  set A := (81 * C₂) ^ b * (((j + 2 : ℕ) : ℝ) + 3) ^ (24 * b) * (3 : ℝ) ^ (-(((d + γ) * b - d) * (j + 2 : ℕ))) with hA
  have hcell (y) (hy : y ∈ (finite_cellsNear (j + 2) K).toFinset) :
      ENNReal.ofReal (vecDot ξ (matVecMul (μ ω (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ)))) ξ)) ^ b ≤
        ENNReal.ofReal A * (volume (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-((j + 2 : ℕ) : ℤ))) *
          ENNReal.ofReal (cubeOscillation (cube (latticePt (-((j + 2 : ℕ) : ℤ)) y) (-(j : ℤ))) (-(j : ℤ))
            (inviscidSolution 0 ξ ω)) ^ (2 * b)) := by
    rw [Set.Finite.mem_toFinset] at hy
    have h := hm y hy.1 (by rw [hj2]; exact (H₁ j (by omega)).1 y hy) ξ
    simp only [hj2] at h
    refine ofReal_rpow_le_of_le_sq hb0 (by positivity) (by positivity)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (h.trans_eq ?_)
    rw [cubeOscillation, mul_pow]
    have e : (3 : ℝ) ^ (-((d : ℝ) + γ - 2) * ((j + 2 : ℕ) : ℝ)) =
        81 * (3 : ℝ) ^ (-((d + γ) * ((j + 2 : ℕ) : ℝ))) * ((3 : ℝ) ^ (-(-(j : ℤ)))) ^ 2 := by
      rw [neg_neg, zpow_natCast, ← pow_mul, ← Real.rpow_natCast 3 (j * 2), show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  have hF' : F j ω ≤ ENNReal.ofReal ((3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * (x + ε / 2))) :=
    (ENNReal.le_ofReal_iff_toReal_le (hFtop j ω) (by positivity)).2 hF
  have hA' : A ≤ (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * (ε / 2)) * (3 : ℝ) ^ (-(((d + γ) * b - d) * (j + 2 : ℕ))) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hA') hF').trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 2
  rw [hε]
  ring

end ScalarMultifractal.Levels.Upper
