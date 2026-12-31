module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
import AZCondensed.Local.ShellA2.Product
import AZCondensed.Local.ShellA.NormSplit
import AZCondensed.Prelim.Cubes.Geometry

/-! Splitting the corrected force on the test cube. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace AZCondensed.Local

/-- Equation (7.18). Split the normalized mixed norm into the smooth product and the Poisson
correction, paying the square root of the volume ratio for restriction. -/
theorem fresh_forcing_difference_norm_split (d J : ℕ) [NeZero d] :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let q := freshComparisonWindow z x m i
    let Q := cube q.1 q.2
    let φ := freshComparisonCorrection M z x m i L hx ω η
    let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    let σ := ENNReal.ofReal (sigmaBar M L)
    let g := freshComparisonForcing M z x m i L hx ω η
    let K := ShellField.sum (Finset.Ioc L m) ω
    σ⁻¹ * Prelim.fracFullNorm L (cube x i) (fun y ↦ g y - matVecMul (K y) ξ) ≤
      (C : ℝ≥0∞) * κ * Z + C * (σ⁻¹ * Prelim.fracFullNorm L Q
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ))) := by
  obtain ⟨B, HB⟩ := fresh_harmonic_product_norm_le d
  let D := Real.sqrt ((3 : ℝ) ^ d)
  let C := max B D.toNNReal
  refine ⟨C, ?_⟩
  intro M z x m i L hLi him hx hS ω _hω η ξ _hξ q Q φ κ Z σ g K
  let S := cube x i
  let r := freshComparisonHarmonicDefect M z x m i hx ω η
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)
  let F := fun y ↦ matVecMul (K y) (harmonicCubeGrad M z m ω η y -
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y - ξ)
  have he : (fun y ↦ g y - matVecMul (K y) ξ) = F + (G : Vec d → Vec d) := by
    funext y
    let u := harmonicCubeGrad M z m ω η y -
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y
    change matVecMul (K y) u + G y - matVecMul (K y) ξ =
      matVecMul (K y) (u - ξ) + G y
    rw [sub_eq_add_neg u ξ, matVecMul_add, matVecMul_neg]
    abel
  have hSQ : S ⊆ Q := by
    dsimp [Q, q, freshComparisonWindow]
    split_ifs
    · refine (Prelim.cube_subset_cube_iff (show i ≤ i + 1 by omega) x x).2 ?_
      rw [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · exact hS
  have hsize : q.2 ≤ i + 1 := by dsimp [q, freshComparisonWindow]; split_ifs <;> omega
  have hratio : Real.sqrt ((volume Q).toReal / (volume S).toReal) ≤ D := by
    apply Real.sqrt_le_sqrt
    dsimp only [Q, S]
    rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm, ← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) hsize
  have hF : MemVectorL2 S F := by
    have hg := memVectorL2_freshComparisonForcing_on_cube M z x m i L hx hS ω η
    have hv := memVectorL2_freshSlopeForce x i L m ω ξ
    have hG := (Lp.memLp G).mono_measure (Measure.restrict_mono_set _ hSQ)
    have h := (hg.sub hv).sub hG
    rw [show g - (fun y ↦ matVecMul (K y) ξ) - (G : Vec d → Vec d) = F by
      change (fun y ↦ g y - matVecMul (K y) ξ) - (G : Vec d → Vec d) = F
      rw [he, add_sub_cancel_right]] at h
    exact h
  have hSpos : 0 < (volume S).toReal := by dsimp only [S]; rw [Prelim.volume_cube_toReal]; positivity
  have hQpos : 0 < (volume Q).toReal := by dsimp only [Q]; rw [Prelim.volume_cube_toReal]; positivity
  have hFbound := HB M J z x m i L hLi him hx hS ω η ξ
  rw [he]
  refine (mul_le_mul' le_rfl (fracFullNorm_add_restrict_le L hSQ hSpos hQpos F G hF (Lp.memLp G))).trans ?_
  rw [mul_add]
  refine add_le_add (hFbound.trans (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl)) ?_
  · exact_mod_cast (le_max_left B D.toNNReal : B ≤ C)
  · rw [mul_left_comm]
    apply mul_le_mul' _ le_rfl
    refine (ENNReal.ofReal_le_ofReal hratio).trans ?_
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    rw [show ENNReal.ofReal D = (D.toNNReal : ℝ≥0∞) by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hD]]
    exact_mod_cast (le_max_right B D.toNNReal : D.toNNReal ≤ C)

end AZCondensed.Local
