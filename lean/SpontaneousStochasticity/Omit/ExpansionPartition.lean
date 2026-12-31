module

public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Dirmean.PatchTest
import SpontaneousStochasticity.Dirmean.CellTiling

/-! # Localizing the expansion pairing on the cutoff lattice -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory PairingScaling Dirmean Interfaces.Dirmean
open scoped ENNReal

private theorem omission_patch_inside {d : ℕ} {m k : ℤ} (hk : 3 ≤ k) {z : Vec d}
    (hz : (openCube z ((3 : ℝ) ^ m) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (m + k))).Nonempty) :
    openCube z ((3 : ℝ) ^ (m + 2)) ⊆ openCube 0 ((3 : ℝ) ^ (m + k + 1)) := by
  obtain ⟨y, hy, hy'⟩ := hz
  have hscale : 9 * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + k) := by
    rw [mul_comm, ← show (3 : ℝ) ^ (m + 2) = 3 ^ m * 9 by rw [zpow_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : (3 : ℝ) ^ (m + k + 1) = 3 ^ (m + k) * 3 := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  intro x hx i hi
  have hyi := hy i hi
  have hyi' := hy' i hi
  have hxi := hx i hi
  change z i - (3 : ℝ) ^ m / 2 < y i ∧ y i < z i + (3 : ℝ) ^ m / 2 at hyi
  change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < y i ∧
    y i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hyi'
  change z i - (3 : ℝ) ^ (m + 2) / 2 < x i ∧ x i < z i + (3 : ℝ) ^ (m + 2) / 2 at hxi
  change 0 - (3 : ℝ) ^ (m + k + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + k + 1) / 2
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at hxi
  rw [he]
  exact ⟨by linarith only [hyi.2, hyi'.1, hxi.1, hscale, hpos],
    by linarith only [hyi.1, hyi'.2, hxi.2, hscale, hpos]⟩

private theorem omission_patch_test_smul {d : ℕ} (m : ℤ)
    {a : ℝ} (ha : 0 ≤ a) {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    pairingTestSize m (a • f) = ENNReal.ofReal a * pairingTestSize m f := by
  have hd (x : Vec d) : (fun i => fderiv ℝ (a • f) x (basisVec i)) =
      a • (fun i => fderiv ℝ f x (basisVec i)) := by
    rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt]
    rfl
  unfold pairingTestSize
  simp only [hd, euclideanNorm_smul, abs_of_nonneg ha, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul ha, ← ENNReal.mul_iSup, mul_add]
  ac_rfl

/-- The window weight for the stationary readout admits a finite exact
decomposition into cutoff-scale pairing tests. The bump is normalized
to have spatial mean one half. -/
theorem exists_omission_expansion_partition (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℤ), 3 ≤ k →
      let n := m + k
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let I := openCube (0 : Vec d) ((3 : ℝ) ^ (n + 1))
      let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
      ∃ (χ : Vec d → ℝ) (T : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
        (∀ x, 0 ≤ χ x ∧ ‖χ x‖ ≤ C) ∧ volumeAverage U χ = 1 / 2 ∧
        (∀ x, χ x = ∑ l ∈ T, φ l x) ∧
        (T.card : ℝ) ≤ (7 : ℝ) ^ d * (((3 : ℝ) ^ k) ^ d) ∧
        (∀ l ∈ T, ContDiff ℝ 1 (φ l) ∧ HasCompactSupport (φ l) ∧
          tsupport (φ l) ⊆ openCube (z l) ((3 : ℝ) ^ m) ∧
          pairingTestSize m (φ l) ≤ ENNReal.ofReal C ∧ openCube (z l) ((3 : ℝ) ^ (m + 2)) ⊆ I) := by
  obtain ⟨B, hB, HB⟩ := exists_dirichlet_cell_bump d
  let a := (3 : ℝ) ^ d / 2
  let C := a * (B + 3 * B * B)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m k hk n U I z
  obtain ⟨ψ, hψ⟩ := HB n
  obtain ⟨ω, hω⟩ := HB m
  obtain ⟨T, hT, hcard⟩ := exists_dirichlet_cell_patch_finset d (m := m) hk
  let χ := a • ψ
  let φ (l : Fin d → ℤ) := a • fun x => ψ x * ω (x - z l)
  have hsmall : tsupport ψ ⊆ U := hψ.2.2.1.trans (by
    intro x hx i hi
    have H := hx i hi
    change 0 - (2 / 3 * (3 : ℝ) ^ n) / 2 < x i ∧ x i < 0 + (2 / 3 * (3 : ℝ) ^ n) / 2 at H
    change 0 - (3 : ℝ) ^ n / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ n / 2
    have hp : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    constructor <;> linarith only [H.1, H.2, hp])
  refine ⟨χ, T, φ, hψ.1.const_smul a, hψ.2.1.smul_left, (tsupport_smul_subset_right (fun _ : Vec d => a) _).trans hsmall,
    ?_, ?_, ?_, hcard, ?_⟩
  · intro x
    have hn := mul_nonneg ha.le (hψ.2.2.2.1 x)
    refine ⟨hn, ?_⟩
    change ‖a * ψ x‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (dirichlet_bump_pointwise hB.le hψ x).1 ha.le).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le)
  · change volumeAverage U (a • ψ) = _
    rw [volumeAverage_smul, dirichlet_cell_bump_average hψ]
    rw [zpow_neg, zpow_natCast]
    dsimp [a]
    field_simp
  · intro x
    change a * ψ x = ∑ l ∈ T, a * (ψ x * ω (x - z l))
    rw [← Finset.mul_sum, dirichlet_bump_product_partition T hψ hω (fun l => (hT l).2) x]
  · intro l hl
    obtain ⟨hc, hs, hsub, htest⟩ := dirichlet_bump_product_test (by omega : 0 ≤ k) hB.le hB.le hψ hω (z l)
    refine ⟨hc.const_smul a, hs.smul_left, (tsupport_smul_subset_right (fun _ : Vec d => a) _).trans hsub, ?_,
      omission_patch_inside hk ((hT l).1 hl)⟩
    rw [omission_patch_test_smul m ha.le hc]
    refine (mul_le_mul_right htest _).trans ?_
    rw [← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB.le) ha.le)

end SpontaneousStochasticity.Omit
