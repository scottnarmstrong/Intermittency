module

public import ScalarMultifractal.Levels.OneParent.Energy
public import ScalarMultifractal.Levels.OneParent.FlatTests
public import ScalarMultifractal.Levels.OneParent.OscMoments
public import ScalarMultifractal.Levels.Parent.GlobalTests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Second.Det
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Moments.Window.Spatial.Cell
import ScalarMultifractal.Levels.OneParent.HolderTail

/-!
# The upper moment bound in a cell

Source: `sections/07-levels.tex:105-109` (proof of Proposition 7.5, Step 3, (e.lv.up)). If the window tests, the
coefficient tests and the Hölder test hold near a cell `U` of scale `v`, the moments of the energy densities of its
cells of scale `n` are bounded by the test levels at the scales `n - r`, `r < N`, and a remainder from the smaller
scales.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Root
  AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On_nonneg)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.LOne
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The mean gradients in one cell, from the window tests. -/
private theorem cellAvg_grad_rpow_le (M : ABKModel d) (Cδ : ℝ) {k v : ℤ} (hk : k ≤ v) (hv : v + 2 ≤ 0) {p : ℝ} (hp : 1 ≤ p)
    (z : Fin d → ℤ) (hz : cube (latticePt v z) (v + 2) ⊆ cube 0 0) (ω : ℤ → ShellField d) (ξ : Vec d) (u : H1Function (cube (0 : Vec d) 0))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 0) u 0)
    (hG : u.grad =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) {L : ℝ} (hL : 0 ≤ L)
    (hflat : ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu k (Pi.single a 1) p 0 (boxWindow v z) ω ≤ ENNReal.ofReal L) :
    (cellAvg (lowCellsOf k v z) fun i ↦ vecNorm (volumeAverageVec (cube (latticePt k i) k) u.grad) ^ p) ≤
      (d : ℝ) ^ p * cubeOscillation (cube (latticePt v z) (v + 2)) (v + 2) u.toFun ^ p * (d * L) := by
  have hcar : (boxWindow v z).carrier = cube (latticePt v z) (v + 2) := exmax_carrier_of_rot_one rfl
  have h := Moments.qiwinB2_cell_le M Cδ hp (boxWindow v z) rfl (n := k) (m := 0) (by change k + 2 ≤ v + 2; omega) hv
    (by rw [hcar]; exact hz) ω ξ u hu hG
  have hset : lowCellsOf k v z = {i : Fin d → ℤ | latticePt k i ∈ cube (boxWindow v z).centre ((boxWindow v z).scale - 2)} := by
    change _ = {i : Fin d → ℤ | latticePt k i ∈ cube (latticePt v z) (v + 2 - 2)}
    rw [show v + 2 - 2 = v by ring]
    rfl
  have hcell (i : Fin d → ℤ) (hi : i ∈ lowCellsOf k v z) : cube (latticePt k i) k ⊆ cube 0 0 :=
    (qilowC_aligned_subcell hk hi).trans ((chainA_cube_subset _ (by omega)).trans hz)
  have e : (cellAvg (lowCellsOf k v z) fun i ↦ vecNorm (volumeAverageVec (cube (latticePt k i) k) u.grad) ^ p) =
      cellAvg {i : Fin d → ℤ | latticePt k i ∈ cube (boxWindow v z).centre ((boxWindow v z).scale - 2)} fun i ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt k i) k) ω) ξ) ^ p := by
    refine ivcells_cellAvg_congr hset fun i ↦ ?_
    rw [extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ (hcell i i.2) (ae_restrict_of_ae_restrict_of_subset (hcell i i.2) hG)]
  have hosc : 0 ≤ cubeOscillation (cube (latticePt v z) (v + 2)) (v + 2) u.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  rw [← e] at h
  have h1 : ∑ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu k (Pi.single a 1) p 0 (boxWindow v z) ω ≤ ENNReal.ofReal (d * L) := by
    refine (Finset.sum_le_sum fun a _ ↦ hflat a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h2 := h.trans (mul_le_mul' le_rfl h1)
  change _ ≤ ENNReal.ofReal ((d : ℝ) ^ p) * ENNReal.ofReal (cubeOscillation (cube (latticePt v z) (v + 2)) (v + 2) u.toFun) ^ p *
    ENNReal.ofReal (d * L) at h2
  rw [ENNReal.ofReal_rpow_of_nonneg hosc (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hosc _))] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hosc _)) (by positivity))).1 h2

private theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]

/-- `x² ≤ y` gives `x^p ≤ y^{p/2}`. -/
private theorem rpow_le_of_sq_le {x y p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (h : x ^ 2 ≤ y) : x ^ p ≤ y ^ (p / 2) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by linarith : 0 ≤ p / 2)
  rwa [sq_rpow_half hx] at h1

/-- **The upper moment bound.** -/
theorem exists_cellAvg_meanEnergy_rpow_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d), vecNorm ξ = 1 → ∀ {n v : ℤ}, n + 2 ≤ v → v + 2 ≤ 0 → ∀ z : Fin d → ℤ,
    cube (latticePt v z) (v + 4) ⊆ cube 0 0 → ∀ (Cδ Z E β₂ : ℝ) (m N : ℕ) (Λ : ℕ → ℝ), 0 ≤ E → (∀ r, 0 ≤ Λ r) →
    (∀ i ∈ lowCellsOf n v z, 1 + homogErrorS (1 / 32) 1 (latticePt n i) (n + 2) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt n i) (n + 2)) (shellBand ω (n + 2) 0)) (sigmaBar M (n + 2)) ≤ Z) →
    (∀ z' : Fin d → ℤ, ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v →
      1 + homogErrorS (1 / 32) 1 (latticePt v z') (v + 2) (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt v z') (v + 2)) (shellBand ω (v + 2) 0)) (sigmaBar M (v + 2)) ≤ Z ∧
      meanEnergy M ω ξ (latticePt v z') (v + 2) ≤ E ∧
      ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (n - r) (Pi.single a 1) p 0 (boxWindow v z') ω ≤ ENNReal.ofReal (Λ r)) →
    HolderTest M β₂ m ω →
    (cellAvg (lowCellsOf n v z) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2)) ≤
      C * ((N : ℝ) + 1) ^ p * (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) *
        ((Z ^ 2 * E / sigmaBar M (v + 2)) ^ (p / 2) * ∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * Λ r +
          ((5 / 6) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2))) ^ p) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_energy_bounds d hd
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cellAvg_oscillationOne_rpow_le d hp
  have hp0 : 0 < p := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set B₁ : ℝ := (d : ℝ) ^ p * C₁ ^ (p / 2) * d with hB₁
  set B₂ : ℝ := (2 * d ^ 3) ^ p with hB₂
  have hB₁0 : 0 < B₁ := by positivity
  have hB₂0 : 0 < B₂ := by positivity
  have hC1' : 1 ≤ C₁ ^ (p / 2) := Real.one_le_rpow hC₁ (by positivity)
  have hB₁1 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hd1 hp0.le) hC1') hd1
  refine ⟨C₁ ^ (p / 2) * C₂ * (B₁ + B₂), one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1' hC₂) (by linarith),
    fun M ω ξ hξ n v hnv hv z hz Cδ Z E β₂ m N Λ hE hΛ hZn hZv hH ↦ ?_⟩
  obtain ⟨u, hu, hfun, hG⟩ := exists_solution M ω ξ
  have hσn : 0 < sigmaBar M (n + 2) := (Annealed.sigmaBar M _).2
  have hσv : 0 < sigmaBar M (v + 2) := (Annealed.sigmaBar M _).2
  have h3v : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hnv' : n ≤ v := by omega
  have hball {y : Vec d} {k : ℤ} {s : ℝ} (hy : ‖y - latticePt v z‖ ≤ s * (3 : ℝ) ^ v) (hk : (3 : ℝ) ^ k / 2 + s * (3 : ℝ) ^ v ≤ 81 / 2 * (3 : ℝ) ^ v) :
      cube y k ⊆ cube 0 0 := by
    refine subset_trans ?_ hz
    intro x hx
    rw [mem_cube_iff_norm_sub_lt] at hx ⊢
    rw [zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num]
    have := norm_add_le (x - y) (y - latticePt v z)
    rw [sub_add_sub_cancel] at this
    linarith
  have hsubv (z' : Fin d → ℤ) (hz' : ‖latticePt v z' - latticePt v z‖ ≤ (3 : ℝ) ^ v) : cube (latticePt v z') (v + 2) ⊆ cube 0 0 := by
    refine hball (s := 1) (by rwa [one_mul]) ?_
    rw [zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
    linarith
  have hsub1 : cube (latticePt v z) (v + 1) ⊆ cube 0 0 := (chainA_cube_subset _ (by omega)).trans hz
  have hZ0 : 0 ≤ Z ^ (4 * d + 4) := by rw [show 4 * d + 4 = 2 * (2 * d + 2) by ring, pow_mul']; positivity
  set Y : ℝ := (Z ^ 2 * E / sigmaBar M (v + 2)) ^ (p / 2) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  set T : ℝ := (3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 := H₂ u hnv z hsub1 N (2 * d ^ 3 * T) (fun r ↦ B₁ * (Y * Λ r)) (by positivity) (fun r hr z' hz' ↦ by
      obtain ⟨hZ', hE', hfl⟩ := hZv z' hz'
      refine (cellAvg_grad_rpow_le M Cδ (by omega) hv hp z' (hsubv z' hz') ω ξ u hu hG (hΛ r) (hfl r hr)).trans ?_
      have h2 := (H₁ M ω ξ u hu hG _ _ (hsubv z' hz') Z hZ').1
      have h3 : cubeOscillation (cube (latticePt v z') (v + 2)) (v + 2) u.toFun ^ 2 ≤ C₁ * (Z ^ 2 * E / sigmaBar M (v + 2)) := by
        rw [← mul_div_assoc, le_div_iff₀ hσv, mul_comm, ← mul_assoc]
        exact h2.trans (mul_le_mul_of_nonneg_left hE' (by positivity))
      have h4 := rpow_le_of_sq_le (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)) hp0 h3
      rw [Real.mul_rpow (x := C₁) (by positivity) (by positivity), ← hY] at h4
      calc _ ≤ (d : ℝ) ^ p * (C₁ ^ (p / 2) * Y) * (d * Λ r) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (mul_nonneg (by positivity) (hΛ r))
        _ = _ := by rw [hB₁]; ring)
    (fun r _ y hy ↦ (vecNorm_volumeAverageVec_grad_le hH hξ hfun y n r (hy.trans hsub1)).trans_eq (by rw [hT]; ring))
  have hfin := lowCellsOf_finite hnv' z
  -- the energies
  have h2 (i : lowCellsOf n v z) : meanEnergy M ω ξ (latticePt n i.1) n ^ (p / 2) ≤
      C₁ ^ (p / 2) * (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) * oscillationOne (cube (latticePt n i.1) (n + 2)) (n + 2) u.toFun ^ p := by
    have hi := mem_cube_iff_norm_sub_lt.1 (show latticePt n i.1 ∈ cube (latticePt v z) v from i.2)
    have h3 := (H₁ M ω ξ u hu hG (latticePt n i.1) (n + 2) (hball (s := 1) (by linarith) (by
      have : (3 : ℝ) ^ (n + 2) ≤ (3 : ℝ) ^ v := zpow_le_zpow_right₀ (by norm_num) hnv
      linarith)) Z (hZn i i.2)).2.2.1
    rw [show n + 2 - 2 = n by ring] at h3
    have ho := oscillationOne_nonneg (cube (latticePt n i.1) (n + 2)) (n + 2) u.toFun
    refine (Real.rpow_le_rpow (meanEnergy_nonneg _ _ _ _ _) h3 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc C₁, Real.mul_rpow (by positivity) (by positivity), sq_rpow_half ho]
  refine (dpair_cellAvg_mono hfin h2).trans ?_
  have e := cellAvg_eq_sum hfin fun i ↦ C₁ ^ (p / 2) * (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) *
    oscillationOne (cube (latticePt n i) (n + 2)) (n + 2) u.toFun ^ p
  rw [e, ← Finset.mul_sum, mul_div_assoc, ← cellAvg_eq_sum hfin fun i ↦ oscillationOne (cube (latticePt n i) (n + 2)) (n + 2) u.toFun ^ p]
  set S := ∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * Λ r with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hΛ r)
  have h5 : ∑ r ∈ Finset.range N, (((r : ℝ) + 1) * (1 / 3) ^ r) ^ p * (B₁ * (Y * Λ r)) = B₁ * (Y * S) := by
    rw [hS, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h6 : ((5 / 6 : ℝ) ^ N * (2 * d ^ 3 * T)) ^ p = B₂ * ((5 / 6) ^ N * T) ^ p := by
    rw [show (5 / 6 : ℝ) ^ N * (2 * d ^ 3 * T) = 2 * d ^ 3 * ((5 / 6) ^ N * T) by ring, Real.mul_rpow (by positivity) (by positivity)]
  rw [h5, h6] at h1
  have hQ : 0 ≤ ((5 / 6 : ℝ) ^ N * T) ^ p := Real.rpow_nonneg (by positivity) _
  have hYS : 0 ≤ Y * S := mul_nonneg hY0 hS0
  have hW : 0 ≤ (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
  calc _ ≤ C₁ ^ (p / 2) * (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) *
        (C₂ * ((N : ℝ) + 1) ^ p * (B₁ * (Y * S) + B₂ * ((5 / 6) ^ N * T) ^ p)) := by gcongr
    _ ≤ C₁ ^ (p / 2) * (Z ^ (4 * d + 4) * sigmaBar M (n + 2)) ^ (p / 2) *
        (C₂ * ((N : ℝ) + 1) ^ p * ((B₁ + B₂) * (Y * S + ((5 / 6) ^ N * T) ^ p))) := by
          gcongr
          nlinarith [mul_nonneg hB₂0.le hYS, mul_nonneg hB₁0.le hQ]
    _ = _ := by ring

end ScalarMultifractal.Levels.OneParent
