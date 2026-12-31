module

public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Levels.OneParent.Energy
public import ScalarMultifractal.Levels.OneParent.LowerChoice
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Second.Det
import QuenchedIntermittency.Lower.Main.GoodScale
import ScalarMultifractal.Levels.OneParent.CellMoments
import ScalarMultifractal.Levels.OneParent.Discard
import ScalarMultifractal.Levels.OneParent.EnergyCell
import ScalarMultifractal.Levels.OneParent.UpperNorm

/-!
# The lower moment bound in a cell

Source: `sections/07-levels.tex:120-127` (proof of Proposition 7.5, Step 5, (e.lv.low)). In a cell `U` of scale `v`
with energy the fourth moment of the slopes shows that the discarded part has at most `1/5` of the energy. So there is
a good cell `Q ⊆ U` whose energy density is comparable with that of `U`, and the alternative of the lower tests bounds
the moment of the mean gradients in `Q` from below.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- **The discarded energy**, from the second moment of the mean energies of the base cells. -/
theorem discarded_energy_le_of_moment (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {v k : ℤ} {Δ : ℕ}
    (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)) (z : Fin d → ℤ) (hk : 0 ≤ k) (hU : cube (latticePt v z) v ⊆ cube 0 0) {F : ℝ}
    (hF : 0 ≤ F) (h : (cellAvg (lowCellsOf (v - k) v z) fun i ↦ meanEnergy M ω ξ (latticePt (v - k) i) (v - k) ^ 2) ≤
      F * meanEnergy M ω ξ (latticePt v z) v ^ 2)
    (hvol : volume (cellBadRegion v k Δ good z ω) ≤ (1 / 3) ^ lowT Δ k * volume (cube (latticePt v z) v))
    (hnum : F * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) ≤ 1 / 25) :
    (∫ x in cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) (v - lowS k), energyDensity M ω ξ x) +
      (∫ x in cellBadRegion v k Δ good z ω, energyDensity M ω ξ x) ≤ 1 / 5 * ∫ x in cube (latticePt v z) v, energyDensity M ω ξ x := by
  have hvk : v - k ≤ v := by omega
  have hfin := lowCellsOf_finite hvk z
  set D := hfin.toFinset with hD
  have hcard : D.card = (lowCellsOf (v - k) v z).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hcard' : (D.card : ℝ) = ((3 : ℝ) ^ k) ^ d := by
    rw [hcard, lowCellsOf_ncard hvk, ncard_cellIndex_eq_pow hvk, show v - (v - k) = k by ring]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    push_cast
    rw [Int.toNat_natCast, zpow_natCast, ← pow_mul, mul_comm]
  have hint (q : Vec d) (i : ℤ) : ∫ x in cube q i, energyDensity M ω ξ x = meanEnergy M ω ξ q i * ((3 : ℝ) ^ i) ^ d := by
    rw [meanEnergy, div_mul_cancel₀ _ (by positivity)]
  have hcard0 : (0 : ℝ) < D.card := by rw [hcard']; positivity
  rw [cellAvg_eq_sum hfin fun i ↦ meanEnergy M ω ξ (latticePt (v - k) i) (v - k) ^ 2, ← hcard, div_le_iff₀ hcard0] at h
  refine (discarded_energy_le ω good z hk D (fun i ↦ Set.Finite.mem_toFinset hfin) (energyDensity_nonneg M ω ξ)
    ((integrableOn_energyDensity M ω ξ).mono_set hU) hF ?_ hvol).trans ?_
  · simp only [hint]
    have e : ((3 : ℝ) ^ v) ^ d = D.card * ((3 : ℝ) ^ (v - k)) ^ d := by
      rw [hcard', ← mul_pow, ← zpow_add₀ three_ne_zero]
      congr 2
      ring
    rw [e]
    calc _ = D.card * (((3 : ℝ) ^ (v - k)) ^ d) ^ 2 * ∑ i ∈ D, meanEnergy M ω ξ (latticePt (v - k) i) (v - k) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ D.card * (((3 : ℝ) ^ (v - k)) ^ d) ^ 2 * (F * meanEnergy M ω ξ (latticePt v z) v ^ 2 * D.card) := by gcongr
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦ energyDensity_nonneg M ω ξ x)
    exact Real.sqrt_le_iff.2 ⟨by norm_num, hnum.trans_eq (by norm_num)⟩

/-- The moment of the energies in a cell bounds that of the mean gradients. -/
private theorem exists_cellAvg_gradient_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {n l : ℤ}, n ≤ l → ∀ j : Fin d → ℤ, cube (latticePt l j) l ⊆ cube 0 0 →
    ∀ W : ℝ, (∀ i ∈ lowCellsOf n l j, 1 + homogErrorS (1 / 32) 1 (latticePt n i) n (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt n i) n) (shellBand ω n 0)) (sigmaBar M n) ≤ W) →
    (cellAvg (lowCellsOf n l j) fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ) ^ p) ≤
      (C * W ^ 2 / sigmaBar M n) ^ (p / 2) * cellAvg (lowCellsOf n l j) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2) := by
  obtain ⟨C, hC, H⟩ := exists_energy_bounds d hd
  refine ⟨C, hC, fun M ω ξ n l hnl j hj W hW ↦ ?_⟩
  obtain ⟨u, hu, -, hG⟩ := exists_solution M ω ξ
  have hσ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hfin := lowCellsOf_finite hnl j
  have h1 (i : lowCellsOf n l j) : vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n i.1) n) ω) ξ) ^ p ≤
      (C * W ^ 2 / sigmaBar M n) ^ (p / 2) * meanEnergy M ω ξ (latticePt n i.1) n ^ (p / 2) := by
    have hi : cube (latticePt n i.1) n ⊆ cube 0 0 := (qilowC_aligned_subcell hnl i.2).trans hj
    have h2 := (H M ω ξ u hu hG _ n hi W (hW i i.2)).2.2.2
    rw [extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ hi (ae_restrict_of_ae_restrict_of_subset hi hG),
      ← Real.mul_rpow (by positivity) (meanEnergy_nonneg _ _ _ _ _)]
    have h3 : vecNorm (volumeAverageVec (cube (latticePt n i.1) n) u.grad) ^ 2 ≤ C * W ^ 2 / sigmaBar M n * meanEnergy M ω ξ (latticePt n i.1) n := by
      rw [vecNorm_sq_eq_vecNormSq, div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
      exact h2
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by linarith : 0 ≤ p / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring] at h4
  refine (dpair_cellAvg_mono hfin h1).trans (le_of_eq ?_)
  rw [cellAvg_eq_sum hfin fun i ↦ (C * W ^ 2 / sigmaBar M n) ^ (p / 2) * meanEnergy M ω ξ (latticePt n i) n ^ (p / 2),
    cellAvg_eq_sum hfin fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2), ← Finset.mul_sum, mul_div_assoc]

/-- The losses of the lower bound, collected. Here `s = σ̄_n`, `s' = σ̄_{v+2}`, `s'' = σ̄_{l+2}`, `D` and `G` are the energy densities of `U` and
of the good cell, and `X` is the moment. -/
private theorem collect_losses {C cp p W s s' s'' E D G X Y Y' : ℝ} {k₁ k₂ K₁ P : ℕ} (hW : 3 ≤ W) (hp : 1 ≤ p) (hP : p ≤ P) (hC : 0 < C) (hcp : 0 < cp)
    (hk₁ : 100 * C ≤ W ^ k₁) (hk₂ : cp⁻¹ ≤ W ^ k₂) (hs : 0 < s) (hs' : 0 < s') (hs'' : 0 < s'') (hss : s'' ≤ 2 * s') (hE : 0 < E)
    (hED : E ≤ W ^ K₁ * D) (hDG : 1 / 50 * D ≤ G) (hY : 0 ≤ Y) (hYY : Y ≤ Y') (hX : 0 ≤ X)
    (h : cp * (G / s'') ^ (p / 2) * (W⁻¹ * Y') ≤ (C * W ^ 2 / s) ^ (p / 2) * X) :
    (s / s' * E) ^ (p / 2) * Y ≤ W ^ ((k₁ + K₁ + 2) * P + k₂ + 1) * X := by
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  have hD : 0 < D := by
    by_contra! hD
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ W ^ K₁) hD]
  have hG : 0 < G := by linarith
  have h1 : s / s' * E ≤ W ^ (k₁ + K₁) * (s / C) * (G / s'') := by
    have h2 : E / s' ≤ W ^ K₁ * (100 * (G / s'')) := by
      rw [div_le_iff₀ hs']
      calc E ≤ W ^ K₁ * (50 * G) := hED.trans (by gcongr; linarith)
        _ = W ^ K₁ * (50 * (G / s'')) * s'' := by field_simp
        _ ≤ W ^ K₁ * (50 * (G / s'')) * (2 * s') := by gcongr
        _ = _ := by ring
    calc s / s' * E = s * (E / s') := by ring
      _ ≤ s * (W ^ K₁ * (100 * (G / s''))) := by gcongr
      _ = 100 * C * (W ^ K₁ * (s / C) * (G / s'')) := by field_simp
      _ ≤ W ^ k₁ * (W ^ K₁ * (s / C) * (G / s'')) := by gcongr
      _ = _ := by ring
  have h2 : (s / s' * E) ^ (p / 2) * (C * W ^ 2 / s) ^ (p / 2) ≤ W ^ ((k₁ + K₁ + 2) * P) * (G / s'') ^ (p / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    calc _ ≤ (W ^ (k₁ + K₁ + 2) * (G / s'')) ^ (p / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hp2
          calc _ ≤ W ^ (k₁ + K₁) * (s / C) * (G / s'') * (C * W ^ 2 / s) := by gcongr
            _ = _ := by field_simp; ring
        _ = (W ^ (k₁ + K₁ + 2)) ^ (p / 2) * (G / s'') ^ (p / 2) := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := by
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_right (rpow_le_pow_of_le (one_le_pow₀ hW1) (by linarith)) (by positivity)
  have h3 : (G / s'') ^ (p / 2) * Y' ≤ W ^ (k₂ + 1) * ((C * W ^ 2 / s) ^ (p / 2) * X) := by
    calc _ = cp⁻¹ * W * (cp * (G / s'') ^ (p / 2) * (W⁻¹ * Y')) := by field_simp
      _ ≤ cp⁻¹ * W * ((C * W ^ 2 / s) ^ (p / 2) * X) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ W ^ k₂ * W * ((C * W ^ 2 / s) ^ (p / 2) * X) := by gcongr
      _ = _ := by ring
  have hQ : 0 < (C * W ^ 2 / s) ^ (p / 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hQ
  calc _ = (s / s' * E) ^ (p / 2) * (C * W ^ 2 / s) ^ (p / 2) * Y := by ring
    _ ≤ W ^ ((k₁ + K₁ + 2) * P) * (G / s'') ^ (p / 2) * Y' := by gcongr
    _ = W ^ ((k₁ + K₁ + 2) * P) * ((G / s'') ^ (p / 2) * Y') := by ring
    _ ≤ W ^ ((k₁ + K₁ + 2) * P) * (W ^ (k₂ + 1) * ((C * W ^ 2 / s) ^ (p / 2) * X)) := by gcongr
    _ = _ := by ring

/-- **The lower moment bound.** -/
theorem exists_lower_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {p cp : ℝ} (hp : 1 ≤ p) (hcp : 0 < cp) (K₁ : ℕ) : ∃ K : ℕ,
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (e' ξ : Vec d) {n v k : ℤ} {Δ b : ℕ} (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d))
      (z : Fin d → ℤ), 0 < Δ → 2 * (b : ℤ) + 20 ≤ k → 0 < lowT Δ k → n + 5 ≤ v - k → cube (latticePt v z) v ⊆ cube 0 0 →
    ∀ W E F y : ℝ, 3 ≤ W → 0 < E → 0 ≤ F → 0 ≤ y → E ≤ W ^ K₁ * meanEnergy M ω ξ (latticePt v z) v →
    (cellAvg (lowCellsOf (v - k) v z) fun i ↦ meanEnergy M ω ξ (latticePt (v - k) i) (v - k) ^ 2) ≤ F * meanEnergy M ω ξ (latticePt v z) v ^ 2 →
    volume (cellBadRegion v k Δ good z ω) ≤ (1 / 3) ^ lowT Δ k * volume (cube (latticePt v z) v) →
    F * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) ≤ 1 / 25 →
    (∀ i ∈ lowCellsOf n v z, 1 + homogErrorS (1 / 32) 1 (latticePt n i) n (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube (latticePt n i) n) (shellBand ω n 0)) (sigmaBar M n) ≤ W) →
    (∀ l : ℤ, l + 2 ≤ v → sigmaBar M (l + 2) ≤ 2 * sigmaBar M (v + 2)) →
    (∀ l : ℤ, v - k ≤ l → ∀ hnl : n + 2 ≤ l + 2, l + 2 ≤ v →
      ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ (y * (l + 2 - n : ℤ))) ≤ structureFn M e' p (l + 2) n hnl) →
    (∀ (l : ℤ) (hnl : n ≤ l) (j : Fin d → ℤ), v - k ≤ l → l + 2 + b ≤ v → cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt v z) v →
      ω ∈ good l j → CellAlternative M ω e' ξ p cp b hnl j) →
    ∃ (l : ℤ) (j : Fin d → ℤ), v - k ≤ l ∧ l + 2 + b ≤ v ∧ cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt v z) v ∧
      (sigmaBar M n / sigmaBar M (v + 2) * E) ^ (p / 2) * (3 : ℝ) ^ (y * (v - k - n : ℤ)) ≤
        W ^ K * cellAvg (lowCellsOf n l j) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2) := by
  obtain ⟨C, hC, H⟩ := exists_cellAvg_gradient_le d hd hp
  obtain ⟨k₁, hk₁⟩ := exists_le_pow (100 * C)
  obtain ⟨k₂, hk₂⟩ := exists_le_pow cp⁻¹
  obtain ⟨P, hP⟩ := exists_nat_ge p
  refine ⟨(k₁ + K₁ + 2) * P + k₂ + 1, fun M ω e' ξ n v k Δ b good z hΔ hk hT hn hU W E F y hW hE hF hy hED h2 hvol hnum hvar hσ hS halt ↦ ?_⟩
  have hW0 : 0 < W := by linarith
  have hD : 0 < meanEnergy M ω ξ (latticePt v z) v := by
    by_contra! hD
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ W ^ K₁) hD]
  have hpos : 0 < ∫ x in cube (latticePt v z) v, energyDensity M ω ξ x := by
    rw [meanEnergy] at hD
    exact (div_pos_iff_of_pos_right (by positivity)).1 hD
  have hs0 : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  obtain ⟨l, j, hl, hlv, hsub, hg, hE1, hE2⟩ := exists_good_energy_cell ω good z hΔ hk hT (energyDensity_nonneg M ω ξ)
    ((integrableOn_energyDensity M ω ξ).mono_set hU) hpos
    (discarded_energy_le_of_moment M ω ξ good z (by omega) hU hF h2 hvol hnum)
  have hnl : n ≤ l := by omega
  refine ⟨l, j, by omega, by omega, hsub, ?_⟩
  have hsubl : cube (latticePt l j) l ⊆ cube (latticePt v z) v := (chainA_cube_subset _ (by omega)).trans hsub
  have halt := (halt l hnl j (by omega) (by omega) hsub hg).resolve_left hE2
  have hgr := H M ω ξ hnl j (hsubl.trans hU) W fun i hi ↦ hvar i (hsubl (show latticePt n i ∈ cube (latticePt l j) l from hi))
  have hσl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M _).2
  have hG0 := meanEnergy_nonneg M ω ξ (latticePt l j) l
  have h3 : cp * (meanEnergy M ω ξ (latticePt l j) l / sigmaBar M (l + 2)) ^ (p / 2) * (W⁻¹ * (3 : ℝ) ^ (y * (l + 2 - n : ℤ))) ≤
      cellAvg (lowCellsOf n l j) fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ) ^ p := by
    have h4 := (mul_le_mul_right (hS l (by omega) (by omega) (by omega)) _).trans halt
    rw [← ENNReal.ofReal_mul (by positivity)] at h4
    refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h4
    exact dpair_cellAvg_nonneg (lowCellsOf_finite hnl j) fun i ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  refine collect_losses hW hp hP (by linarith) hcp (hk₁ W hW) (hk₂ W hW) (Annealed.sigmaBar M _).2 (Annealed.sigmaBar M _).2 hσl (hσ l (by omega)) hE
    hED hE1 (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) hy)) ?_ (h3.trans hgr)
  exact dpair_cellAvg_nonneg (lowCellsOf_finite hnl j) fun i ↦ Real.rpow_nonneg (meanEnergy_nonneg _ _ _ _ _) _

end ScalarMultifractal.Levels.OneParent
