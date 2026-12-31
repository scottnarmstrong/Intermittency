module

public import ScalarMultifractal.Levels.OneParent.LowerSum
public import ScalarMultifractal.Levels.OneParent.NearCell
public import ScalarMultifractal.Levels.OneParent.Upper
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Lower.Main.GoodScale
import ScalarMultifractal.Levels.OneParent.UpperNorm

/-!
# The two moment bounds near a good surface, for one slope

Source: `sections/07-levels.tex:103-127` (proof of Proposition 7.5, Steps 3-5). At a surface `Σ_j` which passes the
tests there is a cell `U` near `Σ_j` with much energy and a good cell `Q ⊆ U` with a lower moment bound; every cell
near `Σ_j` has the upper moment bound.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The remainder of the scales below the tested ones decreases with the scale of the cells. -/
private theorem tail_le {N : ℕ} {a : ℝ} {n n' : ℤ} (h : n ≤ n') {R : ℝ}
    (hR : ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ a * (3 : ℝ) ^ (-(n : ℝ) / 2))) ^ 2 ≤ R) :
    ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ a * (3 : ℝ) ^ (-(n' : ℝ) / 2))) ^ 2 ≤ R := by
  have h' : (n : ℝ) ≤ n' := by exact_mod_cast h
  have h1 : (3 : ℝ) ^ (-(n' : ℝ) / 2) ≤ (3 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact le_trans (by gcongr) hR

/-- **The upper moment bound near a surface.** -/
theorem exists_upper_near (d : ℕ) [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) : ∃ K : ℕ, ∀ (M : ABKModel d) (ω : ℤ → ShellField d)
    (ξ c : Vec d) (m j : ℕ), Book.Ch02.vecNorm ξ = 1 → j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 → ∀ (n n' : ℤ), n ≤ n' → n' + 2 ≤ boxScale d m →
    ∀ (Cδ W E β₂ x : ℝ) (N : ℕ), 3 ≤ W → 0 < E → 0 ≤ x → x ≤ 1 / 3 → (N : ℝ) + 1 ≤ W →
    (∀ (k₀ i : ℤ) (w : Fin d → ℤ), n ≤ k₀ → n ≤ i → i ≤ 0 → latticePt k₀ w ∈ cube 0 0 →
      1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ W) →
    ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * meanEnergy M ω ξ c (4 - (m : ℤ)) ≤ W * E →
    HolderTest M β₂ m ω → ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2))) ^ 2 ≤ E / sigmaBar M (boxScale d m + 2) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (n' - r) (Pi.single a 1) p 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ (x * ((boxScale d m + 2 - n' : ℤ) + r)))) →
    ∀ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m →
    (cellAvg (lowCellsOf n' (boxScale d m) z) fun i ↦ meanEnergy M ω ξ (latticePt n' i) n' ^ (p / 2)) ≤
      W ^ K * (sigmaBar M (n' + 2) / sigmaBar M (boxScale d m + 2) * E) ^ (p / 2) * (3 : ℝ) ^ (x * (boxScale d m - n' : ℤ)) := by
  obtain ⟨K, H⟩ := exists_cellAvg_meanEnergy_le_pow d hd hp
  refine ⟨K, fun M ω ξ c m j hξ hj hc n n' hnn hnv Cδ W E β₂ x N hW hE hx0 hx hN hvar hdb hH ht hfl z hz ↦ ?_⟩
  have hv : boxScale d m + 4 ≤ -(m : ℤ) + 2 := by have := boxScale_le d m; have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  have hzn : z ∈ nearCells c m j := mem_nearCells_iff.2 (hz.trans (by gcongr; norm_num))
  have hsub (z' : Fin d → ℤ) (hz' : z' ∈ nearCells c m j) {k : ℤ} (hk : k ≤ boxScale d m + 6) :
      cube (latticePt (boxScale d m) z') k ⊆ cube c (4 - (m : ℤ)) := cube_subset_of_mem_nearCells (by omega) hj hz' hk
  have hmem {q : Vec d} {k : ℤ} (h : cube q k ⊆ cube 0 0) : q ∈ cube 0 0 := h (mem_cube_iff_norm_sub_lt.2 (by simp; positivity))
  refine H M ω ξ hξ hnv (by omega) z ((hsub z hzn (by omega)).trans hc) Cδ W E β₂ x m N hW hE hx0 hx hN (fun i hi ↦ ?_) (fun z' hz' ↦ ?_) hH
    (tail_le hnn ht)
  · refine hvar n' (n' + 2) i hnn (by omega) (by omega) (hmem (k := n') ?_)
    exact (qilowC_aligned_subcell (by omega) hi).trans ((hsub z hzn (by omega)).trans hc)
  · have hz'n : z' ∈ nearCells c m j := mem_nearCells_iff.2 (abs_norm_sub_radius_le hz (r' := 1) (by linarith) (by norm_num))
    refine ⟨hvar _ _ z' (by omega) (by omega) (by omega) (hmem ((hsub z' hz'n le_rfl |> (chainA_cube_subset _ (by omega)).trans).trans hc :
      cube (latticePt (boxScale d m) z') (boxScale d m) ⊆ cube 0 0)), ?_, hfl z' hz'n⟩
    exact (meanEnergy_le_of_subset M ω ξ (hsub z' hz'n (by omega)) hc).trans hdb

/-- **The lower moment bound near a surface.** -/
theorem exists_lower_near (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K₃ : ℕ, ∀ {p cp : ℝ}, 1 ≤ p → 0 < cp → ∃ K : ℕ, ∀ (M : ABKModel d) (ω : ℤ → ShellField d)
    (e' ξ c : Vec d) (m j : ℕ), Book.Ch02.vecNorm ξ = 1 → j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 → ∀ (n k : ℤ) (y₀ : Fin d → ℤ),
    c = latticePt (-(m : ℤ)) y₀ → 2 ≤ m → n ≤ -(m : ℤ) → ∀ (Δ b : ℕ) (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)),
    0 < Δ → 2 * (b : ℤ) + 20 ≤ k → 0 < lowT Δ k → n + 5 ≤ boxScale d m - k → ∀ (Cδ W E β₂ x y : ℝ) (N : ℕ),
    3 ≤ W → 0 < E → 0 ≤ x → x ≤ 1 / 3 → 0 ≤ y → (N : ℝ) + 1 ≤ W →
    (∀ (k₀ i : ℤ) (w : Fin d → ℤ), n ≤ k₀ → n ≤ i → i ≤ 0 → latticePt k₀ w ∈ cube 0 0 →
      1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ W) →
    ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d * meanEnergy M ω ξ c (4 - (m : ℤ)) ≤ W * E →
    HolderTest M β₂ m ω → ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2))) ^ 2 ≤ E / sigmaBar M (boxScale d m + 2) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (boxScale d m - k - r) (Pi.single a 1) 4 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ (x * ((boxScale d m + 2 - (boxScale d m - k) : ℤ) + r)))) →
    (∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          W * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') →
    sigmaBar M (2 - (m : ℤ)) ≤ W * sigmaBar M (boxScale d m + 1) → E ≤ W * meanEnergy M ω ξ c (-(m : ℤ)) →
    (∀ z ∈ nearCells c m j, volume (cellBadRegion (boxScale d m) k Δ good z ω) ≤
      (1 / 3) ^ lowT Δ k * volume (cube (latticePt (boxScale d m) z) (boxScale d m))) →
    W ^ K₃ * (3 : ℝ) ^ (x * k) * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) ≤ 1 / 25 →
    (∀ l : ℤ, boxScale d m - k ≤ l → ∀ hnl : n + 2 ≤ l + 2, l + 2 ≤ boxScale d m →
      ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ (y * (l + 2 - n : ℤ))) ≤ structureFn M e' p (l + 2) n hnl) →
    (∀ z ∈ nearCells c m j, ∀ (l : ℤ) (hnl : n ≤ l) (j : Fin d → ℤ), boxScale d m - k ≤ l → l + 2 + b ≤ boxScale d m →
      cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m) → ω ∈ good l j → CellAlternative M ω e' ξ p cp b hnl j) →
    ∃ z : Fin d → ℤ, |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m ∧
      ∃ (l : ℤ) (i : Fin d → ℤ), boxScale d m - k ≤ l ∧ l + 2 + b ≤ boxScale d m ∧
        cube (latticePt l i) (l + 2 + b) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m) ∧
        (sigmaBar M n / sigmaBar M (boxScale d m + 2) * E) ^ (p / 2) * (3 : ℝ) ^ (y * (boxScale d m - k - n : ℤ)) ≤
          W ^ K * cellAvg (lowCellsOf n l i) fun i ↦ meanEnergy M ω ξ (latticePt n i) n ^ (p / 2) := by
  obtain ⟨K₁, H₁⟩ := exists_near_cell d hd
  obtain ⟨K₂, H₂⟩ := exists_upper_near d hd (p := 4) (by norm_num)
  refine ⟨K₂ + 2 + 2 * K₁, fun {p cp} hp hcp ↦ ?_⟩
  obtain ⟨K, H⟩ := exists_lower_moment d hd hp hcp K₁
  refine ⟨K, fun M ω e' ξ c m j hξ hj hc n k y₀ hcy hm2 hnm Δ b good hΔ hk hT hn Cδ W E β₂ x y N hW hE hx0 hx hy hN hvar hdb hH ht hfl hcell hσ hσW hI hbad hnum
    hS halt ↦ ?_⟩
  have hW0 : 0 < W := by linarith
  have hv : boxScale d m + 4 ≤ -(m : ℤ) + 2 := by have := boxScale_le d m; have := testCutoff_add_two_le (show 1 ≤ d by omega) m; omega
  have hmem {q : Vec d} {k : ℤ} (h : cube q k ⊆ cube 0 0) : q ∈ cube 0 0 := h (mem_cube_iff_norm_sub_lt.2 (by simp; positivity))
  have hsub (z' : Fin d → ℤ) (hz' : z' ∈ nearCells c m j) {k : ℤ} (hk : k ≤ boxScale d m + 6) :
      cube (latticePt (boxScale d m) z') k ⊆ cube 0 0 := (cube_subset_of_mem_nearCells (by omega) hj hz' hk).trans hc
  have hvarc : 1 + homogErrorS (1 / 32) 1 c (2 - (m : ℤ)) (fun y ↦ coeffField M.nu 0 ω y -
      volumeAverageMat (cube c (2 - (m : ℤ))) (shellBand ω (2 - (m : ℤ)) 0)) (sigmaBar M (2 - (m : ℤ))) ≤ W := by
    have hc0 := hmem hc
    subst hcy
    exact hvar _ _ y₀ hnm (by omega) (by omega) hc0
  obtain ⟨z, hz, hEz⟩ := H₁ M ω ξ c m j hj hc W E hW hE hvarc (fun z hz ↦ hvar _ _ z (by omega) (by omega) (by omega) (hmem (hsub z hz le_rfl)))
    hcell hσW hI
  have hzn : z ∈ nearCells c m j := mem_nearCells_iff.2 (hz.trans (by gcongr; norm_num))
  have h4 := H₂ M ω ξ c m j hξ hj hc n (boxScale d m - k) (by omega) (by omega) Cδ W E β₂ x N hW hE hx0 hx hN hvar hdb hH ht hfl z hz
  have hσv : 0 < sigmaBar M (boxScale d m + 2) := (Annealed.sigmaBar M _).2
  have e2 (a : ℝ) : a ^ ((4 : ℝ) / 2) = a ^ 2 := by rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e2] at h4
  set D := meanEnergy M ω ξ (latticePt (boxScale d m) z) (boxScale d m) with hD
  refine ⟨z, hz, H M ω e' ξ good z hΔ hk hT hn (hsub z hzn (by omega)) W E (W ^ (K₂ + 2 + 2 * K₁) * (3 : ℝ) ^ (x * k)) y hW hE (by positivity) hy hEz
    (h4.trans ?_) (hbad z hzn) hnum (fun i hi ↦ ?_) (fun l hl ↦ hσ _ _ (by omega)) hS (halt z hzn)⟩
  · have h5 : sigmaBar M (boxScale d m - k + 2) / sigmaBar M (boxScale d m + 2) ≤ 2 := (div_le_iff₀ hσv).2 (hσ _ _ (by omega))
    have h6 : 0 ≤ sigmaBar M (boxScale d m - k + 2) / sigmaBar M (boxScale d m + 2) := div_nonneg (Annealed.sigmaBar M _).2.le hσv.le
    have h7 : 2 * E ≤ W * (W ^ K₁ * D) := mul_le_mul (by linarith) hEz hE.le hW0.le
    rw [show boxScale d m - (boxScale d m - k) = k by ring]
    calc _ ≤ W ^ K₂ * (2 * E) ^ 2 * (3 : ℝ) ^ (x * k) := by gcongr
      _ ≤ W ^ K₂ * (W * (W ^ K₁ * D)) ^ 2 * (3 : ℝ) ^ (x * k) := by gcongr
      _ = _ := by ring
  · refine hvar n n i le_rfl le_rfl (by omega) (hmem (k := n) ?_)
    exact (qilowC_aligned_subcell (by omega) hi).trans (hsub z hzn (by omega))

end ScalarMultifractal.Levels.OneParent
