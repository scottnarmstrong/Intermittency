module

public import ScalarMultifractal.Levels.OneParent.Partition
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.Convex.Measure
import ScalarMultifractal.Levels.OneParent.SurfaceChildren

/-!
# The children of a cell with a good surface

Source: `sections/07-levels.tex:103-133` (proof of Proposition 7.5, Steps 3-6). If one surface passes all tests, every
relaxed eligible measure of `I` has the children of the relaxed statement.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The energy measures vanish on the faces of the cubes. -/
theorem viscousMeasure_frontier_cube (M : ABKModel d) (ω : ℤ → ShellField d) (e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (q : Vec d) (i : ℤ) :
    viscousMeasure M ω e (frontier (cube q i)) = 0 := by
  obtain ⟨Ξ, -, -, -, hΞ⟩ := exists_slopes e
  rw [hΞ]
  refine Finset.sum_eq_zero fun ξ _ ↦ (withDensity_absolutelyContinuous _ _) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_)
  rw [IntermittentField.Dimension.cube_eq_ball]
  exact (convex_ball _ _).addHaar_frontier volume

/-- **The children of a cell with a good surface.** -/
theorem exists_children_of_good (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K₃ : ℕ, ∀ {b ε cp : ℝ}, 1 / 2 ≤ b - ε → 0 < ε → 0 < cp → ∃ K : ℕ,
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (H : ℝ) (c : Vec d) (m j : ℕ), j ≤ m → cube c (4 - (m : ℤ)) ⊆ cube 0 0 →
    ∀ (k : ℤ) (y₀ : Fin d → ℤ), c = latticePt (-(m : ℤ)) y₀ → 2 ≤ m → ∀ (Δ b₀ : ℕ) (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)),
    0 < Δ → 2 * (b₀ : ℤ) + 20 ≤ k → 0 < lowT Δ k → childScale m + 5 ≤ boxScale d m - k → ∀ (Cδ W V β₂ ξ₁ ξ₂ ξ₄ ξ₀ θ γ : ℝ) (N : ℕ),
    3 ≤ W → W ≤ V → (d : ℝ) ≤ W → 0 ≤ ξ₁ + θ → ξ₁ + θ ≤ 1 / 3 → 0 ≤ ξ₂ + θ → ξ₂ + θ ≤ 1 / 3 → 0 ≤ ξ₄ + θ → ξ₄ + θ ≤ 1 / 3 → 0 ≤ ξ₀ - θ → ξ₀ - θ ≤ 1 →
    (N : ℝ) + 1 ≤ W → 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ W →
    (∀ (k₀ i : ℤ) (w : Fin d → ℤ), childScale m ≤ k₀ → childScale m ≤ i → i ≤ 0 → latticePt k₀ w ∈ cube 0 0 →
      1 + homogErrorS (1 / 32) 1 (latticePt k₀ w) i (fun y ↦ coeffField M.nu 0 ω y -
        volumeAverageMat (cube (latticePt k₀ w) i) (shellBand ω i 0)) (sigmaBar M i) ≤ W) →
    HolderTest M β₂ m ω →
    ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(childScale m : ℝ) / 2))) ^ 2 ≤ 1 / 4 * (3 : ℝ) ^ (-(H * m)) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (childScale m - r) (Pi.single a 1) (2 * (b - ε)) 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ₁ + θ) * ((boxScale d m + 2 - childScale m : ℤ) + r)))) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (childScale m - r) (Pi.single a 1) (2 * (b + ε)) 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ₂ + θ) * ((boxScale d m + 2 - childScale m : ℤ) + r)))) →
    (∀ z ∈ nearCells c m j, ∀ r < N, ∀ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (boxScale d m - k - r) (Pi.single a 1) 4 0
      (boxWindow (boxScale d m) z) ω ≤ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ₄ + θ) * ((boxScale d m + 2 - (boxScale d m - k) : ℤ) + r)))) →
    (∀ z ∈ nearCells c m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          W * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') → sigmaBar M (2 - (m : ℤ)) ≤ W * sigmaBar M (boxScale d m + 1) →
    sigmaBar M (childScale m + 2) ≤ V * (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) →
    (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) ≤ V * sigmaBar M (childScale m) →
    (3 : ℝ) ^ ((parentDepth m : ℤ) - (boxScale d m - k - childScale m)) ≤ V →
    (∀ z ∈ nearCells c m j, volume (cellBadRegion (boxScale d m) k Δ good z ω) ≤
      (1 / 3) ^ lowT Δ k * volume (cube (latticePt (boxScale d m) z) (boxScale d m))) →
    W ^ K₃ * (3 : ℝ) ^ ((ξ₄ + θ) * k) * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) ≤ 1 / 25 →
    (∀ l : ℤ, boxScale d m - k ≤ l → ∀ hnl : childScale m + 2 ≤ l + 2, l + 2 ≤ boxScale d m →
      ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ ((ξ₀ - θ) * (l + 2 - childScale m : ℤ))) ≤ structureFn M e' (2 * b) (l + 2) (childScale m) hnl) →
    (∀ z ∈ nearCells c m j, ∀ ξ (l : ℤ) (hnl : childScale m ≤ l) (j : Fin d → ℤ), boxScale d m - k ≤ l → l + 2 + b₀ ≤ boxScale d m →
      cube (latticePt l j) (l + 2 + b₀) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m) → ω ∈ good l j →
        CellAlternative M ω e' ξ (2 * b) cp b₀ hnl j) →
    V ^ K ≤ (3 : ℝ) ^ (θ * parentDepth m) → ∀ {r t δ Tb T₁ T₂ : ℝ} {N' J : ℕ}, Tb = d * (b - 1) + γ * b - ξ₀ →
    T₁ = d * (b - ε - 1) + γ * (b - ε) - ξ₁ → T₂ = d * (b + ε - 1) + γ * (b + ε) - ξ₂ →
    Tb - ε * t - ε * (δ / 4) ≤ T₁ → Tb + ε * t - ε * (δ / 4) ≤ T₂ → 5 * θ ≤ 3 / 4 * (ε * δ) → r + 3 * θ ≤ b * t - b * δ - Tb →
    4 * ((2 * N' + 1) ^ d * 82 ^ d : ℝ) ≤ (3 : ℝ) ^ (θ * parentDepth m) → (3 : ℝ) ^ (2 * δ * parentDepth m) < 2 ^ J → 40 * J ≤ N' →
    N' * (3 : ℝ) ^ childScale m ≤ (3 : ℝ) ^ (boxScale d m - k) →
    ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, RelaxedEligible H (viscousMeasure M ω e) c m →
      HasChildren (viscousMeasure M ω e) c m r t δ (1 / 2 * doublingConst d) := by
  obtain ⟨K₃, HL⟩ := exists_lower_partition d hd
  refine ⟨K₃, fun {b ε cp} hb hε hcp ↦ ?_⟩
  obtain ⟨K₀, HL⟩ := HL (q := b) (by linarith) hcp
  obtain ⟨K₁, H₁⟩ := exists_upper_partition d hd (q := b - ε) hb
  obtain ⟨K₂, H₂⟩ := exists_upper_partition d hd (q := b + ε) (by linarith)
  refine ⟨K₀ + K₁ + K₂, fun M ω e' H c m j hj hc k y₀ hcy hm2 Δ b₀ good hΔ hk hT hn Cδ W V β₂ ξ₁ ξ₂ ξ₄ ξ₀ θ γ N hW hWV hdW h1 h1' h2 h2' h4 h4' h0 h0' hN hvol
    hvar hH ht hf₁ hf₂ hf₄ hcell hσ hσW hσV hσV' hgap hbad hnum hS halt hVK r t δ Tb T₁ T₂ N' J hTb hT₁ hT₂ hc₁ hc₂ hθ hr hN' hJ hJN hNl e hel ↦ ?_⟩
  have hV1 : 1 ≤ V := by linarith
  have hnv2 : childScale m + 2 ≤ boxScale d m := by omega
  have hnv : childScale m ≤ boxScale d m := by omega
  have habs {K' : ℕ} (hK' : K' ≤ K₀ + K₁ + K₂) : V ^ K' ≤ (3 : ℝ) ^ (θ * parentDepth m) := (pow_le_pow_right₀ hV1 hK').trans hVK
  obtain ⟨z, hz, l, i, hnl, hl, hlv, hsub, hlow⟩ := HL M ω e e' H c m j hj hc hel k y₀ hcy hm2 Δ b₀ good hΔ hk hT hn Cδ W V β₂ (ξ₄ + θ) (ξ₀ - θ) γ N hW hWV hdW
    h4 h4' h0 h0' hN hvol hvar hH ht hf₄ hcell hσ hσW hσV' hgap hbad hnum hS halt
  have hu₁ := H₁ M ω e H c m j hj hc hel hnv2 Cδ W V β₂ (ξ₁ + θ) γ N hW hWV hdW h1 h1' hN hvol hvar hH ht hσ hσV hf₁ hnv z hz
  have hu₂ := H₂ M ω e H c m j hj hc hel hnv2 Cδ W V β₂ (ξ₂ + θ) γ N hW hWV hdW h2 h2' hN hvol hvar hH ht hσ hσV hf₂ hnv z hz
  have hI : viscousMeasure M ω e (cube c (-(m : ℤ))) ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hel.1).ne'
  have h3 (a : ℝ) : 0 < (3 : ℝ) ^ a := by positivity
  refine hasChildren_of_partition (by omega) hj (fun z ↦ viscousMeasure_frontier_cube M ω e _ _) hI hnv hz hnl hsub hε (by linarith) hc₁ hc₂ hθ hr
    (hu₁.trans ?_) (hu₂.trans ?_) ?_ hN' hJ hJN (hNl.trans (zpow_le_zpow_right₀ (by norm_num) hl))
  · refine (mul_le_mul_of_nonneg_right (habs (by omega)) (h3 _).le).trans_eq ?_
    rw [← Real.rpow_add (by norm_num), hT₁]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_right (habs (by omega)) (h3 _).le).trans_eq ?_
    rw [← Real.rpow_add (by norm_num), hT₂]
    congr 1
    ring
  · refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hlow.trans (mul_le_mul_of_nonneg_right (habs (by omega))
      (Finset.sum_nonneg fun i _ ↦ by positivity)))) (h3 (θ * parentDepth m))
    rw [← Real.rpow_add (by norm_num), hTb]
    congr 1
    ring

end ScalarMultifractal.Levels.OneParent
