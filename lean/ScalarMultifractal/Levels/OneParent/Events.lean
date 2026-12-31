module

public import ScalarMultifractal.Levels.OneParent.Failure
public import ScalarMultifractal.Levels.Surfaces.CellEstimate
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Lower.Main.GoodScale

/-!
# The relaxed statement on the event of the tests

Source: `sections/07-levels.tex:103-133` (proof of Proposition 7.5, Steps 3-6): if the global tests pass and one
surface passes the window tests and the lower tests, the relaxed statement holds.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- **The relaxed statement on the event of the tests.** -/
theorem exists_relaxed_of_tests (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K₃ : ℕ, ∀ {b ε cp : ℝ}, 1 / 2 ≤ b - ε → 0 < ε → 0 < cp → ∃ K : ℕ,
    ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (H : ℝ) (m j : ℕ) (y₀ : Fin d → ℤ), j ≤ m → 2 ≤ m →
    cube (latticePt (-(m : ℤ)) y₀) (4 - (m : ℤ)) ⊆ cube 0 0 → ∀ (Δ b₀ : ℕ) (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)), 0 < Δ →
    ∀ (Cδ W V β₂ θ γ C₁ C₂ : ℝ) (ξ : ℝ → ℝ) (N N₂ N' J : ℕ), (∀ p, p = 2 * (b - ε) ∨ p = 2 * (b + ε) ∨ p = 4 ∨ p = 2 * b → θ ≤ ξ p ∧ ξ p + θ ≤ 1 / 3) → 0 ≤ θ →
    -- the numbers
    (3 ≤ W ∧ W ≤ V ∧ (d : ℝ) ≤ W ∧ (N : ℝ) + 1 ≤ W ∧ 8 * ((3 : ℝ) ^ (4 - (m : ℤ) - (boxScale d m + 2))) ^ d ≤ W ∧
      6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) ≤ W) →
    C₁ * ((m : ℝ) + 1) ^ 12 ≤ W → C₂ * ((m : ℝ) + 1) ^ N₂ ≤ W →
    ((3 : ℝ) ^ ((parentDepth m : ℤ) - (boxScale d m - prepDepth m - childScale m)) ≤ V ∧
      W ^ K₃ * (3 : ℝ) ^ ((ξ 4 + θ) * ((prepDepth m : ℤ) : ℝ)) * (2 * d * (3 : ℝ) ^ (-lowS (prepDepth m)) + (1 / 3) ^ lowT Δ (prepDepth m)) ≤ 1 / 25 ∧
      V ^ K ≤ (3 : ℝ) ^ (θ * parentDepth m)) →
    ∀ {δ η s t : ℝ}, (4 * ((2 * N' + 1) ^ d * 82 ^ d : ℝ) ≤ (3 : ℝ) ^ (θ * parentDepth m) ∧ (3 : ℝ) ^ (2 * δ * parentDepth m) < 2 ^ J ∧ 40 * J ≤ N' ∧
      N' * (3 : ℝ) ^ childScale m ≤ (3 : ℝ) ^ (boxScale d m - prepDepth m)) →
    (2 * (b₀ : ℤ) + 20 ≤ prepDepth m ∧ 0 < lowT Δ (prepDepth m) ∧ childScale m + 5 ≤ boxScale d m - prepDepth m) →
    ((5 / 6 : ℝ) ^ N * ((3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(childScale m : ℝ) / 2))) ^ 2 ≤ 1 / 4 * (3 : ℝ) ^ (-(H * m)) →
    -- the exponents
    ∀ T : ℝ → ℝ, (∀ q, q = b - ε ∨ q = b + ε ∨ q = b → T q = d * (q - 1) - (ξ (2 * q) - γ * q)) → s = b * t - T b →
    T b - ε * t - ε * (δ / 4) ≤ T (b - ε) → T b + ε * t - ε * (δ / 4) ≤ T (b + ε) → 5 * θ ≤ 3 / 4 * (ε * δ) → 3 * θ + b * δ ≤ η / 2 →
    -- the diffusivities
    (∀ i i' : ℤ, i ≤ i' → sigmaBar M i ≤ 2 * sigmaBar M i') →
    sigmaBar M (2 - (m : ℤ)) ≤ 6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * sigmaBar M (boxScale d m + 1) →
    (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) ≤ 6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * sigmaBar M (childScale m) →
    sigmaBar M (childScale m + 2) ≤ 6 * (3 : ℝ) ^ (-(m : ℤ) - boxScale d m) * (3 : ℝ) ^ (-(γ * parentDepth m)) * sigmaBar M (boxScale d m + 2) →
    -- the tests
    CoefficientTest M 0 C₁ m ω → HolderTest M β₂ m ω →
    (∀ j ≤ m, ∀ z ∈ nearCells (latticePt (-(m : ℤ)) y₀) m j, ∀ u : H1Function (cube (latticePt (boxScale d m) z) (boxScale d m + 1)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u 0 →
      ∀ᵐ x ∂volume.restrict (cube (latticePt (boxScale d m) z) (boxScale d m)),
        |u.toFun x - volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun| ≤
          C₂ * ((m : ℝ) + 1) ^ N₂ * normalizedL2On (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) (fun x ↦ u.toFun x -
            volumeAverage (cube (latticePt (boxScale d m) z) (boxScale d m + 1)) u.toFun)) →
    ω ∉ flatFail M Cδ (latticePt (-(m : ℤ)) y₀) m (testList d (2 * (b - ε)) (2 * (b + ε)) (childScale m) (boxScale d m - prepDepth m) N)
      (fun p n ↦ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ p + θ) * ((boxScale d m + 2 - n : ℤ) : ℝ)))) j →
    ω ∉ lowerFail (latticePt (-(m : ℤ)) y₀) m j Δ good →
    (∀ l : ℤ, boxScale d m - prepDepth m ≤ l → ∀ hnl : childScale m + 2 ≤ l + 2, l + 2 ≤ boxScale d m →
      ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ ((ξ (2 * b) - θ) * (l + 2 - childScale m : ℤ))) ≤ structureFn M e' (2 * b) (l + 2) (childScale m) hnl) →
    (∀ (l : ℤ) (hl : childScale m + 5 ≤ l) (z : Fin d → ℤ), l + 2 + b₀ ≤ boxScale d m →
      cube (latticePt l z) (testCutoff d m + 2) ⊆ cube (latticePt (-(m : ℤ)) y₀) (4 - (m : ℤ)) → cube (latticePt l z) (l + 2 + b₀) ⊆ cube 0 0 →
      ω ∈ good l z → ∀ ξ, CellAlternative M ω e' ξ (2 * b) cp b₀ (show childScale m ≤ l by omega) z) →
    RelaxedStatement M H s t η δ (latticePt (-(m : ℤ)) y₀) m ω := by
  obtain ⟨K₃, HG⟩ := exists_children_of_good d hd
  refine ⟨K₃, fun {b ε cp} hb hε hcp ↦ ?_⟩
  obtain ⟨K, HG⟩ := HG hb hε hcp
  refine ⟨K, fun M ω e' H m j y₀ hj hm2 hc Δ b₀ good hΔ Cδ W V β₂ θ γ C₁ C₂ ξ N N₂ N' J hξ hθ0 ⟨w1, w2, w3, w4, w5, w6⟩ hC₁ hC₂ ⟨v1, v2, v3⟩ δ η s t
    ⟨o1, o2, o3, o4⟩ ⟨k1, k2, k3⟩ ht T hT hs hc₁ hc₂ hθ hη hσ hσ₁ hσ₂ hσ₃ hcoef hH hcell hflat hlow hS halt e hel ↦ ?_⟩
  obtain ⟨a1, a1'⟩ := hξ _ (Or.inl rfl)
  obtain ⟨a2, a2'⟩ := hξ _ (Or.inr (Or.inl rfl))
  obtain ⟨a4, a4'⟩ := hξ _ (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨a0, a0'⟩ := hξ _ (Or.inr (Or.inr (Or.inr rfl)))
  have hpos (i : ℤ) : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have h3 : 0 ≤ (3 : ℝ) ^ (-(γ * parentDepth m)) := by positivity
  have hmem (z) (hz : z ∈ nearCells (latticePt (-(m : ℤ)) y₀) m j) := cube_subset_of_mem_nearCells (by omega) hj hz (k := boxScale d m) (by omega)
  refine HG M ω e' H _ m j hj hc (prepDepth m) y₀ rfl hm2 Δ b₀ good hΔ k1 k2 k3 Cδ W V β₂ (ξ (2 * (b - ε))) (ξ (2 * (b + ε))) (ξ 4) (ξ (2 * b)) θ γ N
    w1 w2 w3 (by linarith) a1' (by linarith) a2' (by linarith) a4' (by linarith) (by linarith) w4 w5
    (fun k₀ i w hk hi hi0 hw ↦ (CoefficientTest.le_of_grid hcoef hk hi hi0 hw).trans hC₁) hH ht
    (flat_le_of_notMem hflat fun r hr a ↦ mem_testList.2 ⟨a, r, hr, Or.inl rfl⟩)
    (flat_le_of_notMem hflat fun r hr a ↦ mem_testList.2 ⟨a, r, hr, Or.inr (Or.inl rfl)⟩)
    (flat_le_of_notMem hflat fun r hr a ↦ mem_testList.2 ⟨a, r, hr, Or.inr (Or.inr rfl)⟩)
    (fun z hz u hu ↦ ?_) hσ (hσ₁.trans (mul_le_mul_of_nonneg_right w6 (hpos _).le))
    (hσ₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w6.trans w2) h3) (hpos _).le))
    (hσ₂.trans (mul_le_mul_of_nonneg_right (w6.trans w2) (hpos _).le)) v1 (fun z hz ↦ ?_) v2 hS
    (fun z hz ζ l hnl i hl hlb hsub hg ↦ halt l (by omega) i hlb ?_ (hsub.trans ((hmem z hz).trans hc)) hg ζ) v3
    (Tb := T b) (T₁ := T (b - ε)) (T₂ := T (b + ε)) (by rw [hT b (Or.inr (Or.inr rfl))]; ring) (by rw [hT _ (Or.inl rfl)]; ring)
    (by rw [hT _ (Or.inr (Or.inl rfl))]; ring) hc₁ hc₂ hθ (by linarith) o1 o2 o3 o4 e hel
  · filter_upwards [hcell j hj z hz u hu] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right hC₂ (normalizedL2On_nonneg _ _))
  · by_contra! hcon
    exact hlow ⟨z, hz, hcon⟩
  · refine cube_testCutoff_subset (by omega) hj hz (((chainA_cube_subset _ (by omega : l ≤ l + 2 + b₀)).trans hsub) ?_)
    exact mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)

end ScalarMultifractal.Levels.OneParent
