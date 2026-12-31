module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.FamilySummable
import Mathlib.Analysis.MeanInequalities

/-!
# Constant perturbations of weighted families

The weighted-family estimate in AZ §5.4, source lines 141–144.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory

namespace AnomalousScaling

variable {d : ℕ}

theorem sqrt_tsum_le_add_of_sqrt_le {w f g : ℤ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hwSum : Summable w)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hfSum : Summable fun k ↦ w k * f k)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hle : ∀ k, Real.sqrt (g k) ≤ α * Real.sqrt (f k) + β) :
    Real.sqrt (∑' k, w k * g k) ≤
      α * Real.sqrt (∑' k, w k * f k) + Real.sqrt (∑' k, w k) * β := by
  let F : ℤ → ℝ := fun k ↦ α * Real.sqrt (w k * f k)
  let G : ℤ → ℝ := fun k ↦ β * Real.sqrt (w k)
  have hF0 (k : ℤ) : 0 ≤ F k := mul_nonneg hα (Real.sqrt_nonneg _)
  have hG0 (k : ℤ) : 0 ≤ G k := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hF (k : ℤ) : F k ^ (2 : ℝ) = α ^ 2 * (w k * f k) := by
    rw [Real.rpow_two, show F k = α * Real.sqrt (w k * f k) from rfl, mul_pow,
      Real.sq_sqrt (mul_nonneg (hw k) (hf k))]
  have hG (k : ℤ) : G k ^ (2 : ℝ) = β ^ 2 * w k := by
    rw [Real.rpow_two, show G k = β * Real.sqrt (w k) from rfl, mul_pow, Real.sq_sqrt (hw k)]
  obtain ⟨hSum, h⟩ := Real.Lp_add_le_tsum_of_nonneg (p := 2) (by norm_num) hF0 hG0
    ((hfSum.mul_left (α ^ 2)).congr (fun k ↦ (hF k).symm))
    ((hwSum.mul_left (β ^ 2)).congr (fun k ↦ (hG k).symm))
  have hterm (k : ℤ) : w k * g k ≤ (F k + G k) ^ (2 : ℝ) := by
    have hs := mul_le_mul_of_nonneg_left (hle k) (Real.sqrt_nonneg (w k))
    have hs' : Real.sqrt (w k * g k) ≤ F k + G k := by
      rw [Real.sqrt_mul (hw k)]
      unfold F G
      rw [Real.sqrt_mul (hw k)]
      exact hs.trans_eq (by ring)
    rw [Real.rpow_two, ← Real.sq_sqrt (mul_nonneg (hw k) (hg k))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 2
  have hgSum : Summable fun k ↦ w k * g k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw k) (hg k)) hterm hSum
  refine (Real.sqrt_le_sqrt (hgSum.tsum_le_tsum hterm hSum)).trans ?_
  simpa only [← Real.sqrt_eq_rpow, hF, hG, tsum_mul_left, Real.sqrt_mul (sq_nonneg α),
    Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hα, Real.sqrt_sq hβ,
    mul_comm β] using h

/-- AZ Lemma l.pre.perturb (a), the weighted bound. -/
theorem familyError_add_constant_skew {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {A : ℤ → Set (Set (Vec d))} {w : ℤ → ℝ}
    (hA : IsWeightedFamily A w) (hU : ∀ k, ∀ Q ∈ A k, Q ⊆ U) {H : Mat d}
    (hH : matTranspose H = -H) {σ σ' ϑ : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hϑ : |σ' / σ - 1| ≤ ϑ) (hϑ' : ϑ ≤ 1 / 4) :
    familyError A w (fun x ↦ a x + H) σ' ≤
      Real.sqrt 5 * (1 + σ⁻¹ * matrixOperatorNorm H) * familyError A w a σ +
        Real.sqrt (∑' k, w k) * (Real.sqrt 5 * (σ⁻¹ * matrixOperatorNorm H) + 2 * ϑ) := by
  let D := σ⁻¹ * matrixOperatorNorm H
  let α := Real.sqrt 5 * (1 + D)
  let β := Real.sqrt 5 * D + 2 * ϑ
  let c := Real.sqrt σ / Real.sqrt σ'
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg H)
  have ht : 0 ≤ ϑ := (abs_nonneg _).trans hϑ
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcSq : c ^ 2 ≤ 4 / 3 := by
    have hratio : (3 / 4 : ℝ) ≤ σ' / σ := by linarith [(abs_le.1 hϑ).1]
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hσ'.le, div_le_iff₀ hσ']
    have h := (le_div_iff₀ hσ).1 hratio
    linarith
  have hc₁ : c * (1 + ϑ) ≤ Real.sqrt 5 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    calc
      _ ≤ (4 / 3 : ℝ) * (5 / 4) ^ 2 :=
        mul_le_mul hcSq (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (sq_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have hc₂ : c ≤ 2 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (hcSq.trans (by norm_num))
  have hc₃ : c ≤ Real.sqrt 5 := by
    calc
      c = c * 1 := (mul_one c).symm
      _ ≤ c * (1 + ϑ) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ _ := hc₁
  have hpoint (k : ℤ) (Q : Set (Vec d)) (hQ : Q ∈ A k) :
      Real.sqrt (coarseJ Q (fun x ↦ a x + H) σ') ≤ α * Real.sqrt (coarseJ Q a σ) + β := by
    have hsub := hU k Q hQ
    obtain ⟨R, hR, x, rfl⟩ := hA.2.2.1 k Q hQ
    have haQ : IsUniformlyElliptic (rotCube R x k) a := by
      obtain ⟨hm, lam, hlam, hae⟩ := ha
      exact ⟨fun i j ↦ (hm i j).mono_measure (Measure.restrict_mono hsub le_rfl),
        lam, hlam, ae_restrict_of_ae_restrict_of_subset hsub hae⟩
    let J := coarseJ (rotCube R x k) a σ
    have hJ : 0 ≤ J := coarseJ_nonneg ..
    have hroot : Real.sqrt (1 + J) ≤ 1 + Real.sqrt J := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt hJ]
      linarith [Real.sqrt_nonneg J]
    calc
      _ ≤ c * (Real.sqrt J + (|σ' / σ - 1| + D) * Real.sqrt (1 + J)) :=
        coarseJ_sqrt_add_constant_skew hR haQ hH hσ hσ'
      _ ≤ c * (Real.sqrt J + (ϑ + D) * (1 + Real.sqrt J)) := by gcongr
      _ = (c * (1 + ϑ) * Real.sqrt J + c * D * Real.sqrt J) + (c * D + c * ϑ) := by ring
      _ ≤ (Real.sqrt 5 * Real.sqrt J + Real.sqrt 5 * D * Real.sqrt J) +
          (Real.sqrt 5 * D + 2 * ϑ) := by gcongr
      _ = _ := by dsimp [α, β]; ring
  let f : ℤ → ℝ := fun k ↦ sSup ((fun Q ↦ coarseJ Q a σ) '' A k)
  let g : ℤ → ℝ := fun k ↦ sSup ((fun Q ↦ coarseJ Q (fun x ↦ a x + H) σ') '' A k)
  have hf (k : ℤ) : 0 ≤ f k :=
    Real.sSup_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ coarseJ_nonneg Q a σ
  have hg (k : ℤ) : 0 ≤ g k :=
    Real.sSup_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ coarseJ_nonneg Q _ σ'
  have hle (k : ℤ) : Real.sqrt (g k) ≤ α * Real.sqrt (f k) + β := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, Real.sSup_le ?_ (sq_nonneg _)⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hmem : coarseJ Q a σ ≤ f k :=
      le_csSup ((hA.2.1 k).image _).bddAbove ⟨Q, hQ, rfl⟩
    exact (Real.sqrt_le_iff.1 ((hpoint k Q hQ).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmem) hα) β))).2
  exact sqrt_tsum_le_add_of_sqrt_le hA.2.2.2.1 hA.2.2.2.2 hf hg
    (perturb_familyError_summable ha hA hU hσ) hα hβ hle

end AnomalousScaling
