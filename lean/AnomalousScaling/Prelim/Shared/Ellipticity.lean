module

public import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section3.Provider.ErrorComparison.HalfScaleExponentBridge
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.Localize.GaugeAntitone
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-!
# Coarse-grained ellipticity from the homogenization error

AZ display `(e.loc.ellip)`, `sections/12-local-stability.tex:151-154`: with
`e' = ℰ_r(Q'; b, σ)`, `σ⁻¹ Λ_{τ,q}(Q'; b) + σ λ_{τ,q}⁻¹(Q'; b) ≤ 4 (1 + e')²` if `q = 2` and
`τ ≥ r`, or `q = 1` and `τ ≥ 2r`. It holds for every `r > 0` (the source takes `r ≤ 1/4`), by
ABK26 (2.63), the monotonicity in the index and the comparison of `q = 1` at `2t` with `q = 2`
at `t`.
-/

public section

open Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section4.Provider.Localize

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- **`(e.loc.ellip)`** (`12:152`). -/
theorem ellipticity_le_of_homogErrorS [NeZero d] {r τ q σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (h : q = 2 ∧ r ≤ τ ∨ q = 1 ∧ 2 * r ≤ τ) (R : Mat d) (x : Vec d) (l : ℤ)
    (b : CoeffField d) :
    σ⁻¹ * upperEllipticity τ (.finite q) R x l b +
        σ * (lowerEllipticity τ (.finite q) R x l b)⁻¹ ≤
      4 * (1 + homogErrorS r R x l b σ) ^ 2 := by
  unfold upperEllipticity lowerEllipticity homogErrorS homogError
  set F := cubeFamily l (rigidPull R x b)
  set Q := originCube d l
  have hmain := max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F hr hσ
  have he := homogenizationErrorOnCube_infinity_two_nonneg Q F (scalarMatrix (d := d) σ) hr
  change _ ≤ 4 * (1 + HomogenizationErrorOnCube Q r .infinity (.finite 2) F
    (scalarMatrix (d := d) σ)) ^ 2
  set e := HomogenizationErrorOnCube Q r .infinity (.finite 2) F (scalarMatrix (d := d) σ)
  -- both cases reduce to the exponent `q = 2` at an index `t ≥ r`
  obtain ⟨t, hrt, hΛ, hlam⟩ : ∃ t, r ≤ t ∧
      LambdaSq Q τ (.finite q) F ≤ LambdaSq Q t (.finite 2) F ∧
      (lambdaSq Q τ (.finite q) F)⁻¹ ≤ (lambdaSq Q t (.finite 2) F)⁻¹ := by
    rcases h with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩
    · exact ⟨τ, hτ, le_rfl, le_rfl⟩
    · have hτ0 : 0 < τ := by linarith
      exact ⟨τ / 2, by linarith, LambdaSq_finite_one_le_half_two Q F hτ0,
        lambdaSq_finite_one_inv_le_half_two Q F hτ0⟩
  have hΛr : LambdaSq Q t (.finite 2) F ≤ LambdaSq Q r (.finite 2) F := by
    rcases eq_or_lt_of_le hrt with rfl | hlt
    · exact le_rfl
    · exact LambdaSq_antitone Q F hr hlt (by norm_num)
  have h1 := (mul_le_mul_of_nonneg_left (hΛ.trans hΛr) (inv_nonneg.2 hσ.le)).trans
    ((le_max_left _ _).trans hmain)
  have h2 := (mul_le_mul_of_nonneg_left
    (hlam.trans (inv_lambdaSq_two_antitone_gauge Q F hr hrt)) hσ.le).trans
    ((le_max_right _ _).trans hmain)
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right hs he
  nlinarith only [h1, h2, h3, he]

end AnomalousScaling.LocalStability
