module

public import IntermittentField.Corollaries.Moments.Poly

/-! # The pair test functions of the fusion limit (`06:131`)

`pairMom e r x = |x.1.1 e|^{r 0} |x.2.1 e|^{r 1}` on `(Mat d × Mat d) × (Mat d × Mat d)` is the function
`momP e r` of the pair `![x.1, x.2]`; it is nonnegative, continuous and of polynomial growth. -/

public section

open Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Moments

variable {d : ℕ}

/-- `|x.1.1 e|^{r 0} |x.2.1 e|^{r 1}`. -/
@[expose] noncomputable def pairMom (e : Vec d) (r : Fin 2 → ℝ) (x : (Mat d × Mat d) × (Mat d × Mat d)) :
    ℝ := momP e r ![x.1, x.2]

theorem pairMom_eq (e : Vec d) (r : Fin 2 → ℝ) (x : (Mat d × Mat d) × (Mat d × Mat d)) :
    pairMom e r x = Book.Ch02.vecNorm (matVecMul x.1.1 e) ^ r 0 *
      Book.Ch02.vecNorm (matVecMul x.2.1 e) ^ r 1 := by
  simp [pairMom, momP, Fin.prod_univ_two]

theorem pairMom_nonneg (e : Vec d) (r : Fin 2 → ℝ) (x : (Mat d × Mat d) × (Mat d × Mat d)) :
    0 ≤ pairMom e r x := momP_nonneg _ _ _

theorem continuous_pairMom (e : Vec d) {r : Fin 2 → ℝ} (hr : ∀ i, 0 ≤ r i) :
    Continuous (pairMom e r) := by
  refine (continuous_momP e hr).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem pairMom_growth (e : Vec d) {r : Fin 2 → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ∃ Cg s : ℝ, ∀ x : (Mat d × Mat d) × (Mat d × Mat d), |pairMom e r x| ≤ Cg * (1 + ‖x‖ ^ s) := by
  obtain ⟨C, s, hC, hs, hb⟩ := momP_growth e hr
  refine ⟨C, s, fun x ↦ (hb _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.rpow_le_rpow (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_) hs) _) hC)⟩
  fin_cases i
  · exact norm_fst_le x
  · exact norm_snd_le x

end IntermittentField.Corollaries.Moments
