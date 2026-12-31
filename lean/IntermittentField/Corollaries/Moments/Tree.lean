module

public import IntermittentField.Corollaries.Moments.Poly
public import AnomalousScaling.Frozen.Defs.growthExponent
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_Prec
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.integral_prod_norm_rpow_brownianSL_tree

/-! # The tree moments of the limit family (`06:131`)

For the limit family `Y ω i = (𝐅(v_i), e^{-λ_i} 𝐅(v_i)ᵗ 𝐅(v_i))` of a marked tree, the expectations of
`momP` and `momQ` are the two formulas of `integral_prod_norm_rpow_brownianSL_tree`, rewritten with
`A_d(p) = p(p+d)/(2(d+2))` and `b = b₁`. -/

public section

open MeasureTheory Homogenization Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField.Corollaries.Moments

variable {d : ℕ}

/-- The limit pair `(𝐅(v_i), e^{-L_i} 𝐅(v_i)ᵗ 𝐅(v_i))` of the mark `i`. -/
@[expose] noncomputable def treeY {m : ℕ} (T : MatrixChaos.RootedMetricTree m) {Ω : Type*}
    (Ξ : Sym2 T.V → Ω → Mat d) (L : Fin m → ℝ) (ω : Ω) : Fin m → Mat d × Mat d := fun i ↦
  (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
    Real.exp (-L i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
      T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))

theorem vecNorm_eq (x : Vec d) : Book.Ch02.vecNorm x = MatrixChaos.euclidNorm x := by
  rw [Book.Ch02.vecNorm, EuclideanSpace.norm_eq, MatrixChaos.euclidNorm, dotProduct]
  simp [pow_two]

private theorem vecDot_gram (B : Mat d) (c : ℝ) (e : Vec d) :
    vecDot e (matVecMul (c • (B.transpose * B)) e) = c * MatrixChaos.euclidNorm (B.mulVec e) ^ 2 := by
  have h1 : vecDot e (matVecMul (c • (B.transpose * B)) e) =
      e ⬝ᵥ (c • (B.transpose * B)).mulVec e := rfl
  rw [h1, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, MatrixChaos.euclidNorm, Real.sq_sqrt (by
      unfold dotProduct; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _), smul_eq_mul]


theorem euclid_self (e : Vec d) (he : Book.Ch02.vecNorm e = 1) : e ⬝ᵥ e = 1 := by
  have := congrArg (· ^ 2) he
  simp only [one_pow] at this
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq] at this
  exact this

theorem bK_one (hd : 2 ≤ d) : MatrixChaos.bK d 1 = 1 / ((d : ℝ) + 2) := by
  have : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold MatrixChaos.bK
  field_simp
  ring

open Classical in
/-- The two tree moments of the limit family, in the form of the statements of `tendsto_moments_*`. -/
theorem integral_mom_treeY (hd : 2 ≤ d) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {m : ℕ} (T : MatrixChaos.RootedMetricTree m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ξ : Sym2 T.V → Ω → Mat d}
    (hΞ : MatrixChaos.IsEdgeFamily T P Ξ P₀ (MatrixChaos.brownianSL hG₀))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) {L : Fin m → ℝ} (hL : T.height = L)
    (p q : Fin m → ℝ) :
    ∫ ω, momP e p (treeY T Ξ L ω) ∂P = Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
        AnomalousScaling.growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0)) ∧
    ∫ ω, momQ e q (treeY T Ξ L ω) ∂P = Real.exp (2 * MatrixChaos.bK d 1 *
      ∑ᶠ E ∈ T.G.edgeSet, T.len E * ((∑ i, if T.Prec E (T.mark i) then q i else 0) *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1))) := by
  classical
  obtain ⟨h1, h2⟩ := MatrixChaos.integral_prod_norm_rpow_brownianSL_tree hd hG₀ T hΞ (e := e)
    (euclid_self e he)
  constructor
  · have : ∀ ω, momP e p (treeY T Ξ L ω) = ∏ i, MatrixChaos.euclidNorm
        (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ p i := fun ω ↦ by
      simp only [momP, treeY, vecNorm_eq]; rfl
    simp only [this]
    rw [(h1 p).2]
    congr 1
    refine finsum_congr fun E ↦ finsum_congr fun _ ↦ ?_
    rw [MatrixChaos.chatAExp_eq hd]
    rfl
  · have : ∀ ω, momQ e q (treeY T Ξ L ω) = ∏ i, (Real.exp (-T.height i) *
        MatrixChaos.euclidNorm (T.edgeProduct (fun E => Ξ E ω) (T.mark i) *ᵥ e) ^ 2) ^ q i :=
      fun ω ↦ by
        simp only [momQ, treeY, vecDot_gram, hL]
        exact max_eq_left (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg
          (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) _)
    simp only [this]
    rw [(h2 q).2, MatrixChaos.bHat_eq hd, bK_one hd]
    congr 2
    refine finsum_congr fun E ↦ finsum_congr fun _ ↦ ?_
    ring

end IntermittentField.Corollaries.Moments
