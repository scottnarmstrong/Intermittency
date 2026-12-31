module

public import IntermittentField.Exponents.Dimension.Sphere
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Moments
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Defs.Seminorms
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The angular matrix of the quadrupole tilt

Step D3 of `sections/13-bshells.tex` (lines 205–209 and 218): the matrices
`𝐀(y) = ½ y₁ (y ⊗ e₁ - e₁ ⊗ y)`, admitted in the tilt for `|y| ≤ 1`, the fourth moments of the
uniform measure on the sphere, and the identity `𝐌 = κ_d 𝐃_q`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField IntermittentField.Dimension
open QuenchedIntermittency.ShellTilt

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- `𝐀(y) = ½ y₁ (y ⊗ e₁ - e₁ ⊗ y)`. -/
@[expose] noncomputable def angularMatrix [NeZero d] (y : Vec d) : Mat d :=
  fun a b ↦ 1 / 2 * y 0 * (y a * (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) * y b)

/-- `𝐃_q = diag(1, -1/(d-1), …, -1/(d-1))`. -/
@[expose] noncomputable def quadStrain (d : ℕ) [NeZero d] : Mat d :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else -(1 / ((d : ℝ) - 1))

/-- `κ_d = (d-1)/(2(d+2))`. -/
@[expose] noncomputable def quadConst (d : ℕ) : ℝ := ((d : ℝ) - 1) / (2 * ((d : ℝ) + 2))

theorem quadConst_pos (hd : 2 ≤ d) : 0 < quadConst d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by positivity)

/-- `𝐀(y) : B = y₁ y·Be₁` for antisymmetric `B`. -/
theorem matInner_angularMatrix [NeZero d] (y : Vec d) {B : Mat d} (hB : B.transpose = -B) :
    matInner (angularMatrix y) B = y 0 * vecDot y (matVecMul B (Pi.single 0 1)) := by
  have hs (a b : Fin d) : B b a = -B a b := congrFun (congrFun hB a) b
  have h0 (a : Fin d) : matVecMul B (Pi.single 0 1) a = B a 0 := by
    simp [matVecMul, Pi.single_apply]
  have e (a b : Fin d) : angularMatrix y a b * B a b =
      1 / 2 * y 0 * ((if b = 0 then y a * B a b else 0) - if a = 0 then y b * B a b else 0) := by
    unfold angularMatrix
    split_ifs <;> ring
  rw [FirstOrder.dec_matInner_eq]
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, vecDot, h0]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, fun b ↦ hs b 0, mul_neg,
    Finset.sum_neg_distrib]
  ring

theorem abs_apply_le_vecNorm (y : Vec d) (a : Fin d) : |y a| ≤ vecNorm y :=
  (norm_le_pi_norm y a).trans (norm_le_vecNorm y)

/-- For `|y| ≤ 1` the matrix `𝐀(y)` is admitted in the tilt. -/
theorem isTiltMatrix_angularMatrix [NeZero d] {y : Vec d} (hy : vecNorm y ≤ 1) :
    IsTiltMatrix (angularMatrix y) := by
  refine ⟨Matrix.ext fun a b ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, angularMatrix]
    ring
  · have hB0 := matrixOperatorNorm_nonneg B
    have h1 : vecNorm (matVecMul B (Pi.single 0 1 : Vec d)) ≤ matrixOperatorNorm B := by
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans_eq ?_
      rw [show vecNorm (Pi.single 0 1 : Vec d) = 1 by simp [vecNorm], mul_one]
    rw [matInner_angularMatrix y hB, abs_mul]
    refine (mul_le_mul ((abs_apply_le_vecNorm y 0).trans hy)
      ((abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
        (mul_le_mul hy h1 (vecNorm_nonneg _) zero_le_one)) (abs_nonneg _) zero_le_one).trans_eq ?_
    ring

theorem abs_angularMatrix_le [NeZero d] {y : Vec d} (hy : vecNorm y ≤ 1) (a b : Fin d) :
    |angularMatrix y a b| ≤ 1 := by
  have h (i : Fin d) := (abs_apply_le_vecNorm y i).trans hy
  have h1 : |y a * (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) * y b| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e (p : Prop) [Decidable p] : |(if p then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> simp
    nlinarith [h a, h b, e (a = 0), e (b = 0), abs_nonneg (y a), abs_nonneg (y b),
      abs_nonneg (if a = 0 then 1 else 0 : ℝ), abs_nonneg (if b = 0 then 1 else 0 : ℝ)]
  rw [angularMatrix, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [h 0, abs_nonneg (y 0), abs_nonneg
    (y a * (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) * y b)]

/-! ### Moments of the sphere -/

theorem continuous_sphere_coord (i : Fin d) : Continuous fun ξ : USphere d ↦ ξ.1 i := by
  fun_prop

theorem integrable_sphere (hd : 0 < d) {g : USphere d → ℝ} (hg : Continuous g) :
    Integrable g (sphereProb d) := by
  have := isProbabilityMeasure_sphereProb hd
  exact hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The reflection fixing the line of `v`, in coordinates. -/
private theorem reflection_apply (v x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Submodule.span ℝ {v}).reflection x i = 2 * ((∑ k, v k * x k) / ‖v‖ ^ 2) * v i - x i := by
  rw [Submodule.reflection_singleton_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_comm (x _), RCLike.ofReal_real_eq_id, id]
  ring

private theorem moment_odd {i c : Fin d} (h : i ≠ c) (j : Fin d) :
    ∫ ξ : USphere d, ξ.1 i * ξ.1 c * ξ.1 j ^ 2 ∂sphereProb d = 0 := by
  have H := integral_comp_sphereMap (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}).reflection
    (g := fun ξ : USphere d ↦ ξ.1 i * ξ.1 c * ξ.1 j ^ 2) (by fun_prop)
  have e (ξ : USphere d) (k : Fin d) :
      (sphereMap (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}).reflection ξ).1 k =
        if k = i then ξ.1 k else -ξ.1 k := by
    change (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}).reflection ξ.1 k = _
    rw [reflection_apply]
    by_cases hk : k = i
    · subst hk
      simp
      ring
    · simp [hk]
  have hj (ξ : USphere d) : (if j = i then ξ.1 j else -ξ.1 j) ^ 2 = ξ.1 j ^ 2 := by
    split_ifs <;> ring
  simp only [e, hj, ite_true, h.symm, ite_false, mul_neg, neg_mul, integral_neg] at H
  linarith

private theorem moment_pair {a b : Fin d} (hab : a ≠ b) (s t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ξ : USphere d, g (2 * ((s * ξ.1 a + t * ξ.1 b) / (s ^ 2 + t ^ 2)) * s - ξ.1 a) ∂sphereProb d =
      ∫ ξ : USphere d, g (ξ.1 a) ∂sphereProb d := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a s + EuclideanSpace.single b t
  have hv (k : Fin d) : v k = (if k = a then s else 0) + if k = b then t else 0 := by
    simp [v]
  have hn : ‖v‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have e (k : Fin d) : v k ^ 2 = (if k = a then s ^ 2 else 0) + if k = b then t ^ 2 else 0 := by
      rw [hv]
      by_cases h1 : k = a
      · subst h1; simp [hab]
      · simp [h1]
    simp [e, Finset.sum_add_distrib]
  have H := integral_comp_sphereMap (Submodule.span ℝ {v}).reflection
    (g := fun ξ : USphere d ↦ g (ξ.1 a)) (by fun_prop)
  rw [← H]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change g _ = g ((Submodule.span ℝ {v}).reflection ξ.1 a)
  rw [reflection_apply, hn, hv a]
  have e : ∑ k, v k * ξ.1 k = s * ξ.1 a + t * ξ.1 b := by
    simp [hv, add_mul, Finset.sum_add_distrib]
  rw [e]
  simp [hab]

/-- `⨍ ξ_a² ξ_b² = 1/(d(d+2))` for `a ≠ b` and `⨍ ξ_b⁴ = 3/(d(d+2))`. -/
private theorem moment_even (hd : 0 < d) (a b : Fin d) :
    ∫ ξ : USphere d, ξ.1 a ^ 2 * ξ.1 b ^ 2 ∂sphereProb d =
      (if a = b then 3 else 1) / ((d : ℝ) * (d + 2)) := by
  have hi {g : USphere d → ℝ} (hg : Continuous g) := integrable_sphere hd hg
  have key {a : Fin d} (hab : a ≠ b) : ∫ ξ : USphere d, ξ.1 b ^ 2 * ξ.1 b ^ 2 ∂sphereProb d =
      3 * ∫ ξ : USphere d, ξ.1 a ^ 2 * ξ.1 b ^ 2 ∂sphereProb d := by
    have h1 := moment_pair hab 1 1 (g := fun t ↦ t ^ 4) (by fun_prop)
    have h2 := moment_pair hab 1 2 (g := fun t ↦ t ^ 4) (by fun_prop)
    have e1 (ξ : USphere d) : (2 * ((1 * ξ.1 a + 1 * ξ.1 b) / ((1 : ℝ) ^ 2 + 1 ^ 2)) * 1 -
        ξ.1 a) ^ 4 = ξ.1 b ^ 2 * ξ.1 b ^ 2 := by ring
    have e2 (ξ : USphere d) : (2 * ((1 * ξ.1 a + 2 * ξ.1 b) / ((1 : ℝ) ^ 2 + 2 ^ 2)) * 1 -
        ξ.1 a) ^ 4 = 81 / 625 * ξ.1 a ^ 4 + 864 / 625 * (ξ.1 a ^ 2 * ξ.1 b ^ 2) +
          256 / 625 * (ξ.1 b ^ 2 * ξ.1 b ^ 2) + (-432 / 625 * (ξ.1 a * ξ.1 b * ξ.1 a ^ 2) +
          -768 / 625 * (ξ.1 a * ξ.1 b * ξ.1 b ^ 2)) := by ring
    simp only [e1] at h1
    simp only [e2] at h2
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_add (hi (by fun_prop)) (hi (by fun_prop))] at h2
    simp only [integral_const_mul, moment_odd hab] at h2
    linarith
  have hsum : ∑ a, ∫ ξ : USphere d, ξ.1 a ^ 2 * ξ.1 b ^ 2 ∂sphereProb d = 1 / d := by
    rw [← integral_finsetSum _ fun a _ ↦ hi (by fun_prop)]
    have e (ξ : USphere d) : ∑ a, ξ.1 a ^ 2 * ξ.1 b ^ 2 = ξ.1 b * ξ.1 b := by
      have h1 := EuclideanSpace.real_norm_sq_eq ξ.1
      rw [mem_sphere_zero_iff_norm.1 ξ.2] at h1
      rw [← Finset.sum_mul, ← h1]
      ring
    simp only [e, integral_coord_mul hd, ite_true, one_div]
  set m := ∫ ξ : USphere d, ξ.1 b ^ 2 * ξ.1 b ^ 2 ∂sphereProb d with hm
  have h3 (a : Fin d) : ∫ ξ : USphere d, ξ.1 a ^ 2 * ξ.1 b ^ 2 ∂sphereProb d =
      m / 3 + if a = b then 2 * m / 3 else 0 := by
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      ring
    · simp only [hab, ite_false]
      linarith [key hab]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : m = 3 / ((d : ℝ) * (d + 2)) := by
    simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    field_simp at hsum ⊢
    linarith
  rw [h3, hm']
  split_ifs <;> field_simp <;> ring

/-- The angular part `δ_{ib} - d ξ_i ξ_b` of the kernel `∂_b (w_i/|w|^d)`. -/
@[expose] noncomputable def dipoleAngle (i b : Fin d) (ξ : Vec d) : ℝ :=
  (if i = b then 1 else 0) - d * (ξ i * ξ b)

/-- **`𝐌 = κ_d 𝐃_q`** (Step D3, line 218). -/
theorem integral_dipoleAngle_angularMatrix [NeZero d] (hd : 2 ≤ d) (i c : Fin d) :
    ∑ b, ∫ ξ : USphere d, dipoleAngle i b (WithLp.ofLp ξ.1) *
        angularMatrix (WithLp.ofLp ξ.1) b c ∂sphereProb d = -(quadConst d * quadStrain d i c) := by
  have hd0 : 0 < d := by omega
  have hi {g : USphere d → ℝ} (hg : Continuous g) := integrable_sphere hd0 hg
  have hc (b : Fin d) : Continuous fun ξ : USphere d ↦ dipoleAngle i b (WithLp.ofLp ξ.1) *
      angularMatrix (WithLp.ofLp ξ.1) b c := by
    unfold dipoleAngle angularMatrix
    fun_prop
  rw [← integral_finsetSum _ fun b _ ↦ hi (hc b)]
  have e (ξ : USphere d) : ∑ b, dipoleAngle i b (WithLp.ofLp ξ.1) *
      angularMatrix (WithLp.ofLp ξ.1) b c =
        ((1 - d) / 2 * (if c = 0 then 1 else 0)) * (ξ.1 i * ξ.1 0) +
          -(1 / 2 * (if i = 0 then 1 else 0)) * (ξ.1 0 * ξ.1 c) +
          d / 2 * (ξ.1 i * ξ.1 c * ξ.1 0 ^ 2) := by
    have h1 : ∑ b, ξ.1 b * ξ.1 b = 1 := by
      have h1 := EuclideanSpace.real_norm_sq_eq ξ.1
      rw [mem_sphere_zero_iff_norm.1 ξ.2] at h1
      simpa [sq] using h1.symm
    have h2 (b : Fin d) : dipoleAngle i b (WithLp.ofLp ξ.1) *
        angularMatrix (WithLp.ofLp ξ.1) b c =
          (if i = b then 1 / 2 * ξ.1 0 * (ξ.1 b * (if c = 0 then 1 else 0) -
            (if b = 0 then 1 else 0) * ξ.1 c) else 0) -
          (d / 2 * ξ.1 i * ξ.1 0 * (if c = 0 then 1 else 0)) * (ξ.1 b * ξ.1 b) +
          if b = 0 then d / 2 * ξ.1 i * ξ.1 0 * ξ.1 b * ξ.1 c else 0 := by
      unfold dipoleAngle angularMatrix
      split_ifs <;> ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [e]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, integral_coord_mul hd0]
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 1 ≠ 0 := by linarith
  by_cases hic : i = c
  · subst hic
    have h4 := moment_even hd0 i 0
    simp only [show ∀ ξ : USphere d, ξ.1 i * ξ.1 i = ξ.1 i ^ 2 from fun ξ ↦ (sq _).symm, h4,
      quadStrain, quadConst, Matrix.diagonal_apply_eq]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true]
      field_simp
      ring
    · simp only [h0, ite_false]
      field_simp
      ring
  · rw [moment_odd hic, quadStrain, Matrix.diagonal_apply_ne _ hic]
    by_cases h0 : i = 0
    · subst h0
      simp [hic, Ne.symm hic]
    · simp [h0]

end QuenchedIntermittency.ShellQuadrupole
