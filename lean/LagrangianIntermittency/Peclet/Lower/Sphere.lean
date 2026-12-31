module

public import LagrangianIntermittency.Peclet.Lower.Final

import LagrangianIntermittency.Common.Elementary
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The sphere moment `∫ |w·ξ|^p dσ = κ |w|^p` and the lower bound of Theorem 3.13 (`sections/05:69-74`)

The moment of `ξ ↦ |u·ξ|^p` is the same for all unit `u` (a reflection maps `u` to `v` and `σ` is
rotation invariant), so `∫ |w·ξ|^p dσ = κ |w|^p` with `κ = ∫ |ξ_i|^p dσ`, positive by Jensen
(`κ ≥ d^{-p/2}`). With `lipec_lower_of_moment` this gives `lipec_lower`. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField IntermittentField.Dimension
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- **Jensen** (`sections/05-peclet.tex:107-109`): `∫ |ξ_i|^p dσ ≥ (∫ ξ_i² dσ)^{p/2} = d^{-p/2}`. -/
theorem lipec_coord_moment_ge (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) (i : Fin d) :
    ((d : ℝ)⁻¹) ^ (p / 2) ≤ ∫ ξ : USphere d, |ξ.1 i| ^ p ∂sphereProb d := by
  have hP := isProbabilityMeasure_sphereProb hd
  have hc : Continuous fun ξ : USphere d ↦ ξ.1 i ^ 2 :=
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).pow 2
  have e : ∀ ξ : USphere d, |ξ.1 i| ^ p = (ξ.1 i ^ 2) ^ (p / 2) := fun ξ ↦ by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have hJ := ConvexOn.map_integral_le (μ := sphereProb d) (f := fun ξ : USphere d ↦ ξ.1 i ^ 2)
    (convexOn_rpow (by linarith : 1 ≤ p / 2))
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    isClosed_Ici (Filter.Eventually.of_forall fun ξ ↦ sq_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have h2 : ∫ ξ : USphere d, ξ.1 i ^ 2 ∂sphereProb d = (d : ℝ)⁻¹ := by
    simpa [sq] using integral_coord_mul hd i i
  simp only at hJ
  rw [h2] at hJ
  simp_rw [e]
  exact hJ

/-- The `p`-th moment of `ξ ↦ ⟪x, ξ⟫` on the sphere. -/
private noncomputable def lipecMom (d : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ : USphere d, |inner ℝ x ξ.1| ^ p ∂sphereProb d

private theorem lipecMom_cont (p : ℝ) (hp : 0 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun ξ : USphere d ↦ |inner ℝ x ξ.1| ^ p :=
  (continuous_abs.comp (continuous_const.inner continuous_subtype_val)).rpow_const
    fun _ ↦ Or.inr hp

private theorem lipecMom_eq_of_norm_eq (p : ℝ) (hp : 0 ≤ p) {u v : EuclideanSpace ℝ (Fin d)}
    (h : ‖u‖ = ‖v‖) : lipecMom d p u = lipecMom d p v := by
  set L := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hL : L u = v := Submodule.reflection_sub h
  have := integral_comp_sphereMap L (g := fun ξ : USphere d ↦ |inner ℝ v ξ.1| ^ p)
    (lipecMom_cont p hp v)
  have e : ∀ ξ : USphere d, inner ℝ v (sphereMap L ξ).1 = inner ℝ u ξ.1 := fun ξ ↦ by
    change inner ℝ v (L ξ.1) = _
    rw [← hL, L.inner_map_map]
  unfold lipecMom
  simp_rw [e] at this
  exact this

private theorem lipecMom_smul (p : ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lipecMom d p (c • x) = |c| ^ p * lipecMom d p x := by
  unfold lipecMom
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [real_inner_smul_left, abs_mul, Real.mul_rpow, abs_nonneg]

/-- **Sphere moment** (`sections/05:69`): `∫ |w·ξ|^p dσ(ξ) = κ_{d,p} |w|^p` for `p ≥ 2`, with
`κ_{d,p} > 0`. -/
theorem lipec_sphere_moment (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 2 ≤ p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : Vec d,
      ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p ∂sphereProb d =
        κ * Book.Ch02.vecNorm w ^ p := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hpos : 0 < lipecMom d p e := by
    refine (Real.rpow_pos_of_pos (by positivity) (p / 2)).trans_le
      ((lipec_coord_moment_ge hd hp ⟨0, hd⟩).trans_eq ?_)
    simp [lipecMom, e, EuclideanSpace.inner_single_left]
  refine ⟨lipecMom d p e, hpos, fun w ↦ ?_⟩
  have h : ∫ ξ : USphere d, |vecDot w (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))| ^ p ∂sphereProb d =
      lipecMom d p (WithLp.toLp 2 w) := by simp_rw [lipecMom, Common.vecDot_eq_inner]
  rw [h]
  change _ = _ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ^ p
  generalize (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) = x
  by_cases hx : x = 0
  · subst hx
    simp [lipecMom, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h1 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h2 : ‖‖x‖⁻¹ • x‖ = ‖e‖ := by rw [norm_smul, he]; simp [hn]
    conv_lhs => rw [h1, lipecMom_smul, lipecMom_eq_of_norm_eq p (by linarith) h2]
    simp [mul_comm]

/-- **Lower bound for `G_p`** (Theorem 3.13, `sections/05:69-74`): `c_{γ,p} Pe_m^{A_d(p)(1-C₁/h)} ≤ G_p(m)`
for `Pe_m ≥ 4`. -/
theorem lipec_lower (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C₁ γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₁ ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp : ℝ, 0 < cγp ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m →
      ENNReal.ofReal (cγp * pecletNumber M m ^ (growthExponent d p * (1 - C₁ / blockLength κ γ))) ≤
        pointwiseGradMoment M p m :=
  lipec_lower_of_moment d hd (lipec_sphere_moment d (by omega)) cstar hcstar κ hκ

end LagrangianIntermittency.Peclet
