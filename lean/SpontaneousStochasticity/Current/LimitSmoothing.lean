module

public import SpontaneousStochasticity.Current.SmoothTests
import SpontaneousStochasticity.Current.VariableSmoothing
import SpontaneousStochasticity.Current.LimitTransfer

/-! # Convergence of changing smooth tests on the finite-form loads -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Algsuperdiff.Section4.Support Filter Homogenization MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

private theorem current_smooth_div_sub (G F : Vec d → Vec d)
    (hG : ∀ i : Fin d, Differentiable ℝ (fun x => G x i))
    (hF : ∀ i : Fin d, Differentiable ℝ (fun x => F x i)) (x : Vec d) :
    (∑ i : Fin d, fderiv ℝ (fun y => (G - F) y i) x (basisVec i)) =
      (∑ i : Fin d, fderiv ℝ (fun y => G y i) x (basisVec i)) -
      (∑ i : Fin d, fderiv ℝ (fun y => F y i) x (basisVec i)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, fderiv_fun_sub (hG i).differentiableAt (hF i).differentiableAt, sub_apply]

/-- At uniformly finite-form loads, mollifiers whose radii tend to zero can be
used in place of fixed smooth tests in the weak limit. -/
theorem current_limit_variable_smoothing {v : ℕ → ScalarL2 U} {u : ScalarL2 U}
    (hv : ∀ f : ScalarL2 U, Tendsto (fun n => inner ℝ (v n) f) atTop (𝓝 (inner ℝ u f)))
    {G : Vec d → Vec d} (hG : Continuous G) (hGc : HasCompactSupport G)
    {beta alpha K C : ℝ} (hβ : 0 ≤ beta) (hβα : beta < alpha) (hK : 0 ≤ K)
    (hHolder : HolderSeminormBoundOn Set.univ alpha K G)
    (hbound : ∀ n (F : Vec d → Vec d),
      (∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k)) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∀ x ∈ U, ‖HilbertVec.ofVec (F x)‖ ≤ a) →
      (∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (F x - F y)‖ ≤
        b * ‖HilbertVec.ofVec (x - y)‖ ^ beta) →
      |∫ x in U, v n x * ∑ k : Fin d, fderiv ℝ (fun y => F y k) x (basisVec k)| ≤ C * (a + b))
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n) (heps0 : Tendsto eps atTop (𝓝 0)) {value : ℝ} :
    let F (e : ℝ) := convolutionVec ((current_bump e).normed volume) G
    let div (e : ℝ) (x : Vec d) := ∑ k : Fin d, fderiv ℝ (fun y => F e y k) x (basisVec k)
    Tendsto (fun e => -(∫ x in U, u x * div e x)) (𝓝[>] (0 : ℝ)) (𝓝 value) →
    Tendsto (fun n => -(∫ x in U, v n x * div (eps n) x)) atTop (𝓝 value) := by
  intro F div hval
  let a := (d : ℝ) * K
  let b := (d : ℝ) * (2 * K)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hα : 0 < alpha := lt_of_le_of_lt hβ hβα
  have hdiff : 0 < alpha - beta := sub_pos.mpr hβα
  let err e := C * (2 * a * e ^ alpha + 2 * b * e ^ (alpha - beta))
  have hpow (z : ℝ) (hz : 0 < z) : Tendsto (fun e : ℝ => e ^ z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const 0 z (Or.inr hz.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow hz.ne'] using hh
  have herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [err, mul_zero, add_zero] using
      (((hpow alpha hα).const_mul (2 * a)).add ((hpow _ hdiff).const_mul (2 * b))).const_mul C
  have hsm (e : ℝ) (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => F e x k) ∧
      HasCompactSupport (fun x => F e x k) :=
    current_convolutionVec_component_smooth hG hGc (current_bump e) k
  have hlp (e : ℝ) : MemLp (div e) 2 (volume.restrict U) := current_test_divergence_memLp (hsm e)
  apply current_tendsto_of_approximating_pairings
    (aSmooth := fun e n => -(∫ x in U, v n x * div e x)) hval herr
  intro e he
  refine ⟨?_, ?_⟩
  · have hh := hv ((hlp e).toLp (div e))
    simp only [current_inner_test_load] at hh
    exact hh.neg
  filter_upwards [heps0.eventually (gt_mem_nhds he)] with n hn
  obtain ⟨h₁, h₂⟩ := current_smoothed_test_error hG hK hβ hβα hHolder (heps n)
  obtain ⟨h₃, h₄⟩ := current_smoothed_test_error hG hK hβ hβα hHolder he
  let E := F (eps n) - F e
  have hsmE (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => E x k) ∧
      HasCompactSupport (fun x => E x k) :=
    ⟨(hsm _ k).1.sub (hsm _ k).1, (hsm _ k).2.sub (hsm _ k).2⟩
  have hadd (x : Vec d) : E x = (F (eps n) - G) x - (F e - G) x := by
    simp only [E, Pi.sub_apply]
    abel
  have hA (x : Vec d) : ‖HilbertVec.ofVec (E x)‖ ≤ 2 * a * e ^ alpha := by
    rw [hadd]
    change ‖HilbertVec.ofVec ((F (eps n) - G) x) - HilbertVec.ofVec ((F e - G) x)‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (h₁ x) (h₃ x)).trans ?_)
    have hx := Real.rpow_le_rpow (heps n).le hn.le hα.le
    calc
      a * eps n ^ alpha + a * e ^ alpha ≤ a * e ^ alpha + a * e ^ alpha :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) le_rfl
      _ = _ := by ring
  have hL (x y : Vec d) : ‖HilbertVec.ofVec (E x - E y)‖ ≤
      2 * b * e ^ (alpha - beta) * ‖HilbertVec.ofVec (x - y)‖ ^ beta := by
    rw [hadd x, hadd y]
    rw [show ∀ x₁ x₂ y₁ y₂ : Vec d, (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) by
      intros; abel]
    change ‖HilbertVec.ofVec ((F (eps n) - G) x - (F (eps n) - G) y) -
      HilbertVec.ofVec ((F e - G) x - (F e - G) y)‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (h₂ x y) (h₄ x y)).trans ?_)
    have hx := Real.rpow_le_rpow (heps n).le hn.le hdiff.le
    let D := ‖HilbertVec.ofVec (x - y)‖ ^ beta
    calc
      (b * eps n ^ (alpha - beta)) * D + b * e ^ (alpha - beta) * D ≤
          b * e ^ (alpha - beta) * D + b * e ^ (alpha - beta) * D :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hb)
          (show 0 ≤ D from Real.rpow_nonneg (norm_nonneg _) _)) le_rfl
      _ = _ := by ring
  have heq : dist (-(∫ x in U, v n x * div (eps n) x)) (-(∫ x in U, v n x * div e x)) =
      |∫ x in U, v n x * ∑ k : Fin d, fderiv ℝ (fun y => E y k) x (basisVec k)| := by
    rw [dist_neg_neg, Real.dist_eq]
    have h₅ : Integrable (fun x => v n x * div (eps n) x) (volume.restrict U) :=
      (Lp.memLp (v n)).integrable_mul (hlp (eps n))
    have h₆ : Integrable (fun x => v n x * div e x) (volume.restrict U) :=
      (Lp.memLp (v n)).integrable_mul (hlp e)
    rw [← integral_sub h₅ h₆]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change v n x * div (eps n) x - v n x * div e x =
      v n x * ∑ k : Fin d, fderiv ℝ (fun y => (F (eps n) - F e) y k) x (basisVec k)
    rw [current_smooth_div_sub _ _ (fun k => (hsm (eps n) k).1.differentiable (by simp))
      (fun k => (hsm e k).1.differentiable (by simp)), mul_sub]
  rw [heq]
  exact hbound n E hsmE _ _ (by positivity) (by positivity) (fun x _ => hA x) (fun x _ y _ => hL x y)

end SpontaneousStochasticity.Current
