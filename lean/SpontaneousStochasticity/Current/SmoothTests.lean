module

public import SpontaneousStochasticity.Current.TestPairing
public import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Current.MollifierDerivative

/-! # Smooth stream tests as scalar load pairings -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Algsuperdiff.Section4.Support Filter Homogenization MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)}

/-- The scalar divergence of a smooth compactly supported vector test is a valid load. -/
theorem current_test_divergence_memLp {G : Vec d → Vec d}
    (hG : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x i) ∧
      HasCompactSupport (fun x => G x i)) :
    MemLp (fun x => ∑ i : Fin d, fderiv ℝ (fun y => G y i) x (basisVec i))
      2 (volume.restrict U) := by
  let g (i : Fin d) (x : Vec d) := fderiv ℝ (fun y => G y i) x (basisVec i)
  have hg (i : Fin d) : MemLp (g i) 2 (volume.restrict U) :=
    (((hG i).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hG i).2.fderiv_apply (𝕜 := ℝ) (basisVec i))
  convert memLp_finsetSum' Finset.univ (fun i _ => hg i) using 1
  funext x
  exact (Finset.sum_apply x Finset.univ g).symm

/-- Weak differentiation tested against a smooth compactly supported vector field. -/
theorem current_smooth_gradient_pairing (hU : MeasurableSet U) (v : H10Function U)
    {G : Vec d → Vec d}
    (hG : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x i) ∧
      HasCompactSupport (fun x => G x i)) :
    (∫ x in U, vecDot (v.toH1Function.grad x) (G x)) =
      -(∫ x in U, v.toH1Function.toScalarL2 x *
        ∑ i : Fin d, fderiv ℝ (fun y => G y i) x (basisVec i)) := by
  have h := current_smooth_gradient_pairing_tendsto hU hG
    (v := fun _ => v) (u := v.toH1Function.toScalarL2) tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Inserting a scalar load by its square-integrable representative gives the
set integral against the original test function. -/
theorem current_inner_test_load {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (v : ScalarL2 U) : inner ℝ v (hf.toLp f) = ∫ x in U, v x * f x :=
  (L2.inner_def v (hf.toLp f)).trans <|
    integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by
      change inner ℝ (v x) (hf.toLp f x) = _
      rw [Real.inner_apply, hx])

/-- A pointwise bound on a test controls the norm of its load on a finite measure set. -/
theorem current_test_load_norm_le [IsFiniteMeasure (volume.restrict U)]
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |f x| ≤ A) :
    ‖hf.toLp f‖ ≤ (measureUnivNNReal (volume.restrict U) : ℝ) ^ (2⁻¹ : ℝ) * A := by
  simpa only [ENNReal.toReal_ofNat] using
    (Lp.norm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hA
      (hf.coeFn_toLp.mono fun x hx => by rw [hx, Real.norm_eq_abs]; exact hbound x))

/-- The derivative bound of each coordinate gives a uniform scalar bound on
the divergence of the canonical smooth tests. -/
theorem current_exists_mollified_divergence_bound {G : Vec d → Vec d} (hG : Continuous G)
    {alpha K : ℝ} (hα : 0 ≤ alpha) (hK : 0 ≤ K) (hHolder : HolderSeminormBoundOn Set.univ alpha K G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ eps > 0, ∀ x,
      |∑ i : Fin d, fderiv ℝ (fun y =>
        convolutionVec ((current_bump eps).normed volume) G y i) x (basisVec i)| ≤
        B * eps ^ (alpha - 1) := by
  classical
  choose C hC hderiv using fun i : Fin d => current_exists_convolutionVec_deriv_bound (basisVec i)
  refine ⟨(∑ i : Fin d, C i * K), Finset.sum_nonneg fun i _ => mul_nonneg (hC i) hK, ?_⟩
  intro eps heps x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hderiv i hG hα hK hHolder eps heps x i

/-- The error from replacing a potential by its nearby comparison potential
vanishes on the changing smooth tests at the slower scale. -/
theorem current_mollified_potential_comparison [IsFiniteMeasure (volume.restrict U)]
    {G : Vec d → Vec d} (hG : Continuous G) (hGc : HasCompactSupport G)
    {alpha K rho B : ℝ} (hα : 0 ≤ alpha) (hK : 0 ≤ K) (hrho : 0 < rho) (hB : 0 ≤ B)
    (hHolder : HolderSeminormBoundOn Set.univ alpha K G)
    (nu : ℕ → {t : ℝ // 0 < t}) (hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0))
    (v z : ℕ → ScalarL2 U) (hclose : ∀ᶠ n in atTop, ‖v n - z n‖ ≤ B * (nu n).1 ^ (2 * rho)) :
    let F n := convolutionVec ((current_bump ((nu n).1 ^ rho)).normed volume) G
    let div n (x : Vec d) := ∑ k : Fin d, fderiv ℝ (fun y => F n y k) x (basisVec k)
    Tendsto (fun n => (-(∫ x in U, v n x * div n x)) - (-(∫ x in U, z n x * div n x)))
      atTop (𝓝 0) := by
  intro F div
  obtain ⟨C, hC, hderiv⟩ := current_exists_mollified_divergence_bound hG hα hK hHolder
  let scale := (measureUnivNNReal (volume.restrict U) : ℝ) ^ (2⁻¹ : ℝ)
  let delta := rho * (1 + alpha)
  have hdelta : 0 < delta := mul_pos hrho (by linarith)
  have hlim : Tendsto (fun n => (B * (scale * C)) * (nu n).1 ^ delta) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hnu.rpow_const_nhds_zero hdelta).const_mul (B * (scale * C))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hclose] with n hn
  let eps := (nu n).1 ^ rho
  have heps : 0 < eps := Real.rpow_pos_of_pos (nu n).2 _
  have hs (k : Fin d) := current_convolutionVec_component_smooth hG hGc (current_bump eps) k
  have hlp : MemLp (div n) 2 (volume.restrict U) := current_test_divergence_memLp hs
  have hnorm := current_test_load_norm_le hlp
    (show 0 ≤ C * eps ^ (alpha - 1) by positivity) (hderiv eps heps)
  rw [← current_inner_test_load hlp (v n), ← current_inner_test_load hlp (z n), neg_sub_neg]
  rw [← inner_sub_left, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ (z n - v n) (hlp.toLp (div n))‖ ≤ ‖z n - v n‖ * ‖hlp.toLp (div n)‖ :=
      norm_inner_le_norm _ _
    _ ≤ (B * (nu n).1 ^ (2 * rho)) * (scale * (C * eps ^ (alpha - 1))) := by
      rw [norm_sub_rev]
      exact mul_le_mul hn hnorm (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg (nu n).2.le _))
    _ = _ := by
      dsimp only [eps, delta]
      rw [← Real.rpow_mul (nu n).2.le]
      calc
        _ = (B * (scale * C)) * ((nu n).1 ^ (2 * rho) * (nu n).1 ^ (rho * (alpha - 1))) := by ring
        _ = _ := by
          rw [← Real.rpow_add (nu n).2]
          congr 2
          ring

end SpontaneousStochasticity.Current
