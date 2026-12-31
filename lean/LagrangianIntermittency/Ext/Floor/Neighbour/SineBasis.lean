module

public import SpontaneousStochasticity.Cellpair.CubeSineDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # The Dirichlet sine basis for the neighbouring-cube comparison

The Lebesgue-normalized product eigenfunctions from SS form an
orthonormal basis. This identifies the spectral coefficients for the
constant-coefficient comparison in `sections/06-floor.tex:135`. -/

public section

open MeasureTheory Set Homogenization SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace

namespace LagrangianIntermittency

private theorem floor_integral_cos_int_pi (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hkp : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hkp]
    simp [integral_cos, Real.sin_int_mul_pi]

private theorem floor_interval_sine_inner (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * m * x) * Real.sin (Real.pi * n * x)) =
      if m = n then 1 / 2 else 0 := by
  have he (x : ℝ) :
      Real.sin (Real.pi * m * x) * Real.sin (Real.pi * n * x) =
        (2 : ℝ)⁻¹ * (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * x) -
          Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * x)) := by
    push_cast
    rw [show ((m : ℝ) - n) * Real.pi * x = Real.pi * m * x - Real.pi * n * x by ring,
      show ((m : ℝ) + n) * Real.pi * x = Real.pi * m * x + Real.pi * n * x by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * x)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * Real.pi * x)) by fun_prop).intervalIntegrable _ _),
    floor_integral_cos_int_pi, floor_integral_cos_int_pi]
  have hadd : (m : ℤ) + n ≠ 0 := by omega
  by_cases h : m = n
  · subst n
    simp [hadd]
  · have hsub : (m : ℤ) - n ≠ 0 := by omega
    simp [h, hadd, hsub]

private theorem floor_sine_coordinate_inner (z : ℝ) {r : ℝ} (hr : 0 < r)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ x in Ioo (z - r / 2) (z + r / 2),
      Real.sin (cellpairSineFrequency r m * (x - (z - r / 2))) *
        Real.sin (cellpairSineFrequency r n * (x - (z - r / 2)))) =
      if m = n then r / 2 else 0 := by
  let a := z - r / 2
  let f (x : ℝ) := Real.sin (Real.pi * m * x) * Real.sin (Real.pi * n * x)
  have he (x : ℝ) :
      Real.sin (cellpairSineFrequency r m * (x - a)) *
        Real.sin (cellpairSineFrequency r n * (x - a)) = f (r⁻¹ * x + (-(r⁻¹ * a))) := by
    dsimp only [f, cellpairSineFrequency]
    have he (k : ℕ) : Real.pi * (k : ℝ) / r * (x - a) =
        Real.pi * k * (r⁻¹ * x + -(r⁻¹ * a)) := by rw [div_eq_mul_inv]; ring
    rw [he m, he n]
  change (∫ x in Ioo a (z + r / 2),
    Real.sin (cellpairSineFrequency r m * (x - a)) *
    Real.sin (cellpairSineFrequency r n * (x - a))) = _
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by dsimp only [a]; linarith : a ≤ z + r / 2)]
  rw [intervalIntegral.integral_comp_mul_add (f := f) (inv_ne_zero hr.ne')]
  have h0 : r⁻¹ * a + -(r⁻¹ * a) = 0 := by ring
  have h1 : r⁻¹ * (z + r / 2) + -(r⁻¹ * a) = 1 := by
    dsimp only [a]
    field_simp
    ring
  rw [h0, h1, inv_inv, show (∫ x in (0 : ℝ)..1, f x) = _ from floor_interval_sine_inner m n hm hn]
  split_ifs <;> ring

/-- The SS cube sine modes are orthonormal for the unnormalized volume on
the cube. -/
theorem floor_orthonormal_cubeSine {d : ℕ} (Q : TriadicCube d) :
    Orthonormal ℝ (cellpairSineLp Q) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  let r := cubeScaleFactor Q
  let z := cubeCenter Q
  have hr : 0 < r := by
    dsimp only [r]
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact mul_pos (by norm_num) (cubeRadius_pos Q)
  rw [L2.inner_def]
  have hprod :
      (∫ x in openCubeSet Q, cellpairDirichletSine z r k.1 x * cellpairDirichletSine z r l.1 x) =
        (2 / r) ^ d * ∏ i : Fin d, if k.1 i = l.1 i then r / 2 else 0 := by
    let a (i : Fin d) (x : ℝ) :=
      Real.sin (cellpairSineFrequency r (k.1 i) * (x - (z i - r / 2)))
    let b (i : Fin d) (x : ℝ) :=
      Real.sin (cellpairSineFrequency r (l.1 i) * (x - (z i - r / 2)))
    have he (x : Vec d) :
        cellpairDirichletSine z r k.1 x * cellpairDirichletSine z r l.1 x =
          (2 / r) ^ d * ∏ i : Fin d, a i (x i) * b i (x i) := by
      rw [cellpair_dirichlet_sine_apply, cellpair_dirichlet_sine_apply, Finset.prod_mul_distrib]
      simp only [a, b]
      rw [show Real.sqrt (2 / r) ^ d * (∏ i : Fin d, Real.sin
          (cellpairSineFrequency r (k.1 i) * (x i - (z i - r / 2)))) *
          (Real.sqrt (2 / r) ^ d * (∏ i : Fin d, Real.sin
          (cellpairSineFrequency r (l.1 i) * (x i - (z i - r / 2))))) =
          (Real.sqrt (2 / r) * Real.sqrt (2 / r)) ^ d *
          (∏ i : Fin d, Real.sin (cellpairSineFrequency r (k.1 i) * (x i - (z i - r / 2)))) *
          (∏ i : Fin d, Real.sin (cellpairSineFrequency r (l.1 i) * (x i - (z i - r / 2)))) by
        rw [mul_pow]; ring, Real.mul_self_sqrt (by positivity)]
      ring
    simp_rw [he]
    rw [integral_const_mul, openCubeSet_eq_pi_Ioo, volume_pi,
      Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _,
      integral_fintype_prod_eq_prod (fun i x => a i x * b i x)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show ((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q = z i - r / 2 by
          dsimp [z, r, cubeCenter]; ring,
        show ((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q = z i + r / 2 by
          dsimp [z, r, cubeCenter]; ring]
    exact floor_sine_coordinate_inner _ hr _ _ (k.2 i) (l.2 i)
  have hae : (fun x => inner ℝ (cellpairSineLp Q k x) (cellpairSineLp Q l x)) =ᵐ[volume.restrict (openCubeSet Q)]
      fun x => cellpairDirichletSine z r k.1 x * cellpairDirichletSine z r l.1 x := by
    filter_upwards [cellpairSineLp_ae_eq Q k, cellpairSineLp_ae_eq Q l] with x hk hl
    rw [hk, hl, Real.inner_apply]
  rw [integral_congr_ae hae, hprod]
  by_cases h : k = l
  · subst l
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, show 2 / r * (r / 2) = 1 by field_simp, one_pow]
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, k.1 i ≠ l.1 i := by
      by_contra! hkl
      exact h (Subtype.ext (funext hkl))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero, ite_eq_right h]

end LagrangianIntermittency
