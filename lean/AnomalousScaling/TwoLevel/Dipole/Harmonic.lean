module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.H1.BasicLemmas
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderWeyl
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicBallMeanValue
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicInteriorGradient
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interior gradient bound for weakly harmonic functions on a cube

The mean value property used in the proof of AZ Lemma `l.two.dipole` (09:377): if `v ∈ H¹` is
weakly harmonic in the cube `z + (-R/3, R/3)^d`, then on `z + (-R/6, R/6)^d` every component of
`∇v` is bounded by `C R^{-d/2}` times its `L²` norm. It is Weyl's lemma and the radial mean value
property of `Algsuperdiff`, applied to a derivative of the smooth representative.
-/

public section

open MeasureTheory Filter
open Homogenization hiding euclideanNorm
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
  (isWeaklyHarmonicOn_integral_mul_euclideanCoordLaplacian_eq_zero)

namespace AnomalousScaling.TwoLevel

private theorem azDipole_norm_le_euclideanNorm {d : ℕ} (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem azDipole_closedBall_subset {d : ℕ} {x z : Vec d} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (h : dist x z + ρ < σ) : euclideanClosedBall x ρ ⊆ Metric.ball z σ := by
  intro y hy
  have h1 : dist y x ≤ ρ := by
    rw [dist_eq_norm]
    refine (azDipole_norm_le_euclideanNorm _).trans ?_
    exact (mem_euclideanClosedBall_iff_euclideanNorm_le hρ).mp hy
  rw [Metric.mem_ball]
  linarith [dist_triangle y x z]

/-- Mean value property in `L²` form, for a smooth harmonic function. -/
private theorem azDipole_sq_le_of_harmonic (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Vec (n + 1) → ℝ), ContDiff ℝ (2 : ℕ) u →
      ∀ (b : ℝ), 0 < b → ∀ (x : Vec (n + 1)),
        (∀ y ∈ euclideanClosedBall x b, euclideanCoordLaplacian u y = 0) →
          ∀ V : Set (Vec (n + 1)), euclideanClosedBall x b ⊆ V →
            IntegrableOn (fun y => u y ^ 2) V →
              u x ^ 2 * (c * b ^ (n + 1)) ≤ ∫ y in V, u y ^ 2 := by
  set k₁ : ℝ → ℝ := annulusBump (1 / 2) 1 with hk₁
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  have hk₁c : Continuous k₁ := continuous_annulusBump _ _
  have hk₁1 : ∀ t, k₁ t ≤ 1 := by
    intro t
    refine max_le zero_le_one ?_
    nlinarith [sq_nonneg (t - 3 / 4)]
  refine ⟨∫ y : Vec (n + 1), k₁ (euclideanNorm (y - 0)), ?_, ?_⟩
  · exact integral_radial_pos hk₁c (annulusBump_nonneg _ _) one_pos
      (fun s hs => annulusBump_eq_zero_of_ge h12 hs) (t₀ := 3 / 4) (by norm_num)
      (annulusBump_pos (by norm_num) (by norm_num)) 0
  intro u hu b hb x hharm V hV hint
  set k : ℝ → ℝ := fun t => k₁ (b⁻¹ * t) with hk
  have hkc : Continuous k := hk₁c.comp (continuous_const.mul continuous_id)
  have hknn : ∀ t, 0 ≤ k t := fun t => annulusBump_nonneg _ _ _
  have hk0 : ∀ s, s ≤ b / 2 → k s = 0 := by
    intro s hs
    refine annulusBump_eq_zero_of_le h12 ?_
    rw [inv_mul_le_iff₀ hb]; linarith
  have hkb : ∀ s, b ≤ s → k s = 0 := by
    intro s hs
    refine annulusBump_eq_zero_of_ge h12 ?_
    rw [le_inv_mul_iff₀ hb]; linarith
  have hmom : 0 < radialMoment n k b := by
    refine radialMoment_pos_of_pos_on hkc hknn (p := b / 2) (q := b) (half_pos hb)
      (half_lt_self hb) le_rfl fun t h1 h2 => annulusBump_pos ?_ ?_
    · rw [lt_inv_mul_iff₀ hb]; linarith
    · rw [inv_mul_lt_iff₀ hb]; linarith
  have hmean := integral_mul_radial_eq_mul_integral_of_harmonic (z := x) hu hkc (half_pos hb)
    (half_lt_self hb) hk0 hkb hmom hharm
  have hmass : ∫ y, k (euclideanNorm (y - x)) =
      (∫ y : Vec (n + 1), k₁ (euclideanNorm (y - 0))) * b ^ (n + 1) := by
    have hs : ∀ y : Vec (n + 1), b⁻¹ * euclideanNorm y = euclideanNorm (b⁻¹ • y) := by
      intro y
      have : vecNormSq (b⁻¹ • y) = b⁻¹ ^ 2 * vecNormSq y := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [euclideanNorm, euclideanNorm, this, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.mpr hb.le)]
    rw [integral_sub_right_eq_self (fun y => k (euclideanNorm y)) x]
    simp only [hk, hs, sub_zero]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y => k₁ (euclideanNorm y)) hb.le, Module.finrank_fin_fun, smul_eq_mul, mul_comm]
  set I := ∫ y, k (euclideanNorm (y - x)) with hI
  have hcu : Continuous u := hu.continuous
  have i1 : Integrable (fun y => u y ^ 2 * k (euclideanNorm (y - x))) :=
    integrable_mul_radial (u := fun y => u y ^ 2) (hcu.pow 2) hkc hb hkb x
  have i2 : Integrable (fun y => u y * k (euclideanNorm (y - x))) :=
    integrable_mul_radial hcu hkc hb hkb x
  have i3 : Integrable (fun y => k (euclideanNorm (y - x))) := integrable_radial hkc hb hkb x
  -- `0 ≤ ∫ (u - u x)² k`
  have hsq : u x ^ 2 * I ≤ ∫ y, u y ^ 2 * k (euclideanNorm (y - x)) := by
    have h0 : 0 ≤ ∫ y, (u y ^ 2 * k (euclideanNorm (y - x))
        - 2 * u x * (u y * k (euclideanNorm (y - x)))
        + u x ^ 2 * k (euclideanNorm (y - x))) := by
      refine integral_nonneg fun y => ?_
      have := mul_nonneg (sq_nonneg (u y - u x)) (hknn (euclideanNorm (y - x)))
      simp only [Pi.zero_apply]
      linarith
    have i12 : Integrable (fun y => u y ^ 2 * k (euclideanNorm (y - x))
        - 2 * u x * (u y * k (euclideanNorm (y - x)))) := i1.sub (i2.const_mul _)
    rw [integral_add i12 (i3.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul,
      integral_const_mul, hmean, ← hI] at h0
    linarith
  have hsupp : ∀ y ∉ V, u y ^ 2 * k (euclideanNorm (y - x)) = 0 := by
    intro y hy
    have : b ≤ euclideanNorm (y - x) := by
      by_contra h
      exact hy (hV ((mem_euclideanClosedBall_iff_euclideanNorm_le hb.le).mpr (not_le.mp h).le))
    rw [hkb _ this, mul_zero]
  rw [← hmass]
  refine hsq.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine setIntegral_mono i1.integrableOn hint fun y => ?_
  exact mul_le_of_le_one_right (sq_nonneg _) (hk₁1 _)

/-- **Interior gradient bound.** A weakly harmonic `H¹` function on the cube
`z + (-R/3, R/3)^d` has `|∂_i v|² ≤ C R^{-d} ∫ |∂_i v|²` on `z + (-R/6, R/6)^d`. -/
theorem azDipole_grad_sq_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ v : H1Function (Metric.ball z (R / 3)),
        Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn (Metric.ball z (R / 3)) v →
          ∀ᵐ x ∂volume.restrict (Metric.ball z (R / 6)), ∀ i : Fin d,
            v.grad x i ^ 2 ≤ C / R ^ d * ∫ y in Metric.ball z (R / 3), v.grad y i ^ 2 := by
  rcases d with _ | n
  · exact ⟨1, one_pos, fun _ _ _ _ _ => Eventually.of_forall fun _ i => i.elim0⟩
  obtain ⟨c, hc, hmv⟩ := azDipole_sq_le_of_harmonic n
  refine ⟨12 ^ (n + 1) / c, by positivity, ?_⟩
  intro z R hR
  set U := Metric.ball z (R / 3) with hU
  intro v hv
  set V := Metric.ball z (R / 4) with hVdef
  have hVU : V ⊆ U := Metric.ball_subset_ball (by linarith)
  have hWV : Metric.ball z (R / 6) ⊆ V := Metric.ball_subset_ball (by linarith)
  have : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- the distributional form of weak harmonicity, for the extension of `v` by zero
  have hw : IsWeaklyHarmonicOn U (U.indicator v.toFun) := by
    refine IsWeaklyHarmonicOn.congr_on (u := v.toFun) ?_ measurableSet_ball
      fun x hx => Set.indicator_of_mem hx _
    intro ψ hψ hψc hψs
    exact isWeaklyHarmonicOn_integral_mul_euclideanCoordLaplacian_eq_zero
      Metric.isOpen_ball hv hψ hψc hψs
  have hloc : LocallyIntegrable (U.indicator v.toFun) volume :=
    (integrable_indicator_of_memL2On measurableSet_ball v.memL2).locallyIntegrable
  obtain ⟨w, hws, hwae, hwlap⟩ := exists_contDiff_ae_eq_of_isWeaklyHarmonicOn (V := V)
    Metric.isOpen_ball (r := R / 12) (by positivity)
    (fun x hx => azDipole_closedBall_subset (by positivity)
      (by rw [hVdef, Metric.mem_ball] at hx; linarith)) hloc hw
  have hwv : w =ᵐ[volume.restrict V] v.toFun := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hwae] with x hx hxV
    rw [hx hxV, Set.indicator_of_mem (hVU hxV)]
  have hgrad : euclideanGradient w =ᵐ[volume.restrict V] v.grad :=
    ae_eq_euclideanGradient_of_ae_eq_of_contDiff Metric.isOpen_ball hVU v
      (hws.of_le (by simp)) hwv
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWV hgrad,
    ae_restrict_mem measurableSet_ball] with x hx hxW i
  have hsq : (fun y => euclideanCoordDeriv i w y ^ 2) =ᵐ[volume.restrict V]
      fun y => v.grad y i ^ 2 := by
    filter_upwards [hgrad] with y hy
    rw [← hy]; rfl
  have hint : IntegrableOn (fun y => v.grad y i ^ 2) U := (v.gradMemL2 i).integrable_sq
  have hsub : euclideanClosedBall x (R / 12) ⊆ V :=
    azDipole_closedBall_subset (by positivity) (by rw [Metric.mem_ball] at hxW; linarith)
  have key := hmv (euclideanCoordDeriv i w)
    ((contDiff_euclideanCoordDeriv hws i).of_le ENat.LEInfty.out) (R / 12)
    (by positivity) x
    (fun y hy => euclideanCoordLaplacian_euclideanCoordDeriv_eq_zero hws Metric.isOpen_ball hwlap
      (hsub hy) i)
    V hsub ((hint.mono_set hVU).congr_fun_ae hsq.symm)
  rw [integral_congr_ae hsq, show euclideanCoordDeriv i w x = v.grad x i from congrFun hx i] at key
  have hmono : ∫ y in V, v.grad y i ^ 2 ≤ ∫ y in U, v.grad y i ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hVU)
  have heq : 12 ^ (n + 1) / c / R ^ (n + 1) = (c * (R / 12) ^ (n + 1))⁻¹ := by
    rw [div_pow]; field_simp
  rw [heq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key.trans hmono

end AnomalousScaling.TwoLevel
