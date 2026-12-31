module

public import AnomalousScaling.Exports.LagrangianP2
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import SpontaneousStochasticity.ABKHomogenization.Forcing
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Viscous.Data.Freezing
import SpontaneousStochasticity.Newton.NewtonianField
import LagrangianIntermittency.InviscidRes.Viscous.Local

/-! # The half-Hölder divergence load for the floor comparison

The Newtonian field on a translated triadic cube supplies the load in
`sections/06-floor.tex:133`. The bound scales as the square root of the
cube side length. -/

public section

open Homogenization MeasureTheory WithLp
open Algsuperdiff.Section5.Support
open SpontaneousStochasticity
open scoped ENNReal

namespace LagrangianIntermittency

/-- A bounded scalar load on a triadic cube lifts to a divergence datum for
ABK26 Proposition 5.1, with its sign tested against all zero-trace functions. -/
theorem floor_newtonLoad (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (i : ℤ) (f : Vec d → ℝ),
      let Q := openCube z ((3 : ℝ) ^ i)
      MemLp f ∞ (volume.restrict Q) →
      ∃ g : Vec d → Vec d, MemVectorL2 Q g ∧
        holderSeminormOn Q (1 / 2) g ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((i : ℝ) / 2) * lpNorm f ∞ (volume.restrict Q)) ∧
        ∀ φ : H10Function Q,
          (∫ x in Q, vecDot (g x) (φ.toH1Function.grad x)) =
            -(∫ x in Q, f x * φ.toH1Function x) := by
  obtain ⟨C₀, hC₀, hNewton⟩ := Newton.newtonian_field d hd
  let D := Real.sqrt (Real.sqrt d)
  have hD : 0 < D := Real.sqrt_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega)))
  refine ⟨D * (2 * C₀), by positivity, ?_⟩
  intro z i f Q hf
  let F := Newton.newtonField z ((3 : ℝ) ^ i) f
  let g : Vec d → Vec d := fun x ↦ ofLp (F x)
  let B := lpNorm f ∞ (volume.restrict Q)
  let R : ℝ := (3 : ℝ) ^ ((i : ℝ) / 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hR2 : R * R = (3 : ℝ) ^ i := by
    dsimp only [R]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (i : ℝ) / 2 + (i : ℝ) / 2 = (i : ℝ) by ring, Real.rpow_intCast]
  have hQ := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ i)
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨hdiv, hFL, -, hhol⟩ := hNewton z i f hf
  have hg : MemVectorL2 Q g :=
    (hFL.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).continuousLinearMap_comp
      (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  refine ⟨g, hg, ?_, ?_⟩
  · have hB : 0 ≤ B := lpNorm_nonneg
    have hK : 0 ≤ 2 * C₀ * R * B := by positivity
    rw [show D * (2 * C₀) * R * B = D * (2 * C₀ * R * B) by ring]
    apply (holderSeminormOn_le_ofReal_iff (mul_nonneg hD.le hK)).2
    apply ABKHomogenization.abk_halfHolderBound_of_euclidean hK
    intro x hx y hy
    have hh := hhol (1 / 2) (by norm_num) (by norm_num) x (subset_closure hx) y (subset_closure hy)
    rw [show (1 / 2 : ℝ) * (i : ℝ) = (i : ℝ) / 2 by ring, ← Real.sqrt_eq_rpow] at hh
    change R * ‖F x - F y‖ ≤ _ at hh
    change Book.Ch02.vecNorm (g x - g y) ≤ _
    have hnorm (v : Vec d) :
        Book.Ch02.vecNorm v = ‖(toLp 2 v : EuclideanSpace ℝ (Fin d))‖ :=
      (Viscous.viscous_vecNorm_eq_euclideanNorm v).trans (euclideanNorm_eq_norm_ofVec v)
    rw [hnorm]
    change ‖F x - F y‖ ≤ _
    apply le_of_mul_le_mul_left _ hR
    rw [hnorm]
    have he : C₀ / (1 - 1 / 2) * ((3 : ℝ) ^ i) * B = R * (2 * C₀ * R * B) := by
      rw [← hR2]
      ring
    calc
      _ ≤ C₀ / (1 - 1 / 2) * ((3 : ℝ) ^ i) * B * Real.sqrt ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ := hh
      _ = _ := by rw [he, mul_assoc]
  · intro φ
    have hfNeg : MemScalarL2 Q (fun x ↦ -f x) := (hf.mono_exponent le_top).neg
    rw [← integral_neg, ← integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      neg_mul (f x) (φ.toH1Function x))]
    apply h10WeakEquationOn_of_contDiff_tests hQ.isOpen hg hfNeg ?_ φ
    intro ψ hψ hcs hts
    rw [show (fun x ↦ vecDot (g x) (euclideanGradient ψ x)) =
        fun x ↦ fderiv ℝ ψ x (g x) from funext fun x ↦
      (InviscidRes.lrvisc_clm_eq_vecDot (fderiv ℝ ψ x) (g x)).symm]
    simpa only [neg_mul, integral_neg] using hdiv ψ (hψ.of_le (by simp)) hcs hts

end LagrangianIntermittency
