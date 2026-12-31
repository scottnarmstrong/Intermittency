module

public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.CoerciveH1
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Homogenization.Sobolev.Foundations.CubePoisson.Solver
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Energy of a localized Dirichlet forcing

This is the energy step in the proof of the one-shell decay estimate
(`05-preliminaries.tex:504`).
-/

public section

open Homogenization MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Prelim.ShellDet

private theorem toReal_eLpNorm_two_le_of_zero_off_cube {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {U : Set (Vec d)} {f : Vec d → E}
    (a : Vec d) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ (axisCube a L).indicator (fun _ => M) x) :
    (eLpNorm f 2 (volume.restrict U)).toReal ≤ M * L ^ ((d : ℝ) / 2) := by
  have hA := (isOpen_axisCube a L).measurableSet
  have hvol : volume (axisCube a L) = ENNReal.ofReal (L ^ d) := by
    rw [axisCube, Real.volume_pi_Ioo]
    simp [← ENNReal.ofReal_pow hL.le]
  have hle : eLpNorm f 2 (volume.restrict U) ≤
      ENNReal.ofReal M * (volume (axisCube a L)) ^ (1 / 2 : ℝ) := calc
    _ ≤ eLpNorm ((axisCube a L).indicator (fun _ => M)) 2 (volume.restrict U) := by
      exact eLpNorm_mono_ae_real hmeas hf
    _ ≤ eLpNorm ((axisCube a L).indicator fun _ => M) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := by
      rw [eLpNorm_indicator_const hA.nullMeasurableSet (by norm_num) (by norm_num)]
      norm_num [Real.enorm_eq_ofReal hM]
  rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul hM] at hle
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hL.le] at hh
  simpa only [one_div, div_eq_mul_inv, one_mul] using hh

/-- The energy estimate before applying the pointwise argument for shell decay.
The forcing is supported in a cube of side length three and has scalar
divergence bounded by `d * χ`. The two weak equations record the scalar and
divergence forms of the same right-hand side. -/
theorem exists_dirichletShellEnergy_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b a : Vec d) (S : ℝ), 0 < S →
        ∀ (u : H10Function (axisCube b S)) (f : Vec d → ℝ) (G : Vec d → Vec d)
          (χ : ℝ), 0 ≤ χ →
          MemScalarL2 (axisCube b S) f → MemVectorL2 (axisCube b S) G →
          WeakPoissonEquationOn (axisCube b S) u.toH1Function f →
          (∀ φ : H10Function (axisCube b S),
            ∫ x in axisCube b S, vecDot (u.grad x) (φ.grad x) =
              -(∫ x in axisCube b S, vecDot (G x) (φ.grad x))) →
          (∀ᵐ x ∂volume.restrict (axisCube b S), ‖f x‖ ≤ (d : ℝ) * χ) →
          (∀ᵐ x ∂volume.restrict (axisCube b S),
            ‖HilbertVec.ofVec (G x)‖ ≤ (axisCube a 3).indicator (fun _ => χ) x) →
          ‖u.toH1Function.gradToHilbertVectorL2‖ ≤
            C * χ * (min 1 S) ^ (1 + (d : ℝ) / 2) := by
  let P := unitDirichletPoincareConst d
  have hP : 0 ≤ P := unitDirichletPoincareConst_nonneg d
  refine ⟨P * (d : ℝ) * d + (3 : ℝ) ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro b a S hS u f G χ hχ hf hG heq hdiv hfbd hGbd
  let w := u.toH1Function
  have hself : w.gradientHilbertPairing w.grad_memVectorL2 =
      ‖w.gradToHilbertVectorL2‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hU := isOpen_axisCube b S
  by_cases hsmall : S ≤ 1
  · have hLp := toReal_eLpNorm_two_le_of_zero_off_cube b hS
        (mul_nonneg (Nat.cast_nonneg d) hχ) hf.aestronglyMeasurable (by
          filter_upwards [hfbd, ae_restrict_mem hU.measurableSet] with x hx hxU
          rwa [Set.indicator_of_mem hxU])
    have hnormf : ‖toScalarL2 hf‖ ≤ (d : ℝ) * χ * S ^ ((d : ℝ) / 2) := by
      change ‖hf.toLp f‖ ≤ _
      rw [Lp.norm_toLp]
      exact hLp
    have hinner : ‖w.gradToHilbertVectorL2‖ ^ 2 =
        inner ℝ (toScalarL2 hf) w.toScalarL2 := by
      rw [← hself, H1Function.gradientHilbertPairing_eq_integral,
        heq.h10 hU hf u, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_toScalarL2 hf, coeFn_toScalarL2 w.memL2] with x hx hy
      rw [hx]
      change f x * w.toFun x = inner ℝ (f x) (toScalarL2 w.memL2 x)
      rw [hy, real_inner_comm]
      rfl
    have hp := scaled_dirichlet_poincare_norm b hS u
    have hgrad := w.gradientCoordL2NormSum_le.trans
      (mul_le_mul_of_nonneg_left w.norm_gradToVectorL2_le_norm_gradToHilbertVectorL2
        (Nat.cast_nonneg d))
    have hw : ‖w.toScalarL2‖ ≤
        P * S * ((d : ℝ) * ‖w.gradToHilbertVectorL2‖) :=
      hp.trans (mul_le_mul_of_nonneg_left hgrad (mul_nonneg hP hS.le))
    rw [min_eq_right hsmall, Real.rpow_add hS, Real.rpow_one]
    apply nonneg_le_of_sq_le_mul_self (norm_nonneg _) (by positivity)
    calc
      _ = inner ℝ (toScalarL2 hf) w.toScalarL2 := hinner
      _ ≤ ‖toScalarL2 hf‖ * ‖w.toScalarL2‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ((d : ℝ) * χ * S ^ ((d : ℝ) / 2)) *
          (P * S * ((d : ℝ) * ‖w.gradToHilbertVectorL2‖)) :=
        mul_le_mul hnormf hw (norm_nonneg _) (by positivity)
      _ = (P * (d : ℝ) * d * χ * (S * S ^ ((d : ℝ) / 2))) *
          ‖w.gradToHilbertVectorL2‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hLp := toReal_eLpNorm_two_le_of_zero_off_cube a (by norm_num : (0 : ℝ) < 3)
        hχ (memHilbertVectorL2_hilbertifyVecField hG).aestronglyMeasurable hGbd
    have hnormG : ‖toHilbertVectorL2OfVecField hG‖ ≤ χ * (3 : ℝ) ^ ((d : ℝ) / 2) := by
      change ‖(memHilbertVectorL2_hilbertifyVecField hG).toLp (hilbertifyVecField G)‖ ≤ _
      rw [Lp.norm_toLp]
      exact hLp
    have hcancel : ‖w.gradToHilbertVectorL2‖ ^ 2 = -w.gradientHilbertPairing hG := by
      rw [← hself, H1Function.gradientHilbertPairing_eq_integral, H1Function.gradientHilbertPairing_eq_integral, hdiv u]
    rw [min_eq_left (le_of_not_ge hsmall), Real.one_rpow, mul_one]
    apply nonneg_le_of_sq_le_mul_self (norm_nonneg _) (by positivity)
    calc
      _ = -w.gradientHilbertPairing hG := hcancel
      _ ≤ ‖toHilbertVectorL2OfVecField hG‖ * ‖w.gradToHilbertVectorL2‖ :=
        (neg_le_abs _).trans (w.abs_gradientHilbertPairing_le hG)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ χ * (3 : ℝ) ^ ((d : ℝ) / 2) := hnormG
          _ = (3 : ℝ) ^ ((d : ℝ) / 2) * χ := mul_comm _ _
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end AnomalousScaling.Prelim.ShellDet
