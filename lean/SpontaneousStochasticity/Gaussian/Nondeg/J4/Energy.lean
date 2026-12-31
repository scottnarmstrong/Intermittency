module

public import Algsuperdiff.Frozen.Assumptions.ShellLawJ4
public import Algsuperdiff.Section3.Disorder.Cstar
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.GaussianCstar
public import SpontaneousStochasticity.Frozen.Defs.Gaussian.IsShellProfile
import SpontaneousStochasticity.Gaussian.Nondeg.J4.Projection
import SpontaneousStochasticity.Gaussian.Profile.Autocorr

/-!
# Gaussian shell nondegeneracy and the ABK constant

The norm identity for the stationary potential corrector follows by summing
the spatial projection energies over ordered noise entries.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped InnerProductSpace

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}

private theorem j4_forcingCoefficient_norm_sq (a : ℝ) (e : Vec d) (l k : Fin d) :
    ‖j4_forcingCoefficient a e (l, k)‖ ^ 2 =
      (a / Real.sqrt 2) ^ 2 * (e k ^ 2 + e l ^ 2 - if l = k then 2 * e l ^ 2 else 0) := by
  by_cases h : l = k
  · subst k
    have hz : j4_forcingCoefficient a e (l, l) = 0 := by
      apply PiLp.ext
      intro i
      change (a / Real.sqrt 2) * ((if i = l then e l else 0) - (if i = l then e l else 0)) = 0
      rw [sub_self, mul_zero]
    rw [hz, norm_zero, ite_eq_left rfl]
    ring
  · rw [HilbertVec.norm_sq_eq_sum_sq, ite_eq_right h, sub_zero]
    have he (i : Fin d) : (j4_forcingCoefficient a e (l, k) i) ^ 2 =
        (a / Real.sqrt 2) ^ 2 *
          ((if i = l then e k ^ 2 else 0) + (if i = k then e l ^ 2 else 0)) := by
      change ((a / Real.sqrt 2) * ((if i = l then e k else 0) - (if i = k then e l else 0))) ^ 2 = _
      by_cases hl : i = l
      · subst i
        simp only [h, ite_true, ite_false, sub_zero, add_zero, mul_pow]
      · by_cases hk : i = k
        · simp only [Ne.symm h, hk, ite_false, ite_true, zero_sub, zero_add, mul_pow, neg_sq]
        · simp only [hl, hk, ite_false, sub_self, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    simp_rw [he, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem j4_sum_forcingCoefficient_norm_sq (a : ℝ) (e : Vec d) :
    ∑ p : Fin d × Fin d, ‖j4_forcingCoefficient a e p‖ ^ 2 =
      a ^ 2 * ((d : ℝ) - 1) * (∑ i, e i ^ 2) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [j4_forcingCoefficient_norm_sq, ← Finset.mul_sum]
  have hrow (l : Fin d) :
      ∑ k : Fin d, (e k ^ 2 + e l ^ 2 - if l = k then 2 * e l ^ 2 else 0) =
        (∑ k : Fin d, e k ^ 2) + (d : ℝ) * e l ^ 2 - 2 * e l ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The canonical ABK potential corrector has the Gaussian J4 energy in every
unit direction. -/
theorem norm_sq_zeroShellPotentialCorrector_gaussian (hpsi : IsShellProfile d psi) (hd : 2 ≤ d)
    (a gamma : ℝ) (hJ1 : ShellLawJ1 d (gaussianShellLaw d gamma a psi))
    (hJ2 : ShellLawJ2 d (gaussianShellLaw d gamma a psi))
    (e : {e : Vec d // Homogenization.Book.Ch02.vecNorm e = 1}) :
    ‖zeroShellPotentialCorrector (gaussianShellLaw d gamma a psi)
      (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary (gaussianShellLaw d gamma a psi) hJ1.stationary)
      e.1 (memLp_originForcing_of_j2_tail (gaussianShellLaw d gamma a psi) hJ2.gaussian_tail e.1 e.2)‖ ^ 2 =
        gaussianCstar d a psi * Real.log 3 := by
  let P := gaussianShellLaw d gamma a psi
  let hs := zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P hJ1.stationary
  let hm := memLp_originForcing_of_j2_tail P hJ2.gaussian_tail e.1 e.2
  let q := zeroShellProjectedForcing P hs e.1 hm
  obtain ⟨hq, hproj⟩ := zeroShellProjectedForcing_eq hpsi gamma a hd hs e.1 hm
  have he : ∑ i, e.1 i ^ 2 = 1 := by
    have hn := Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq e.1
    rw [e.2, one_pow, vecNormSq, vecDot] at hn
    simpa only [pow_two] using hn.symm
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hlog : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change ‖-q‖ ^ 2 = _
  have hnorm : ‖j4_vectorTransform hpsi gamma a q‖ = ‖q‖ := by
    rw [← j4_vectorChaosIsometry_apply hpsi gamma a ⟨q, hq⟩]
    exact (j4_vectorChaosIsometry hpsi gamma a).norm_map ⟨q, hq⟩
  have henergy (p : Fin d × Fin d) : ‖j4_vectorTransform hpsi gamma a q p‖ ^ 2 =
      ‖j4_forcingCoefficient a e.1 p‖ ^ 2 * (∫ x, psi x ^ 2) / (d : ℝ) := by
    have hp : j4_vectorTransform hpsi gamma a q p =
      EuclideanProjection.euclideanGradientProjection d
        (reflectedProfileVector hpsi (j4_forcingCoefficient a e.1 p)) := hproj p
    rw [hp, norm_sq_euclideanGradientProjection_profile hd hpsi]
  rw [norm_neg, ← hnorm, PiLp.norm_sq_eq_of_L2]
  simp only [henergy, div_eq_mul_inv, mul_assoc]
  rw [← Finset.sum_mul, j4_sum_forcingCoefficient_norm_sq, he, mul_one, gaussianCstar]
  field_simp

/-- The Gaussian shell law satisfies ABK's nondegeneracy assumption. -/
theorem shellLawJ4_gaussianShellLaw (hpsi : IsShellProfile d psi) (hd : 2 ≤ d) (ha : a ≠ 0)
    (gamma : ℝ) (hJ1 : ShellLawJ1 d (gaussianShellLaw d gamma a psi))
    (hJ2 : ShellLawJ2 d (gaussianShellLaw d gamma a psi)) :
    ShellLawJ4 d (gaussianShellLaw d gamma a psi) hd hJ1 hJ2 :=
  ⟨⟨gaussianCstar d a psi, gaussianCstar_pos hd hpsi ha,
    norm_sq_zeroShellPotentialCorrector_gaussian hpsi hd a gamma hJ1 hJ2⟩⟩

private theorem j4_gaussian_energy_of_eq (hpsi : IsShellProfile d psi) (hd : 2 ≤ d)
    (gamma : ℝ) (P : ProbabilityMeasure (ℤ → ShellField d))
    (hP : P = gaussianShellLaw d gamma a psi) (hJ1 : ShellLawJ1 d P) (hJ2 : ShellLawJ2 d P)
    (e : {e : Vec d // Homogenization.Book.Ch02.vecNorm e = 1}) :
    ‖zeroShellPotentialCorrector P (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P hJ1.stationary)
      e.1 (memLp_originForcing_of_j2_tail P hJ2.gaussian_tail e.1 e.2)‖ ^ 2 =
        gaussianCstar d a psi * Real.log 3 := by
  subst P
  exact norm_sq_zeroShellPotentialCorrector_gaussian hpsi hd a gamma hJ1 hJ2 e

/-- Every ABK model with the Gaussian shell law has the same canonical J4 constant. -/
theorem cstar_gaussianShellLaw (hpsi : IsShellProfile d psi) (ha : a ≠ 0)
    (gamma : ℝ) (M : ABKModel d) (hP : M.P = gaussianShellLaw d gamma a psi) :
    Disorder.cstar M = gaussianCstar d a psi :=
  ((Disorder.cstar_characterization M).2.2 _ (gaussianCstar_pos M.shellPrefix.dimension hpsi ha)
    (j4_gaussian_energy_of_eq hpsi M.shellPrefix.dimension gamma M.P hP M.J1 M.J2)).symm

end

end SpontaneousStochasticity.Gaussian
