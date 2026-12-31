module

public import AnomalousScaling.LocalStability.Far.Forcing
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The forcing size in the adjoint-difference equation

The product estimate in squared form gives the linear forcing size from the two
oscillation terms of the fine adjoint (AZ `sections/12-local-stability.tex:380–382`).
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- The forcing (((u)_{U_l}-u)f) in terms of the normalized scalar oscillation,
the fractional seminorm, the drift bound and its Lipschitz bound. -/
theorem exists_loc_far_forcing_size_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (l : ℤ), ∀ (u : Vec d → ℝ) (f : Vec d → Vec d)
      (A B E : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ E →
      let V := cube z l
      Measurable u → MemLp u 2 (volume.restrict V) →
      (∀ y ∈ V, vecNormSq (f y) ≤ A ^ 2) →
      (∀ x ∈ V, ∀ y ∈ V, vecNormSq (f x - f y) ≤ B ^ 2 * vecNormSq (x - y)) →
      ENNReal.ofReal (cubeOscillation V l u) +
        ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
          fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (u x)) ≤ ENNReal.ofReal E →
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) *
        fracSeminorm (1 / 8) V (fun x ↦ (volumeAverage V u - u x) • f x) ≤
          ENNReal.ofReal (C * ((3 : ℝ) ^ l * A + (3 : ℝ) ^ (2 * l) * B) * E) := by
  obtain ⟨K, hK, hprod⟩ := exists_far_fracSeminorm_smul_sq_le d
  let C := Real.sqrt (2 + K)
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨C, hC, ?_⟩
  intro z l u f A B E hA hB hE V hu huL hf hLip hosc
  let m := cubeOscillation V l u
  let a := volumeAverage V u
  let w := fun x ↦ a - u x
  let F := fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (u x))
  have hm : 0 ≤ m := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  have hmE : m ≤ E := ENNReal.ofReal_le_ofReal_iff hE |>.1
    ((le_add_of_nonneg_right (a := ENNReal.ofReal m) zero_le).trans hosc)
  have hFE : ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) * F ≤ ENNReal.ofReal E :=
    (le_add_of_nonneg_left (show 0 ≤ ENNReal.ofReal m from zero_le)).trans hosc
  have hwF : fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (w x)) = F := by
    have hh (t q : ℝ) : vecNormSq (Pi.single (0 : Fin d) t - Pi.single (0 : Fin d) q) = (t - q) ^ 2 := by
      rw [← Pi.single_sub]
      simp [vecNormSq, vecDot, Pi.single_apply, pow_two]
    unfold F fracSeminorm
    simp only [hh, w]
    congr 2
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    congr 1
    congr 1
    ring
  have hvol : 0 < (volume V).toReal := by
    change 0 < (volume (cube z l)).toReal
    rw [(compare_cube_domain z l).2.2.2]
    positivity
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain z l).2.2.1
  have hwint : Integrable (fun x ↦ (w x) ^ 2) (volume.restrict V) :=
    ((memLp_const a).sub huL).integrable_sq
  have hw₂ : (volume V)⁻¹ * (∫⁻ x in V, ENNReal.ofReal (w x ^ 2)) =
      ENNReal.ofReal (((3 : ℝ) ^ l * m) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ fun x ↦ sq_nonneg _),
      ← ENNReal.ofReal_toReal (compare_cube_domain z l).2.2.1, ← ENNReal.ofReal_inv_of_pos hvol,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hvol.le)]
    congr 1
    dsimp [m, cubeOscillation, Algsuperdiff.Section4.Support.normalizedL2On, volumeAverage]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hvol.le)
      (integral_nonneg fun _ ↦ sq_nonneg _)), ← mul_assoc, ← mul_pow, ← zpow_add₀ three_ne_zero,
      add_neg_cancel, zpow_zero, one_pow, one_mul]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    change (a - u x) ^ 2 = (u x - a) ^ 2
    ring
  have hff : F ≤ ENNReal.ofReal ((3 : ℝ) ^ ((7 / 8 : ℝ) * l) * E) := by
    have h₀ : 0 < (3 : ℝ) ^ (-(7 / 8 : ℝ) * l) := Real.rpow_pos_of_pos three_pos _
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.2 h₀)
      ENNReal.ofReal_ne_top).1 (hFE.trans_eq ?_)
    rw [← ENNReal.ofReal_mul h₀.le]
    congr 1
    rw [← mul_assoc, ← Real.rpow_add three_pos, neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
  have hprod' := hprod z l w f A B (measurable_const.sub hu) hf hLip
  rw [hwF, mul_assoc (ENNReal.ofReal (K * B ^ 2 * _)), hw₂] at hprod'
  let R : ℝ := ((3 : ℝ) ^ l * A + (3 : ℝ) ^ (2 * l) * B) * E
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hreal :
      ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) ^ 2 *
        ((2 * A ^ 2) * (((3 : ℝ) ^ ((7 / 8 : ℝ) * l)) * E) ^ 2 +
          (K * B ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) * ((3 : ℝ) ^ l * E) ^ 2) ≤
        (C * R) ^ 2 := by
    let x := (3 : ℝ) ^ l * A * E
    let y := (3 : ℝ) ^ (2 * l) * B * E
    have hxy : 0 ≤ x * y := by dsimp [x, y]; positivity
    have heq : ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) ^ 2 *
        ((2 * A ^ 2) * (((3 : ℝ) ^ ((7 / 8 : ℝ) * l)) * E) ^ 2 +
          (K * B ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) * ((3 : ℝ) ^ l * E) ^ 2) =
        2 * x ^ 2 + K * y ^ 2 := by
      have h₁ : ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) ^ 2 * ((3 : ℝ) ^ ((7 / 8 : ℝ) * l)) ^ 2 =
          ((3 : ℝ) ^ l) ^ 2 := by
        rw [← mul_pow, ← Real.rpow_add three_pos, ← Real.rpow_intCast]
        congr 3
        ring
      have h₂ : ((3 : ℝ) ^ ((1 / 8 : ℝ) * l)) ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l) *
          ((3 : ℝ) ^ l) ^ 2 = ((3 : ℝ) ^ (2 * l)) ^ 2 := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        simp only [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
        congr 1
        push_cast
        ring
      dsimp [x, y]
      simp only [mul_pow]
      linear_combination 2 * A ^ 2 * E ^ 2 * h₁ + K * B ^ 2 * E ^ 2 * h₂
    have hRxy : R = x + y := by dsimp [R, x, y]; ring
    rw [heq, hRxy, mul_pow C, show C ^ 2 = 2 + K from Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg x, sq_nonneg y, mul_nonneg hK.le (sq_nonneg x),
      mul_nonneg (show 0 ≤ 2 + K by positivity) hxy]
  have hbase := hprod'.trans (add_le_add
    (mul_le_mul_right (pow_le_pow_left' hff 2) _) (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity : 0 ≤ (3 : ℝ) ^ l * m)
        (mul_le_mul_of_nonneg_left hmE (zpow_nonneg zero_le_three _)) 2)) _))
  refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
  change _ ^ ((2 : ℕ) : ℝ) ≤ _ ^ ((2 : ℕ) : ℝ)
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  refine (mul_le_mul_right hbase _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * B ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert hreal using 1
  dsimp [R]
  ring

end AnomalousScaling.LocalStability
