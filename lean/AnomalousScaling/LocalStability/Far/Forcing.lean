module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.Gagliardo

/-!
# Fractional estimate for the fresh drift times an adjoint

The product inequality at AZ `sections/12-local-stability.tex:378–380`,
in squared form before taking a square root.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm_sq_eq_vecNormSq vecNorm)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

private theorem far_vecNormSq_smul_sub_le {d : ℕ} {x y : Vec d} {u : Vec d → ℝ} {f : Vec d → Vec d}
    {A B : ℝ} (hA : vecNormSq (f y) ≤ A ^ 2)
    (hB : vecNormSq (f x - f y) ≤ B ^ 2 * vecNormSq (x - y)) :
      vecNormSq (u x • f x - u y • f y) ≤
        2 * A ^ 2 * (u x - u y) ^ 2 + 2 * B ^ 2 * (u x ^ 2 * vecNormSq (x - y)) := by
    have hsplit : u x • f x - u y • f y = (u x - u y) • f y + u x • (f x - f y) := by
      rw [sub_smul, smul_sub]
      abel
    rw [hsplit]
    refine (vecNormSq_add_le _ _).trans ?_
    simp only [vecNormSq_smul]
    have h₁ := mul_le_mul_of_nonneg_left (hA) (sq_nonneg (u x - u y))
    have h₂ := mul_le_mul_of_nonneg_left (hB) (sq_nonneg (u x))
    linarith only [h₁, h₂]

private theorem far_integrate_product {d : ℕ} {V : Set (Vec d)} (hV : MeasurableSet V)
    {p i j : Vec d → Vec d → ℝ≥0∞} {c : Vec d → ℝ≥0∞} {a b : ℝ≥0∞}
    (hi : Measurable (fun xy : Vec d × Vec d ↦ i xy.1 xy.2))
    (hj : Measurable (fun xy : Vec d × Vec d ↦ j xy.1 xy.2)) (hc : Measurable c)
    (hp : ∀ x ∈ V, ∀ y ∈ V, p x y ≤ a * i x y + c x * j x y)
    (hb : ∀ x ∈ V, (∫⁻ y in V, j x y) ≤ b) :
    (∫⁻ x in V, ∫⁻ y in V, p x y) ≤
      a * (∫⁻ x in V, ∫⁻ y in V, i x y) + b * ∫⁻ x in V, c x := by
  have hh (x : Vec d) (hx : x ∈ V) :
      (∫⁻ y in V, p x y) ≤ a * (∫⁻ y in V, i x y) + b * c x := by
    have hm : Measurable (fun y : Vec d ↦ (x, y)) := measurable_const.prodMk measurable_id
    have hi' : Measurable (i x) := hi.comp hm
    have hj' : Measurable (j x) := hj.comp hm
    refine (setLIntegral_mono' hV (hp x hx)).trans ?_
    have hai : Measurable (fun y ↦ a * i x y) := measurable_const.mul hi'
    rw [lintegral_add_left hai, lintegral_const_mul a hi',
      lintegral_const_mul _ hj', mul_comm b]
    exact add_le_add_right (mul_le_mul_right (hb x hx) _) _
  have hm : Measurable (fun x ↦ ∫⁻ y in V, i x y) := hi.lintegral_prod_right
  refine (setLIntegral_mono' hV hh).trans_eq ?_
  have hai : Measurable (fun x ↦ a * ∫⁻ y in V, i x y) := measurable_const.mul hm
  rw [lintegral_add_left hai, lintegral_const_mul a hm,
    lintegral_const_mul b hc]

/-- On a cube, the fractional seminorm of a scalar function times a bounded Lipschitz
vector field is controlled by the scalar fractional seminorm and its (L^2) norm.
The scalar function can already have its mean subtracted. -/
theorem exists_far_fracSeminorm_smul_sq_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (l : ℤ) (u : Vec d → ℝ) (f : Vec d → Vec d)
      (A B : ℝ), Measurable u →
      (∀ y ∈ cube z l, vecNormSq (f y) ≤ A ^ 2) →
      (∀ x ∈ cube z l, ∀ y ∈ cube z l, vecNormSq (f x - f y) ≤ B ^ 2 * vecNormSq (x - y)) →
      fracSeminorm (1 / 8) (cube z l) (fun x ↦ u x • f x) ^ 2 ≤
        ENNReal.ofReal (2 * A ^ 2) *
          fracSeminorm (1 / 8) (cube z l) (fun x ↦ Pi.single (0 : Fin d) (u x)) ^ 2 +
        ENNReal.ofReal (C * B ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) *
          (volume (cube z l))⁻¹ * ∫⁻ x in cube z l, ENNReal.ofReal (u x ^ 2) := by
  obtain ⟨K, hK, hnear⟩ := FirstOrder.foShell_lintegral_near d (s := 1 / 8) (by norm_num)
  refine ⟨2 * K, by positivity, ?_⟩
  intro z l u f A B hum hA hB
  let V := cube z l
  have hm : MeasurableSet V := (cube_isDomain z l).1.measurableSet
  let k (x y : Vec d) := ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * (1 / 8 : ℝ)))
  let I (x y : Vec d) := ENNReal.ofReal ((u x - u y) ^ 2) * k x y
  let J (x y : Vec d) := ENNReal.ofReal (vecNormSq (x - y)) * k x y
  have hd : Continuous (fun p : Vec d × Vec d ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hsq := (TwoLevel.chain_continuous_vecNormSq (d := d)).comp hd
  have hk : Measurable (fun p : Vec d × Vec d ↦ k p.1 p.2) := by
    have hv (w : Vec d) : vecNorm w = Real.sqrt (vecNormSq w) := by
      rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Homogenization.Book.Ch02.vecNorm_nonneg _)]
    simp only [k, hv]
    exact hsq.sqrt.measurable.ennreal_ofReal.pow_const _
  have hI : Measurable (fun p : Vec d × Vec d ↦ I p.1 p.2) :=
    (((hum.comp measurable_fst).sub (hum.comp measurable_snd)).pow_const _).ennreal_ofReal.mul hk
  have hJ : Measurable (fun p : Vec d × Vec d ↦ J p.1 p.2) := hsq.measurable.ennreal_ofReal.mul hk
  have hden (x y : Vec d) :
      vecNormSq (Pi.single (0 : Fin d) (u x) - Pi.single (0 : Fin d) (u y)) = (u x - u y) ^ 2 := by
    rw [← Pi.single_sub]
    simp [vecNormSq, vecDot, Pi.single_apply, pow_two]
  have hint (x : Vec d) (hx : x ∈ V) :
      (∫⁻ y in V, J x y) ≤ ENNReal.ofReal (K * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) := by
    simpa only [J, k, ← vecNorm_sq_eq_vecNormSq, show (2 : ℝ) - 2 * (1 / 8) = 7 / 4 by norm_num] using
      hnear z l V hm (Set.Subset.rfl) x hx
  set a := ENNReal.ofReal (2 * A ^ 2) with ha
  set b := ENNReal.ofReal (2 * B ^ 2) with hb
  set R := ENNReal.ofReal (K * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) with hR
  let c (x : Vec d) := b * ENNReal.ofReal (u x ^ 2)
  have hc : Measurable c := measurable_const.mul (hum.pow_const 2).ennreal_ofReal
  have hpt (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∈ V) :
      ENNReal.ofReal (vecNormSq (u x • f x - u y • f y)) * k x y ≤ a * I x y + c x * J x y := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (far_vecNormSq_smul_sub_le (u := u) (hA y hy) (hB x hx y hy))) _).trans_eq ?_
    simp only [ha, hb, I, J, c]
    rw [← mul_assoc (ENNReal.ofReal (2 * B ^ 2) * ENNReal.ofReal (u x ^ 2)),
      ← mul_assoc (ENNReal.ofReal (2 * A ^ 2)), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2 * u x ^ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A ^ 2), ← add_mul,
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (vecNormSq_nonneg _))]
    congr 2
    ring
  have htotal := far_integrate_product hm hI hJ hc hpt hint
  have hnorm (g : Vec d → Vec d) :
      fracSeminorm (1 / 8) V g ^ 2 =
        (volume V)⁻¹ * ∫⁻ x in V, ∫⁻ y in V, ENNReal.ofReal (vecNormSq (g x - g y)) * k x y := by
    unfold fracSeminorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [k]
  change fracSeminorm (1 / 8) V _ ^ 2 ≤ _
  rw [hnorm, hnorm]
  simp only [hden]
  change (volume V)⁻¹ * _ ≤ a * ((volume V)⁻¹ * ∫⁻ x in V, ∫⁻ y in V, I x y) + _
  refine (mul_le_mul_right htotal _).trans_eq ?_
  simp only [c]
  rw [lintegral_const_mul b (hum.pow_const 2).ennreal_ofReal, mul_add,
    mul_left_comm (volume V)⁻¹ a]
  congr 1
  rw [← mul_assoc R b, mul_comm R b, hb, hR, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2)]
  have heq : 2 * B ^ 2 * (K * (3 : ℝ) ^ ((7 / 4 : ℝ) * l)) =
      2 * K * B ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * l) := by ring
  rw [heq]
  change _ = _ * (volume V)⁻¹ * _
  ac_rfl

end AnomalousScaling.LocalStability
