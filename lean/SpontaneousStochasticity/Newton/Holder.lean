module

public import SpontaneousStochasticity.Newton.CubeBounds
import SpontaneousStochasticity.Newton.KernelDifference

/-! # The scaled Hölder estimate on the closed cube -/

public section

open Homogenization MeasureTheory WithLp Set
open scoped ENNReal

namespace SpontaneousStochasticity.Newton

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

private theorem holder_on_cube (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {x x' : Vec d} (hx : x ∈ closure (openCube z a)) (hx' : x' ∈ closure (openCube z a)) :
    a ^ s * ‖newtonField z a b x - newtonField z a b x'‖ ≤
      (2 * ((1 + 2 * d) * (2 : ℝ) ^ d + 3) * (d + 1) / (1 - s)) * a *
        lpNorm b ∞ (volume.restrict (openCube z a)) *
        ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  let B := lpNorm b ∞ μ
  let Δ := ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s
  let K : ℝ := (1 + 2 * d) * (2 : ℝ) ^ d + 3
  let A := newtonSphereArea d
  let R : ℝ := (d + 1 : ℝ) * a
  let g (w y : Vec d) := ‖(toLp 2 (w - y) : EuclideanSpace ℝ (Fin d))‖ ^ (1 - d - s)
  let k (w y : Vec d) := newtonKernel (toLp 2 (w - y))
  have hB : 0 ≤ B := lpNorm_nonneg
  have hΔ : 0 ≤ Δ := Real.rpow_nonneg (norm_nonneg _) _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 < A := newton_sphereArea_pos hd
  have hs₁ : 0 < 1 - s := sub_pos.mpr hs'
  have hfac : 0 ≤ B * (K * A⁻¹ * Δ) :=
    mul_nonneg hB (mul_nonneg (mul_nonneg hK (inv_nonneg.mpr hA.le)) hΔ)
  obtain ⟨hi, hI⟩ := newton_cube_radial_bound hd ha hs' hx
  obtain ⟨hi', hI'⟩ := newton_cube_radial_bound hd ha hs' hx'
  have hdiff : ∀ᵐ y ∂μ,
      ‖b y • k x y - b y • k x' y‖ ≤ (B * (K * A⁻¹ * Δ)) * (g x y + g x' y) := by
    filter_upwards [ae_le_lpNorm_exponent_top hb] with y hy
    have he : (toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) - toLp 2 (x' - y) = toLp 2 (x - x') := by
      change toLp 2 ((x - y) - (x' - y)) = toLp 2 (x - x')
      congr 1
      abel
    have hk := newton_kernel_difference_le hd hs hs' (toLp 2 (x - y)) (toLp 2 (x' - y))
    rw [he] at hk
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul hy hk (norm_nonneg _) hB
  have hbound : ‖newtonField z a b x - newtonField z a b x'‖ ≤
      (B * (K * A⁻¹ * Δ)) * (2 * (A * (R ^ (1 - s) / (1 - s)))) := by
    calc
      _ = ‖∫ y, b y • k x y - b y • k x' y ∂μ‖ := by
        exact congrArg norm (integral_sub (newton_field_integrableOn hd ha hb hx)
          (newton_field_integrableOn hd ha hb hx')).symm
      _ ≤ ∫ y, (B * (K * A⁻¹ * Δ)) * (g x y + g x' y) ∂μ :=
        norm_integral_le_of_norm_le ((hi.add hi').const_mul _) hdiff
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hi hi', two_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hI hI') hfac
  have hdim : (1 : ℝ) ≤ d + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hdim_pow : (d + 1 : ℝ) ^ (1 - s) ≤ d + 1 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hdim (show 1 - s ≤ 1 by linarith only [hs])
  have hscale : a ^ s * R ^ (1 - s) ≤ (d + 1 : ℝ) * a := by
    dsimp [R]
    rw [Real.mul_rpow (by positivity) ha.le, ← mul_left_comm, ← Real.rpow_add ha,
      show s + (1 - s) = 1 by ring, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hdim_pow ha.le
  calc
    _ ≤ a ^ s * ((B * (K * A⁻¹ * Δ)) * (2 * (A * (R ^ (1 - s) / (1 - s))))) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ha.le _)
    _ = (2 * K * B * Δ / (1 - s)) * (a ^ s * R ^ (1 - s)) := by
      field_simp [hA.ne', hs₁.ne']
    _ ≤ (2 * K * B * Δ / (1 - s)) * ((d + 1 : ℝ) * a) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by dsimp [K, B, Δ, μ]; ring

/-- The pairwise form of the Newtonian field’s scaled Hölder
seminorm estimate, with the dimension constant chosen before the cube, load and exponent. -/
theorem newton_field_scaled_holder (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      MemLp b ∞ (volume.restrict (openCube z ((3 : ℝ) ^ M))) →
      ∀ s : ℝ, 0 < s → s < 1 →
      ∀ x ∈ closure (openCube z ((3 : ℝ) ^ M)),
      ∀ x' ∈ closure (openCube z ((3 : ℝ) ^ M)),
        ((3 : ℝ) ^ (s * (M : ℝ))) *
          ‖newtonField z ((3 : ℝ) ^ M) b x - newtonField z ((3 : ℝ) ^ M) b x'‖ ≤
        (C / (1 - s)) * (3 : ℝ) ^ M * lpNorm b ∞
          (volume.restrict (openCube z ((3 : ℝ) ^ M))) *
          ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s := by
  refine ⟨2 * ((1 + 2 * d) * (2 : ℝ) ^ d + 3) * (d + 1), by positivity, ?_⟩
  intro z M b hb s hs hs' x hx x' hx'
  rw [mul_comm s (M : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast]
  exact holder_on_cube (by omega) (zpow_pos (by norm_num) _) hb hs hs' hx hx'

end SpontaneousStochasticity.Newton
