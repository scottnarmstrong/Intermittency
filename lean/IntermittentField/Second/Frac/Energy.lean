module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.cube
public import SpontaneousStochasticity.Fractional.FrozenCarrier
import AnomalousScaling.Prelim.Shared.Subdivision

/-!
# The unit cube `D` and the Gagliardo seminorm of AZ against SS's `fractionalEnergy`

`D = cube 0 0` is the open unit cube of `Vec d`, equal to SS's `openCube 0 1`. AZ's seminorm
`fracSeminorm s D ψ` of a vector field (normalised by `|D| = 1`) is the sum, over the coordinates,
of SS's `fractionalEnergy s` of the components on `D` (`sofrac_seminorm_sq_eq`), for fields with
measurable components.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
  SpontaneousStochasticity.Fractional
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)

/-- Membership in `D`: all coordinates have modulus `< 1/2`. -/
theorem sofrac_mem_cube {x : Vec d} : x ∈ cube (0 : Vec d) 0 ↔ ∀ i, |x i| < 1 / 2 :=
  Root.rootNear_mem_cube_iff.trans (by simp)

/-- `D` is SS's open cube `openCube 0 1`. -/
theorem sofrac_cube_eq : cube (0 : Vec d) 0 = openCube (0 : Vec d) 1 := by
  ext x
  simp [sofrac_mem_cube, openCube, Set.mem_pi, abs_lt]

/-- `|D| = 1`. -/
theorem sofrac_volume_cube : volume (cube (0 : Vec d) 0) = 1 := by
  rw [sofrac_cube_eq, openCube, Real.volume_pi_Ioo]
  norm_num

/-- Any two points of `D` are at distance at most `√d`. -/
theorem sofrac_vecNorm_sub_sq_le {x y : Vec d} (hx : x ∈ cube (0 : Vec d) 0)
    (hy : y ∈ cube (0 : Vec d) 0) : vecNorm (x - y) ^ 2 ≤ d := by
  rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
  calc ∑ i, (x - y) i * (x - y) i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h1 := abs_lt.1 (sofrac_mem_cube.1 hx i)
        have h2 := abs_lt.1 (sofrac_mem_cube.1 hy i)
        simp only [Pi.sub_apply]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
    _ = d := by simp

/-- `ofLp : EuclideanSpace ℝ (Fin d) → Vec d` is a measurable embedding. -/
theorem sofrac_measurableEmbedding_ofLp :
    MeasurableEmbedding (WithLp.ofLp : (Eucl d) → Vec d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding

/-- Transfer of a double integral over a set from `Vec d` to `EuclideanSpace`. -/
private theorem sofrac_lintegral_transfer (U : Set (Vec d)) (F : Vec d → Vec d → ℝ≥0∞) :
    ∫⁻ x in U, ∫⁻ y in U, F x y =
      ∫⁻ x in (WithLp.ofLp ⁻¹' U : Set (Eucl d)), ∫⁻ y in (WithLp.ofLp ⁻¹' U : Set (Eucl d)),
        F (WithLp.ofLp x) (WithLp.ofLp y) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  rw [← hmp.setLIntegral_comp_preimage_emb sofrac_measurableEmbedding_ofLp
    (fun x => ∫⁻ y in U, F x y) U]
  refine lintegral_congr fun x => ?_
  exact (hmp.setLIntegral_comp_preimage_emb sofrac_measurableEmbedding_ofLp (F (WithLp.ofLp x)) U).symm

/-- The Gagliardo seminorm depends on the field only up to null sets. -/
theorem sofrac_seminorm_congr {s : ℝ} {U : Set (Vec d)} {ψ ψ' : Vec d → Vec d}
    (h : ψ =ᵐ[volume.restrict U] ψ') : fracSeminorm s U ψ = fracSeminorm s U ψ' := by
  unfold fracSeminorm
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- The intrinsic norm depends on the field only up to null sets of `U`. -/
theorem sofrac_fullNorm_congr {s : ℝ} {l : ℤ} {U : Set (Vec d)} {ψ ψ' : Vec d → Vec d}
    (h : ψ =ᵐ[volume.restrict U] ψ') : fracFullNorm s l U ψ = fracFullNorm s l U ψ' := by
  unfold fracFullNorm volumeAverage
  rw [sofrac_seminorm_congr h]
  congr 4
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The two kernels agree pointwise. -/
private theorem sofrac_kernel (s : ℝ) (g : Vec d → ℝ) (x y : Vec d) :
    ENNReal.ofReal ((g x - g y) ^ 2) * ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) =
      ‖g (WithLp.ofLp (WithLp.toLp 2 y)) - g (WithLp.ofLp (WithLp.toLp 2 x))‖ₑ ^ 2 *
        ENNReal.ofReal ((‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ ((d : ℝ) + 2 * s))⁻¹) := by
  have hn : vecNorm (x - y) = ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
    rw [vecNorm, ← norm_neg]; simp
  rw [hn]
  rcases (norm_nonneg (WithLp.toLp 2 y - WithLp.toLp 2 x)).eq_or_lt with h0 | hpos
  · have : x = y := by
      have := norm_eq_zero.1 h0.symm
      exact (WithLp.toLp_injective 2) (sub_eq_zero.1 this).symm
    subst this
    simp
  · rw [ENNReal.ofReal_rpow_of_pos hpos, ← Real.rpow_neg hpos.le]
    have e : ‖g y - g x‖ₑ ^ 2 = ENNReal.ofReal ((g x - g y) ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      congr 1; ring
    simp only [e]

/-- The scalar kernel on the Euclidean carrier. -/
private noncomputable def sofracB (s : ℝ) (g : Vec d → ℝ) (x y : Eucl d) : ℝ≥0∞ :=
  ‖g y.ofLp - g x.ofLp‖ₑ ^ 2 * ENNReal.ofReal ((‖y - x‖ ^ ((d : ℝ) + 2 * s))⁻¹)

private theorem sofracB_measurable (s : ℝ) {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (sofracB s g)) := by
  unfold sofracB
  fun_prop

private theorem sofrac_vecNormSq_kernel (s : ℝ) (ψ : Vec d → Vec d) (x y : Eucl d) :
    ENNReal.ofReal (vecNormSq (ψ x.ofLp - ψ y.ofLp)) *
      ENNReal.ofReal (vecNorm (x.ofLp - y.ofLp)) ^ (-((d : ℝ) + 2 * s)) =
      ∑ i, sofracB s (fun z => ψ z i) x y := by
  rw [vecNormSq, vecDot, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_self_nonneg _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := sofrac_kernel s (fun z => ψ z i) x.ofLp y.ofLp
  simp only [WithLp.toLp_ofLp] at this
  rw [Pi.sub_apply, ← sq]
  exact this

/-- `𝔥_s(ψ; D)²` as a double integral over `D` (`|D| = 1`). -/
theorem sofrac_seminorm_sq (s : ℝ) (ψ : Vec d → Vec d) :
    fracSeminorm s (cube (0 : Vec d) 0) ψ ^ 2 = ∫⁻ x in cube (0 : Vec d) 0,
      ∫⁻ y in cube (0 : Vec d) 0, ENNReal.ofReal (vecNormSq (ψ x - ψ y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := by
  have hvol : (volume (cube (0 : Vec d) 0))⁻¹ = 1 := by rw [sofrac_volume_cube]; simp
  have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  unfold fracSeminorm
  rw [← ENNReal.rpow_mul_natCast, h12, ENNReal.rpow_one, hvol, one_mul]

/-- `𝔥_s(ψ; D)² = ∑_i fractionalEnergy_D(ψ_i)` for fields with measurable components. -/
theorem sofrac_seminorm_sq_eq (s : ℝ) (ψ : Vec d → Vec d) (hψ : ∀ i, Measurable fun x => ψ x i) :
    fracSeminorm s (cube (0 : Vec d) 0) ψ ^ 2 =
      ∑ i, fractionalEnergy s
        (volume.restrict (WithLp.ofLp ⁻¹' openCube (0 : Vec d) 1 : Set (Eucl d)))
        (fun x : Eucl d => ψ (WithLp.ofLp x) i) := by
  rw [sofrac_seminorm_sq, sofrac_lintegral_transfer, sofrac_cube_eq]
  have hm : ∀ i, Measurable (Function.uncurry (sofracB s fun z => ψ z i)) := fun i =>
    sofracB_measurable s (hψ i)
  refine (lintegral_congr fun x => lintegral_congr fun y => sofrac_vecNormSq_kernel s ψ x y).trans ?_
  refine (lintegral_congr fun x => lintegral_finsetSum _ fun i _ =>
    (hm i).comp measurable_prodMk_left).trans ?_
  refine (lintegral_finsetSum _ fun i _ => (hm i).lintegral_prod_right').trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fractionalEnergy, Function.uncurry_apply_pair, sofracB, finrank_euclideanSpace_fin]

end IntermittentField

