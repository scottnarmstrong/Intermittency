module

public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! # Rescaling the fractional seminorm in Proposition 10.3, Step 5 -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling
open scoped ENNReal Pointwise

namespace QuenchedIntermittency.Separation

private theorem qigrowC_kernel_pullback {d : ℕ} {r : ℝ} (hr : 0 < r) (α : ℝ)
    (f : Vec d → Vec d) (x y : Vec d) :
    ENNReal.ofReal (vecNormSq (f (r • x) - f (r • y))) *
        ENNReal.ofReal (vecNorm (x - y)) ^ α =
      ENNReal.ofReal (r ^ (-α)) *
        (ENNReal.ofReal (vecNormSq (f (r • x) - f (r • y))) *
          ENNReal.ofReal (vecNorm (r • x - r • y)) ^ α) := by
  rw [← smul_sub, AnomalousScaling.TwoLevel.chain_vecNorm_smul, abs_of_pos hr,
    ENNReal.ofReal_mul hr.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_rpow_of_pos (p := α) hr]
  have hcancel : ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal (r ^ α) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  let a := ENNReal.ofReal (vecNormSq (f (r • x) - f (r • y)))
  let b := ENNReal.ofReal (vecNorm (x - y)) ^ α
  calc
    a * b = (ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal (r ^ α)) * (a * b) := by
      rw [hcancel, one_mul]
    _ = _ := by dsimp only [a, b]; ac_rfl

private theorem qigrowC_double_lintegral_map {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [SFinite ν] {T : E → E} (hT : Measurable T)
    {A : ℝ≥0∞} (hmap : μ.map T = A • ν) (C : ℝ≥0∞)
    {k : E → E → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) :
    (∫⁻ x, (∫⁻ y, C * k (T x) (T y) ∂μ) ∂μ) =
      C * A * A * ∫⁻ x, (∫⁻ y, k x y ∂ν) ∂ν := by
  have hcomp (x : E) : (∫⁻ y, C * k x (T y) ∂μ) = (C * A) * ∫⁻ y, k x y ∂ν := by
    have hm : Measurable (k x) := hk.comp measurable_prodMk_left
    have hm' : Measurable (fun y ↦ C * k x y) := measurable_const.mul hm
    rw [← lintegral_map hm' hT, hmap, lintegral_smul_measure,
      lintegral_const_mul C hm, smul_eq_mul]
    ac_rfl
  let F (x : E) := ∫⁻ y, k x y ∂ν
  have hm : Measurable F := hk.lintegral_prod_right
  have hmT : Measurable (fun x ↦ F (T x)) := hm.comp hT
  simp_rw [hcomp]
  change (∫⁻ x, (C * A) * F (T x) ∂μ) = (C * A) * A * ∫⁻ x, F x ∂ν
  rw [lintegral_const_mul _ hmT, ← lintegral_map hm hT, hmap, lintegral_smul_measure, smul_eq_mul]
  ac_rfl

/-- A spatial dilation by `r` multiplies the normalized fractional seminorm
of the pulled-back field by `r ^ s`. -/
theorem qigrowC_frac_pullback {d : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : AEMeasurable g (volume.restrict (r • U))) :
    fracSeminorm s U (fun x ↦ g (r • x)) =
      ENNReal.ofReal (r ^ s) * fracSeminorm s (r • U) g := by
  let T (x : Vec d) := r • x
  let α := -((d : ℝ) + 2 * s)
  let μ : Measure (Vec d) := volume.restrict U
  let ν : Measure (Vec d) := volume.restrict (r • U)
  let A := ENNReal.ofReal ((r ^ d)⁻¹)
  have hT : Measurable T := measurable_const_smul r
  have hmap : μ.map T = A • ν := map_smul_volume_restrict hr U
  have hA₀ : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos hr _))
  have hAtop : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : Measure.QuasiMeasurePreserving T μ ν := ⟨hT, hmap ▸ Measure.smul_absolutelyContinuous⟩
  have heq : (fun x ↦ g (r • x)) =ᵐ[μ] fun x ↦ hg.mk g (r • x) :=
    hq.ae (show ∀ᵐ y ∂ν, g y = hg.mk g y from hg.ae_eq_mk)
  rw [FirstOrder.foShell_fracSeminorm_congr s heq,
    FirstOrder.foShell_fracSeminorm_congr s hg.ae_eq_mk]
  let f := hg.mk g
  let k (x y : Vec d) := ENNReal.ofReal (vecNormSq (f x - f y)) *
    ENNReal.ofReal (vecNorm (x - y)) ^ α
  have hk : Measurable (Function.uncurry k) := by
    have hn : Measurable (vecNorm : Vec d → ℝ) := Fresh.Vector.continuous_euclideanVecNorm.measurable
    have hdiff : Measurable (fun p : Vec d × Vec d ↦ f p.1 - f p.2) :=
      (hg.measurable_mk.comp measurable_fst).sub (hg.measurable_mk.comp measurable_snd)
    unfold Function.uncurry k
    simp only [← vecNorm_sq_eq_vecNormSq]
    exact ((hn.comp hdiff).pow_const 2).ennreal_ofReal.mul
      ((hn.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.pow_const α)
  have hkT (x y : Vec d) :
      ENNReal.ofReal (vecNormSq (f (T x) - f (T y))) *
        ENNReal.ofReal (vecNorm (x - y)) ^ α =
      ENNReal.ofReal (r ^ (-α)) * k (T x) (T y) :=
    qigrowC_kernel_pullback hr α f x y
  unfold fracSeminorm
  change ((volume U)⁻¹ * ∫⁻ x, (∫⁻ y, ENNReal.ofReal (vecNormSq (f (T x) - f (T y))) *
    ENNReal.ofReal (vecNorm (x - y)) ^ α ∂μ) ∂μ) ^ (1 / 2 : ℝ) =
    ENNReal.ofReal (r ^ s) * ((volume (r • U))⁻¹ * ∫⁻ x, (∫⁻ y, k x y ∂ν) ∂ν) ^ (1 / 2 : ℝ)
  simp_rw [hkT]
  rw [qigrowC_double_lintegral_map hT hmap _ hk]
  have hvol : volume U = A * volume (r • U) := by
    have h := congrArg (fun σ : Measure (Vec d) ↦ σ Set.univ) hmap
    simpa only [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, μ, ν,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply, smul_eq_mul] using h
  let J := ∫⁻ x, (∫⁻ y, k x y ∂ν) ∂ν
  let V := volume (r • U)
  let C := ENNReal.ofReal (r ^ (-α))
  have hnorm : (A * V)⁻¹ * (C * A * A * J) = (C * A) * (V⁻¹ * J) := by
    rw [ENNReal.mul_inv (Or.inl hA₀) (Or.inl hAtop)]
    calc
      _ = (A⁻¹ * A) * ((C * A) * (V⁻¹ * J)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hA₀ hAtop, one_mul]
  change ((volume U)⁻¹ * (C * A * A * J)) ^ (1 / 2 : ℝ) =
    ENNReal.ofReal (r ^ s) * (V⁻¹ * J) ^ (1 / 2 : ℝ)
  rw [hvol, hnorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  dsimp only [A, α, C]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast,
    ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    ← Real.rpow_mul hr.le]
  congr 2
  ring

end QuenchedIntermittency.Separation
