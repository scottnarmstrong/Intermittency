module

public import AnomalousScaling.Prelim.Defs.Seminorms
import QuenchedIntermittency.Common.FaceAverage.Translation
import AnomalousScaling.Prelim.Defs.Error
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# The (L^2) interior translation estimate on a unit-volume domain

The estimate is invariant under the choice of almost-everywhere representative.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.FaceAverage

variable {d : ℕ}

private theorem translation_coeff {p t s : ℝ} (hp : p = d + 2 * s)
    (ht : 0 < t) (hs : 0 ≤ s) :
    4 * ENNReal.ofReal ((2 * d * t) ^ p) ≤ ENNReal.ofReal (2 * t) ^ d *
      (ENNReal.ofReal (4 * (2 * d) ^ p) * ENNReal.ofReal t ^ (2 * s)) := by
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  have hp₀ : 0 ≤ p := by rw [hp]; positivity
  rw [← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_nonneg ht.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (2 * (d : ℝ)) ^ p),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * t) ^ d),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = t ^ d * (4 * (2 * d) ^ p * t ^ (2 * s)) := by
      rw [Real.mul_rpow hd ht.le, hp, Real.rpow_add ht, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le (by linarith only [ht]) _) (by positivity)

private theorem translation_congr {f g : Vec d → ℝ} {U A : Set (Vec d)}
    {h : Vec d} (hA : A ⊆ U) (hshift : translateSet h A ⊆ U)
    (hfg : f =ᵐ[volume.restrict U] g) :
    (fun x ↦ f (x + h) - f x) =ᵐ[volume.restrict A] fun x ↦ g (x + h) - g x := by
  have hm := (measurePreserving_addRight_restrict_translateSet h A).quasiMeasurePreserving
  filter_upwards [hfg.filter_mono (ae_mono (Measure.restrict_mono hA le_rfl)),
    hm.ae (hfg.filter_mono (ae_mono (Measure.restrict_mono hshift le_rfl)))] with x hx hx'
  rw [hx, hx']

private theorem translation_ae_sub_memLp {f : Vec d → ℝ} {U A : Set (Vec d)} {h : Vec d}
    (hA : A ⊆ U) (hshift : translateSet h A ⊆ U)
    (hf : MemL2On U f) : MemL2On A (fun x ↦ f (x + h) - f x) := by
  have hm := measurePreserving_addRight_restrict_translateSet h A
  have hcomp : MemL2On A (fun x ↦ f (x + h)) := by
    apply MemLp.comp_of_map _ hm.measurable.aemeasurable
    rw [hm.map_eq]
    exact hf.mono_measure (Measure.restrict_mono hshift le_rfl)
  exact hcomp.sub (hf.mono_measure (Measure.restrict_mono hA le_rfl))

private theorem translation_eLpNorm_sq {f : Vec d → ℝ} {A : Set (Vec d)} (hf : MemL2On A f) :
    eLpNorm f 2 (volume.restrict A) ^ (2 : ℕ) = ∫⁻ x in A, ENNReal.ofReal ((f x) ^ 2) := by
  rw [← SpontaneousStochasticity.Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hf.aestronglyMeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

variable [NeZero d]

/-- On a unit-volume domain, the interior (L^2) translation bound is
(C(d,s)t^s) times the fractional seminorm. -/
theorem qigrowD_translation_eLpNorm {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U A : Set (Vec d)}, volume U = 1 → MeasurableSet A →
      ∀ {t : ℝ}, 0 < t → ∀ {h : Vec d}, ‖h‖ ≤ t →
      (∀ x ∈ A, Metric.ball x (2 * t) ⊆ U) →
      ∀ {f : Vec d → ℝ}, MemL2On U f →
        MemL2On A (fun x ↦ f (x + h) - f x) ∧
        eLpNorm (fun x ↦ f (x + h) - f x) 2 (volume.restrict A) ≤
          ENNReal.ofReal (C * t ^ s) *
            fracSeminorm s U (fun x ↦ Pi.single (0 : Fin d) (f x)) := by
  let p : ℝ := d + 2 * s
  let K : ℝ := 4 * (2 * (d : ℝ)) ^ p
  have hK : 0 < K := by
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    dsimp [K]
    positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro U A hvol hA t ht h hh hbuf f hf
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume.restrict U] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hsub : A ⊆ U := fun x hx ↦ hbuf x hx (Metric.mem_ball_self (by positivity))
  have hshift : translateSet h A ⊆ U := by
    rintro x ⟨a, ha, rfl⟩
    refine hbuf a ha (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_lt (by linarith only [ht])
  refine ⟨translation_ae_sub_memLp hsub hshift hf, ?_⟩
  have heq := translation_congr hsub hshift hfg
  rw [eLpNorm_congr_ae heq]
  have hmem := translation_ae_sub_memLp hsub hshift (hf.ae_eq hfg)
  have hsq := translation_eLpNorm_sq hmem
  let J := ∫⁻ x in U, ∫⁻ z in U,
    ENNReal.ofReal (vecNormSq
      (Pi.single (0 : Fin d) (g x) - Pi.single (0 : Fin d) (g z))) *
        ENNReal.ofReal (vecNorm (x - z)) ^ (-p)
  have hJ : fracSeminorm s U (fun x ↦ Pi.single (0 : Fin d) (f x)) = J ^ (1 / 2 : ℝ) := by
    unfold fracSeminorm
    rw [hvol, inv_one, one_mul]
    congr 1
    refine lintegral_congr_ae (hfg.mono fun x hx ↦ ?_)
    refine lintegral_congr_ae (hfg.mono fun z hz ↦ ?_)
    dsimp only
    rw [hx, hz]
  rw [hJ]
  have hb := qigrowD_translation_sq hs ht hA hh hbuf g hg
  rw [← hsq] at hb
  have hcancel := hb.trans (mul_le_mul' (translation_coeff (d := d) rfl ht hs) (le_refl J))
  rw [mul_assoc (ENNReal.ofReal (2 * t) ^ d)] at hcancel
  have hpos : (ENNReal.ofReal (2 * t)) ^ d ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * t)).ne'
  have hfin : (ENNReal.ofReal (2 * t)) ^ d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hbound := (ENNReal.mul_le_mul_iff_right hpos hfin).1 hcancel
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).1
  refine hbound.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast (J ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
    ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hK.le,
    ← Real.rpow_mul_natCast ht.le, show s * (2 : ℕ) = 2 * s by norm_num [mul_comm],
    ENNReal.ofReal_rpow_of_nonneg ht.le (by positivity), ← ENNReal.ofReal_mul hK.le]

end QuenchedIntermittency.FaceAverage
