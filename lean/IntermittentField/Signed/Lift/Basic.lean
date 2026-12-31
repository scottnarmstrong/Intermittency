module

public import IntermittentField.Signed.Lift.Limit
public import IntermittentField.Signed.Dual.Compare
import IntermittentField.Signed.Dual.Calculus

/-!
# (e.inv.lift) on the dual carrier

`sections/07-inviscid.tex:157` and 246–247: if `f ∈ L²` has compact support and every `∂_i f` (the
entry `(i, j i)` of a matrix functional `L`) has finite `H^{-s}` norm, then `f ∈ H^{1-s}`, with
`‖f‖_{H^{1-s}} ≤ ‖f‖_{L²} + (2π)^{s-1} ‖L‖_{H^{-s}}`.
Proof: mollify, apply the Fourier formula to `∇(ρ_ε * f)`, then Fatou as `ε → 0`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos SpontaneousStochasticity
open scoped ENNReal

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

/-- **(e.inv.lift) on the dual carrier.** Let `s > 0`, `f ∈ L²(ℝ^d)` with compact support, and
`L` a linear functional on matrix test functions with `L (e_i ⊗ e_{j i} φ) = -∫ f ∂_i φ`
(that is, `L` has `∂_i f` as its `(i, j i)` entry) and `‖L‖_{H^{-s}} ≤ B`. Then
`‖f‖_{H^{1-s}} ≤ ‖f‖_{L²} + (2π)^{s-1} B`. -/
theorem sglift_hasSobolevNormLE {s : ℝ} (hs : 0 < s) {j : Fin d → Fin d}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : MemLp f 2) (hfc : HasCompactSupport f)
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L)
    (hLf : ∀ (i : Fin d) (φ : TF d), L (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : sobolevNegNorm s L ≤ ENNReal.ofReal B) :
    HasSobolevNormLE (1 - s) (fun y : Homogenization.Vec d => f (WithLp.toLp 2 y))
      ((eLpNorm f 2 volume).toReal + (2 * Real.pi) ^ (s - 1) * B) := by
  have hf1 : Integrable f := by
    have : IsFiniteMeasure (volume.restrict (tsupport f)) :=
      ⟨by simpa using hfc.isCompact.measure_lt_top⟩
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1
      ((hf2.restrict _).integrable (by norm_num))
  have hlim := sglift_bound_lim hs hf1 hfc hL hLf hB
  refine (sgdual_hasSobolevNormLE_iff (1 - s) hf1 hf2 _).2 ⟨by positivity, ?_⟩
  set b : ℝ := (2 * Real.pi) ^ (s - 1) with hb
  set F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) ξ‖ₑ ^ 2
    with hF
  have hFm : Measurable F := by
    have : Continuous (𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1.ofReal
    exact this.enorm.measurable.pow_const 2
  -- the pointwise real inequality
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖ ^ 2) ^ (1 - s) ≤
      1 + b ^ 2 * ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := fun ξ => by
    have hA : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    have h1 : (1 + ‖ξ‖ ^ 2) ^ (1 - s) = (1 + ‖ξ‖ ^ 2) ^ (-s) + (1 + ‖ξ‖ ^ 2) ^ (-s) * ‖ξ‖ ^ 2 := by
      rw [show 1 - s = -s + 1 by ring, Real.rpow_add hA, Real.rpow_one]; ring
    have h2 : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖])
      (by linarith)
    have h3 := sgdual_weight_neg_ge (d := d) hs.le ξ
    have h4 : b ^ 2 * (4 * Real.pi ^ 2) = ((2 * Real.pi) ^ s) ^ 2 := by
      rw [hb, Real.rpow_sub_one (by positivity)]
      field_simp
      ring
    calc _ ≤ 1 + (1 + ‖ξ‖ ^ 2) ^ (-s) * ‖ξ‖ ^ 2 := by rw [h1]; linarith
      _ ≤ 1 + ((2 * Real.pi) ^ s) ^ 2 * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) * ‖ξ‖ ^ 2 := by
          gcongr
      _ = _ := by rw [← h4]; ring
  have hpt' : ∀ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 - s)) * F ξ ≤
      F ξ + ENNReal.ofReal (b ^ 2) * (ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * F ξ)) := fun ξ => by
    have hw : 0 ≤ (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) := Real.rpow_nonneg (by positivity) _
    calc _ ≤ ENNReal.ofReal (1 + b ^ 2 * ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) *
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) * F ξ := mul_le_mul' (ENNReal.ofReal_le_ofReal (hpt ξ)) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hw, ENNReal.ofReal_one, add_mul, one_mul, mul_assoc, mul_assoc]
  have hf2' : MemLp (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) 2 := hf2.ofReal
  have hpl := sgdual_lintegral_fourier_sq hf1.ofReal hf2'
  have hL2 : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖((f x : ℝ) : ℂ)‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := by
    rw [← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq volume f hf2.aestronglyMeasurable]
    exact lintegral_congr fun x => by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  calc _ ≤ ∫⁻ ξ, (F ξ + ENNReal.ofReal (b ^ 2) * (ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * F ξ))) := lintegral_mono hpt'
    _ = (∫⁻ ξ, F ξ) + ENNReal.ofReal (b ^ 2) * ∫⁻ ξ, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        (ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * F ξ) := by
      rw [lintegral_add_left hFm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ eLpNorm f 2 volume ^ 2 + ENNReal.ofReal (b ^ 2) * ENNReal.ofReal B ^ 2 := by
      exact add_le_add (le_of_eq (hpl.trans hL2)) (mul_le_mul' le_rfl hlim)
    _ ≤ _ := by
      have e1 : eLpNorm f 2 volume = ENNReal.ofReal (eLpNorm f 2 volume).toReal :=
        (ENNReal.ofReal_toReal hf2.eLpNorm_ne_top).symm
      have e2 : ENNReal.ofReal (b ^ 2) * ENNReal.ofReal B ^ 2 = ENNReal.ofReal (b * B) ^ 2 := by
        rw [← ENNReal.ofReal_pow hB0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow
          (mul_nonneg (by positivity) hB0)]
        ring_nf
      rw [e2, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), add_sq]
      conv_lhs => rw [e1]
      rw [add_right_comm]
      exact le_self_add

end IntermittentField
