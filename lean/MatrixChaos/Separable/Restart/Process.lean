module

public import MatrixChaos.Separable.Restart.Chaos
public import MatrixChaos.Separable.Restart.FieldLaw
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.sepChaos_spec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The restarted process and its description by ratios

The entire fine-scale process is independent of the past. Its field law is unchanged after
recentring and rescaling space. At each point it agrees almost surely with the matrix ratio
used to define the band in the paper.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The whole time-space field of restarted chaos is independent of the augmented past. -/
theorem indep_sepChaos_restart_past (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (β : ℝ) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) =>
        sepChaos (isSepNoise_restart hX s hk₀.1) β p.1 (Real.exp (s : ℝ) • p.2) ω) inferInstance)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s) P := by
  have hind := (Indep.sup_nullSets (indep_restart hX s).symm).symm
  refine indep_of_indep_of_le_left hind ?_
  rw [MeasurableSpace.comap_process_pi]
  refine iSup_le fun p => ?_
  have hst : s ≤ s + p.1 := le_self_add
  have hm := measurable_sepChaos_band hX hk₀ hk₀1 β hst (id : EuclideanSpace ℝ (Fin d) → _)
  have he := ((measurable_pi_apply p.2).comp hm).comap_le
  simp only [Function.comp_def, id_eq, add_tsub_cancel_left] at he
  refine he.trans (sup_le_sup_right (iSup_le fun u => ?_) _)
  rw [MeasurableSpace.comap_process_pi]
  refine iSup_le fun y => ?_
  have hsu : s + ((u : ℝ≥0) - s) = u := add_tsub_cancel_of_le u.2.1
  rw [← hsu]
  exact le_iSup_of_le ((u : ℝ≥0) - s) (le_iSup
    (fun z => MeasurableSpace.comap (fun ω => X (s + ((u : ℝ≥0) - s)) ω z - X s ω z)
      inferInstance) y)

omit [IsProbabilityMeasure P] in
private theorem sepNoise_translate (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (b : EuclideanSpace ℝ (Fin d)) :
    IsSepNoise P (fun t ω x => X t ω (b + x)) σS2 σΩ2 k₀ := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  refine ⟨fun t x => hX.measurable t (b + x), g.comp_right (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (p.1, b + p.2)),
    fun t x => hX.centred t (b + x), fun ω x => hX.continuous ω (b + x),
    fun t ω x => hX.traceless t ω (b + x), ?_⟩
  intro t u x y i j k l
  rw [hX.cov]
  simp only [kernelK, add_sub_add_left_eq_sub]

/-- At every spatial centre, recentering and rescaling a restarted field gives the original
time-space field law on the product measurable space. -/
theorem identDistrib_sepChaos_restart_center (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (β : ℝ) (s : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) =>
        sepChaos (isSepNoise_restart hX s hk₀.1) β p.1
          (Real.exp (s : ℝ) • (x₀ + Real.exp (-(s : ℝ)) • p.2)) ω)
      (fun ω (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) => sepChaos hX β p.1 p.2 ω) P P := by
  let hR := isSepNoise_restart hX s hk₀.1
  let b := Real.exp (s : ℝ) • x₀
  have he (u : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
      sepChaos (sepNoise_translate hR b) β u z = sepChaos hR β u (b + z) :=
    (sepChaos_spec hR β u (b + z)).2 _ (sepChaos_spec (sepNoise_translate hR b) β u z).1
  have hs (z : EuclideanSpace ℝ (Fin d)) :
      Real.exp (s : ℝ) • (x₀ + Real.exp (-(s : ℝ)) • z) = b + z := by
    rw [smul_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  simpa only [he, hs] using identDistrib_sepChaos_field (sepNoise_translate hR b) hX β

/-- At each spatial point, the band agrees almost surely with the matrix ratio
`E_t(x) E_s(x)⁻¹` of any jointly measurable chaos version. -/
theorem sepChaos_band_eq_mul_inv_ae (hd : 2 ≤ d) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (β : ℝ)
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (fun ω => E t ω x * (E s ω x)⁻¹) =ᵐ[P]
      sepChaos (isSepNoise_restart hX s hk₀.1) β (t - s) (Real.exp (s : ℝ) • x) := by
  have hdet := Brownian.ae_det_dyadicLimit hd (hX.isSlBrownian_apply hk₀1 x) β s
    (sepChaos_spec hX β s x).1
  have h := sepChaos_restart_ae hX hk₀ hk₀1 β s (t - s) x
  rw [add_tsub_cancel_of_le hst] at h
  filter_upwards [h, hdet, hE.2 s x, hE.2 t x] with ω hh hD hs ht
  change E s ω x = sepChaos hX β s x ω at hs
  change E t ω x = sepChaos hX β t x ω at ht
  rw [hs, ht, hh]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ (hD ▸ isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _))

end MatrixChaos.Separable
