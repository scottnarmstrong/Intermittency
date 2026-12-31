module

public import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Fresh.SpatialAverage
import AnomalousScaling.Fresh.Shell.Average
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Uniform concentration for one-shell averages

The spatial Jensen step of the proof of Theorem 3.7(a,b), applied entrywise
to the one-shell matrices and to their differences from a reference matrix.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

private theorem measurable_oneShellMatrix_on {d : ℕ} [NeZero d] {U D : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hDU : D ⊆ U)
    (k : ℤ) (i j : Fin d) :
    Measurable (fun z : (ℤ → ShellField d) × D ↦ oneShellMatrix hU (z.1 k) z.2 i j) := by
  let f (y : D) (ω : ℤ → ShellField d) := oneShellMatrix hU (ω k) y i j
  have hc (ω : ℤ → ShellField d) : Continuous (fun y ↦ f y ω) := by
    change Continuous ((fun y : Vec d ↦ oneShellMatrix hU (ω k) y i j) ∘ ((↑) : D → Vec d))
    exact (continuousOn_oneShellMatrix_apply hU (ω k) i j).comp_continuous
      (continuous_subtype_val (p := fun y : Vec d ↦ y ∈ D)) (fun y ↦ hDU y.2)
  have hm (y : D) : Measurable (f y) := by
    change Measurable ((fun j' : ShellField d ↦ oneShellMatrix hU j' y i j) ∘
      (fun ω : ℤ → ShellField d ↦ ω k))
    exact (measurable_oneShellMatrix hU (hDU y.2) i j).comp (measurable_pi_apply k)
  have h : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable (u := f) hc hm
  change Measurable (Function.uncurry f ∘ Prod.swap)
  exact h.comp measurable_swap

/-- A bound for the entries of the difference from a reference matrix passes
to the spatial average, with no dependence on the volume of the averaging set. -/
theorem psi2Norm_oneShellAverage_sub_entry_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {U D : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hD : MeasurableSet D) (hDU : D ⊆ U) (hD0 : 0 < volume D) (k : ℤ)
    (i j : Fin d) {R : (ℤ → ShellField d) → ℝ} (hR : Measurable R)
    {B : ℝ} (hB : 0 ≤ B)
    (hψ : ∀ y ∈ D, psi2Norm (fun ω ↦ oneShellMatrix hU (ω k) y i j - R ω) M.P.toMeasure ≤
      ENNReal.ofReal B) :
    psi2Norm (fun ω ↦ volumeAverageMat D (oneShellMatrix hU (ω k)) i j - R ω) M.P.toMeasure ≤
      ENNReal.ofReal B := by
  let V := (volume : Measure (Vec d)) D
  let ν₀ := Measure.comap ((↑) : D → Vec d) volume
  let ν := V⁻¹ • ν₀
  have hV : V < ⊤ := (measure_mono hDU).trans_lt hU.2.1.measure_lt_top
  have hvol : ν₀ Set.univ = V := by
    rw [MeasurableEmbedding.comap_apply (.subtype_coe hD), Set.image_univ,
      Subtype.range_coe_subtype]
    rfl
  let : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, hvol, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hD0.ne' hV.ne⟩
  let F (z : (ℤ → ShellField d) × D) :=
    oneShellMatrix hU (z.1 k) z.2 i j - R z.1
  have hF : Measurable F :=
    (measurable_oneShellMatrix_on hU hDU k i j).sub (hR.comp measurable_fst)
  have he (ω : ℤ → ShellField d) :
      Integrable (fun y ↦ oneShellMatrix hU (ω k) y i j) (volume.restrict D) := by
    let : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
    exact ((memLp_oneShellMatrix hU (ω k) i j).integrable one_le_two).mono_measure
      (Measure.restrict_mono_set _ hDU)
  have he' (ω : ℤ → ShellField d) :
      Integrable (fun y : D ↦ oneShellMatrix hU (ω k) y i j) ν :=
    ((integrableOn_iff_comap_subtypeVal hD).1 (he ω)).smul_measure
      (ENNReal.inv_ne_top.mpr hD0.ne')
  have hFi (ω : ℤ → ShellField d) : Integrable (fun y : D ↦ F (ω, y)) ν := by
    change Integrable (fun y : D ↦ oneShellMatrix hU (ω k) y i j - R ω) ν
    exact (he' ω).sub (integrable_const (R ω))
  have h := psi2Norm_spatialAverage_le M.P.toMeasure ν hF hFi hB (fun y ↦ hψ y y.2)
  refine (psi2Norm_congr_ae (.of_forall fun ω ↦ ?_)).trans_le h
  change _ = ∫ y : D, oneShellMatrix hU (ω k) y i j - R ω ∂ν
  have havg : (∫ y : D, oneShellMatrix hU (ω k) y i j ∂ν) =
      volumeAverageMat D (oneShellMatrix hU (ω k)) i j := by
    have hν₀ := integral_subtype_comap (μ := (volume : Measure (Vec d))) hD
      (fun y ↦ oneShellMatrix hU (ω k) y i j)
    calc
      _ = V⁻¹.toReal • ∫ y : D, oneShellMatrix hU (ω k) y i j ∂ν₀ := integral_smul_measure _ _
      _ = _ := by
        rw [show (∫ y : D, oneShellMatrix hU (ω k) y i j ∂ν₀) = _ from hν₀,
          ENNReal.toReal_inv, smul_eq_mul]
        rfl
  rw [integral_sub (he' ω) (integrable_const (R ω)), integral_const, probReal_univ, one_smul, havg]

/-- The uniform point estimate for the operator norm also controls every one-shell average. -/
theorem exists_psi2Norm_oneShellAverage_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k l : ℤ) (x : Vec d) (D : Set (Vec d)), MeasurableSet D → D ⊆ cube x l →
        0 < volume D →
        psi2Norm (fun ω ↦ matrixOperatorNorm
          (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) := by
  obtain ⟨C, hC, hpoint⟩ := exists_psi2Norm_oneShellMatrix_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, fun M γ cstar hM k l x D hD hDV hD0 ↦ ?_⟩
  rw [mul_assoc]
  refine psi2Norm_matrixOperatorNorm_le (fun i j ↦
    (measurable_average_oneShellMatrix (cube_isDomain x l) hD hDV hD0 i j).comp
      (measurable_pi_apply k)) fun i j ↦ ?_
  simpa only [sub_zero, Function.comp_apply] using
    psi2Norm_oneShellAverage_sub_entry_le M (cube_isDomain x l) hD hDV hD0 k i j
      (R := fun _ ↦ 0) measurable_const (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))
      (fun y hy ↦ (psi2Norm_mono_ae (.of_forall fun ω ↦ by
        rw [sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
        exact abs_entry_le_matrixOperatorNorm _ i j)).trans (hpoint M γ cstar hM k l x y (hDV hy)))

end AnomalousScaling.Fresh
