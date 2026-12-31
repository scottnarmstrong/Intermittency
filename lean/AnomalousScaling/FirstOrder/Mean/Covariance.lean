module

public import AnomalousScaling.FirstOrder.OneShellA.Main
public import AnomalousScaling.Fresh.Inner.Moments
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.betaAt
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The mixed inner-matrix and coarse-slope mean

The lower-shell conditioning and Hölder estimate of AZ 13:513–515.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

private theorem mean_abs_integral_mul_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf2 : eLpNorm f 2 μ ≤ ENNReal.ofReal A) (hg2 : eLpNorm g 2 μ ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧ |∫ ω, f ω * g ω ∂μ| ≤ A * B := by
  have hf' : MemLp f 2 μ := hf2.trans_lt ENNReal.ofReal_lt_top
  have hg' : MemLp g 2 μ := hg2.trans_lt ENNReal.ofReal_lt_top
  have : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by infer_instance
  have hi : Integrable (fun ω ↦ f ω * g ω) μ := hf'.integrable_mul hg'
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  have hn := eLpNorm_smul_le_mul_eLpNorm (p := (2 : ℝ≥0∞)) (q := 2) (r := 1) hf hg
  change eLpNorm (fun ω ↦ f ω * g ω) 1 μ ≤ _ at hn
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_mul hA]
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at hn
  simpa only [Real.enorm_eq_ofReal_abs] using hn.trans (mul_le_mul' hf2 hg2)

private theorem mean_trim_eq {d : ℕ} (M : ABKModel d) :
    (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
  Measure.ext fun t ht ↦ by rw [trim_measurableSet_eq _ ht]; rfl

private theorem mean_integral_completed {d : ℕ} (M : ABKModel d)
    {f : (ℤ → ShellField d) → ℝ} (hf : AEStronglyMeasurable f M.P.toMeasure) :
    ∫ ω, f ω ∂completedLaw M = ∫ ω, f ω ∂M.P.toMeasure := by
  have H := integral_trim_ae (pi_le_completedSigma M) (μ := completedLaw M)
    ((mean_trim_eq M).symm ▸ hf)
  rw [mean_trim_eq] at H
  exact H

private theorem mean_condSlope_entry {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hS : Integrable (coarseSlope M hs i) (completedLaw M)) (a b : Fin d) :
    (fun ω ↦ condSlope M hs i ω a b) =ᵐ[completedLaw M]
      (completedLaw M)[fun ω ↦ coarseSlope M hs i ω a b | sigmaLE M L' Set.univ] := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let T : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have H := T.comp_condExp_comm (m := sigmaLE M L' Set.univ) hS
  change (fun ω ↦ ((completedLaw M)[coarseSlope M hs i | sigmaLE M L' Set.univ] ω) a b)
      =ᵐ[completedLaw M]
    (completedLaw M)[fun ω ↦ coarseSlope M hs i ω a b | sigmaLE M L' Set.univ] at H
  simpa only [condSlope, completedLaw] using H

/-- An entry of the mean of the centered inner matrix times the slope is bounded by the
product of the second-moment bounds, summed over the contracted index. -/
theorem coarseSlope_inner_covariance {d : ℕ} [NeZero d] {n L' L m : ℤ}
    (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hS : Integrable (coarseSlope M hs i) M.P.toMeasure)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQtop : ∀ᵐ ω ∂M.P.toMeasure, matrixOperatorNorm
      (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω - (1 + betaAt M L') • (1 : Mat d)) ≤ K)
    (hQ₂ : eLpNorm (fun ω ↦ matrixOperatorNorm
      (innerMatrix M.nu_pos L' (latticePt n i.1.2) ω - (1 + betaAt M L') • (1 : Mat d)))
      2 M.P.toMeasure ≤ ENNReal.ofReal A)
    (hX₂ : eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω))
      2 (completedLaw M) ≤ ENNReal.ofReal B)
    (a b : Fin d) :
    (let Q := fun ω ↦ innerMatrix M.nu_pos L' (latticePt n i.1.2) ω
     let S := coarseSlope M hs i
     Integrable (fun ω ↦ (Q ω * S ω) a b) M.P.toMeasure ∧
       |(∫ ω, (Q ω * S ω) a b ∂M.P.toMeasure) -
         (1 + betaAt M L') * (∫ ω, S ω a b ∂M.P.toMeasure)| ≤ d * A * B) := by
  let μ := M.P.toMeasure
  let ν := completedLaw M
  let 𝒢 := sigmaLE M L' Set.univ
  have h𝒢 : 𝒢 ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  let Q : (ℤ → ShellField d) → Mat d := fun ω ↦ innerMatrix M.nu_pos L' (latticePt n i.1.2) ω
  let P : (ℤ → ShellField d) → Mat d := fun ω ↦ Q ω - (1 + betaAt M L') • (1 : Mat d)
  let S := coarseSlope M hs i
  let X := condSlope M hs i
  have hSν : Integrable S ν := integrable_of_integrable_trim (pi_le_completedSigma M)
    ((mean_trim_eq M).symm ▸ hS)
  let heval (a b : Fin d) : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have hSab (a b : Fin d) : Integrable (fun ω ↦ S ω a b) μ := (heval a b).integrable_comp hS
  have hSνab (a b : Fin d) : Integrable (fun ω ↦ S ω a b) ν := (heval a b).integrable_comp hSν
  have hmQ (a b : Fin d) : Measurable[𝒢] (fun ω ↦ Q ω a b) :=
    measurable_innerMatrix_of M.nu_pos _ _
      (fun _ _ r c ↦ measurable_coeffField_entry_sigmaLE M M.nu L' (Set.mem_univ _) r c) a b
  have hmP (a b : Fin d) : Measurable[MeasurableSpace.pi] (fun ω ↦ P ω a b) :=
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (Fresh.measurable_innerMatrix M.nu_pos L' _))).sub measurable_const
  have hgP (a b : Fin d) : StronglyMeasurable[𝒢] (fun ω ↦ P ω a b) :=
    ((hmQ a b).sub measurable_const).stronglyMeasurable
  have hbound (a b : Fin d) : ∀ᵐ ω ∂μ, ‖P ω a b‖ ≤ K :=
    hQtop.mono fun ω h ↦ (abs_entry_le_matrixOperatorNorm (P ω) a b).trans h
  have hprod (c : Fin d) : Integrable (fun ω ↦ P ω a c * S ω c b) μ :=
    (hSab c b).bdd_mul (hmP a c).aestronglyMeasurable (hbound a c)
  have hprodν (c : Fin d) : Integrable (fun ω ↦ P ω a c * S ω c b) ν :=
    integrable_of_integrable_trim (pi_le_completedSigma M) ((mean_trim_eq M).symm ▸ hprod c)
  have hXmeas : StronglyMeasurable[completedSigma M] X := stronglyMeasurable_condExp.mono h𝒢
  have hXnorm (c : Fin d) : eLpNorm (fun ω ↦ X ω c b) 2 ν ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_real ((heval c b).continuous.comp_stronglyMeasurable hXmeas).aestronglyMeasurable
      (fun ω ↦ abs_entry_le_matrixOperatorNorm (X ω) c b)).trans hX₂
  have hPnorm (c : Fin d) : eLpNorm (fun ω ↦ P ω a c) 2 ν ≤ ENNReal.ofReal A := by
    rw [← eLpNorm_trim (pi_le_completedSigma M) (hmP a c).stronglyMeasurable, mean_trim_eq]
    exact (eLpNorm_mono_real (hmP a c).aestronglyMeasurable
      (fun ω ↦ abs_entry_le_matrixOperatorNorm (P ω) a c)).trans hQ₂
  have herror (c : Fin d) : |∫ ω, P ω a c * S ω c b ∂μ| ≤ A * B := by
    rw [← mean_integral_completed M (hprod c).aestronglyMeasurable]
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hgP a c) (hprodν c) (hSνab c b)
    have hentry := mean_condSlope_entry M hs i hSν c b
    have H := integral_congr_ae (hpull.trans ((ae_eq_refl (fun ω ↦ P ω a c)).fun_mul hentry.symm))
    have he : (∫ ω, P ω a c * S ω c b ∂ν) = ∫ ω, P ω a c * X ω c b ∂ν :=
      (integral_condExp (μ := ν) (f := (fun ω ↦ P ω a c) * (fun ω ↦ S ω c b)) h𝒢).symm.trans H
    exact (congrArg abs he).le.trans <|
      (mean_abs_integral_mul_le (mΩ := completedSigma M) ((hgP a c).mono h𝒢).aestronglyMeasurable
      ((heval c b).continuous.comp_stronglyMeasurable hXmeas).aestronglyMeasurable hA hB
      (hPnorm c) (hXnorm c)).2
  have heq (ω : ℤ → ShellField d) : (Q ω * S ω) a b =
      (1 + betaAt M L') * S ω a b + ∑ c, P ω a c * S ω c b := by
    have h : Q ω = (1 + betaAt M L') • (1 : Mat d) + P ω := (add_sub_cancel _ _).symm
    rw [h, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
  have h1 := (hSab a b).const_mul (1 + betaAt M L')
  have h2 := integrable_finsetSum Finset.univ fun c _ ↦ hprod c
  simp only
  refine ⟨(h1.add h2).congr (.of_forall fun ω ↦ (heq ω).symm), ?_⟩
  change |(∫ ω, (Q ω * S ω) a b ∂μ) - (1 + betaAt M L') * (∫ ω, S ω a b ∂μ)| ≤ _
  simp_rw [heq]
  rw [integral_add h1 h2, integral_const_mul, add_sub_cancel_left,
    integral_finsetSum _ fun c _ ↦ hprod c]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ herror c).trans_eq
    (by simp [mul_assoc]))

end AnomalousScaling.FirstOrder
