module

public import MatrixChaos.Tree.Law.Driver
public import MatrixChaos.Common.Euler.Defs.Driver
import MatrixChaos.Tree.Law.Covariance
import MatrixChaos.Common.Euler.Defs.Brownian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Each path driver satisfies the Euler-product hypotheses -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Tree

variable {E Ω : Type*} [Fintype E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {σS2 σΩ2 : ℝ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {len : E → ℝ≥0} {β : ℝ} {es : List E}

private theorem path_cov_same (hG : IsSlBrownian P G σS2 σΩ2) (he : es.Nodup)
    {s t : ℝ≥0} (hs : s ≤ pathLength len es) (i j k l : Fin d) :
    cov[(fun ω => pathDriver G len β 0 es s ω i j),
      (fun ω => pathDriver G len β 0 es t ω k l); Measure.pi fun _ : E => P] =
      (min s t : ℝ≥0) * (β ^ 2 * isoTensor d σS2 σΩ2 i j k l) := by
  simpa only [List.append_nil, tsub_zero, min_eq_right ((min_le_left s t).trans hs)] using
    (pathDriver_covariance (len := len) (β := β) hG he (List.disjoint_nil_right _)
      (List.disjoint_nil_right _) (List.disjoint_nil_right []) 0 s t i j k l)

private theorem path_cov_increments (hG : IsSlBrownian P G σS2 σΩ2) (he : es.Nodup)
    {a b c e : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hend : e ≤ pathLength len es)
    (i j k l : Fin d) :
    cov[(fun ω => (pathDriver G len β 0 es b ω - pathDriver G len β 0 es a ω) i j),
      (fun ω => (pathDriver G len β 0 es e ω - pathDriver G len β 0 es c ω) k l);
        Measure.pi fun _ : E => P] = 0 := by
  simp only [Matrix.sub_apply]
  have ha := hab.trans (hbc.trans (hce.trans hend))
  have hb := hbc.trans (hce.trans hend)
  have hm u v w := pathDriver_entry_memLp (len := len) (β := β) hG 0 u es v w
  rw [covariance_fun_sub_fun_sub (hm b i j) (hm a i j) (hm e k l) (hm c k l),
    path_cov_same hG he hb, path_cov_same hG he hb,
    path_cov_same hG he ha, path_cov_same hG he ha,
    min_eq_left (hbc.trans hce), min_eq_left hbc,
    min_eq_left (hab.trans (hbc.trans hce)), min_eq_left (hab.trans hbc), sub_self, sub_add_cancel]

omit [IsProbabilityMeasure P] in
/-- At the path length the concatenated driver has the same constant covariance density as
each individual edge driver. -/
theorem pathDriver_isEulerDriver (hG : IsSlBrownian P G σS2 σΩ2) (he : es.Nodup) :
    IsEulerDriver (Measure.pi fun _ : E => P) (pathLength len es)
      (β ^ 2 * ⨆ (i) (j) (k) (l), |isoTensor d σS2 σΩ2 i j k l|)
      (pathDriver G len β 0 es) (fun _ i j k l => β ^ 2 * isoTensor d σS2 σΩ2 i j k l) := by
  have := hG.gaussian.isProbabilityMeasure
  let a := pathLength len es
  let B := pathDriver G len β 0 es
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun t : Set.Iic a => B t)
      (Measure.pi fun _ : E => P) :=
    (pathDriver_gaussian hG len β).comp_right (fun t : Set.Iic a => (es, (t : ℝ≥0)))
  have hb := hG.isEulerDriver β a
  refine ⟨fun t => pathDriver_measurable hG len β 0 t es,
    fun ω => (pathDriver_continuous hG len β 0 es ω).continuousOn,
    pathDriver_zero hG len β 0 es, hg, ?_, fun t _ => pathDriver_centred hG 0 t es,
    hb.sig_measurable, hb.sig_bound, ?_⟩
  · intro n u hu
    let L : (Fin n → Fin d → Fin d → ℝ) →L[ℝ] (Fin n → Fin d × Fin d → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun p =>
        (ContinuousLinearMap.proj (φ := fun _ : Fin d => ℝ) p.2).comp
          ((ContinuousLinearMap.proj (φ := fun _ : Fin d => Fin d → ℝ) p.1).comp
            (ContinuousLinearMap.proj (φ := fun _ : Fin n => Fin d → Fin d → ℝ) i))
    have hg' := (hg.hasGaussianLaw_increments (t := u)).map L
    let inc (i : Fin n) (p : Fin d × Fin d) (ω : E → Ω) :=
      (B (u i.succ) ω - B (u i.castSucc) ω) p.1 p.2
    have hg'' : HasGaussianLaw (fun ω i p => inc i p ω) (Measure.pi fun _ : E => P) := hg'
    have hordered (i j : Fin n) (hij : i < j) (p q : Fin d × Fin d) :
        cov[inc i p, inc j q; Measure.pi fun _ : E => P] = 0 := by
      exact path_cov_increments hG he (hu i.castSucc_le_succ)
        (hu (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)) (hu j.castSucc_le_succ)
        (u j.succ).2 p.1 p.2 q.1 q.2
    have hi := hg''.iIndepFun_of_covariance_eval fun i j h p q => by
      rcases lt_or_gt_of_ne h with h | h
      · exact hordered i j h p q
      · rw [covariance_comm]
        exact hordered j i h q p
    exact hi.comp (fun _ f => Matrix.of fun i j => f (i, j))
      (fun _ => Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i, j))
  · intro t ht i j k l
    have h := path_cov_same (β := β) hG he (t := t) ht i j k l
    rw [covariance_eq_sub (pathDriver_entry_memLp hG 0 t es i j)
      (pathDriver_entry_memLp hG 0 t es k l), pathDriver_centred hG, zero_mul,
      sub_zero, min_self] at h
    change (∫ ω, pathDriver G len β 0 es t ω i j * pathDriver G len β 0 es t ω k l
      ∂(Measure.pi fun _ : E => P)) = _
    rw [intervalIntegral.integral_const, sub_zero]
    exact h

end MatrixChaos.Tree
