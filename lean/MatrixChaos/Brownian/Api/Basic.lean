module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Common.Law.NullSets
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-! # Restart and finite-dimensional laws of matrix Brownian motion

The restart used in sections/06-pf-brownian.tex:21 follows from independent increments.
The Gaussian law is determined by the entrywise covariance at pairs of times.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem brownian_measurableSub₂ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

/-- The Brownian motion restarted at time `t` has the same covariance parameters. -/
theorem IsSlBrownian.shift (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0) :
    IsSlBrownian P (fun s ω => G (t + s) ω - G t ω) σS2 σΩ2 := by
  have := brownian_measurableSub₂ (d := d)
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  refine ⟨fun s => (hG.measurable (t + s)).fun_sub (hG.measurable t),
    fun ω => ((hG.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const,
    .of_forall fun ω => by rw [add_zero, sub_self],
    fun s ω => by rw [trace_sub, hG.traceless, hG.traceless, sub_self], hg.shift t, ?_, ?_⟩
  · intro n u hu
    simpa only [sub_sub_sub_cancel_right] using
      hG.indepIncrements n (fun i => t + u i) (fun _ _ hij => add_le_add_right (hu hij) t)
  · intro s
    let driver := hG.isEulerDriver 1 (t + s)
    have hts : t ≤ t + s := le_self_add
    refine ⟨fun i j => ⟨?_, ?_⟩, ?_⟩
    · simpa only [one_smul] using driver.memLp_increment hts le_rfl i j (p := 2) ENNReal.ofNat_ne_top
    · simpa only [one_smul] using driver.integral_increment hts le_rfl i j
    · funext i j k l
      have h := driver.integral_increment_mul hts le_rfl i j k l
      simpa only [one_smul, one_pow, one_mul, NNReal.coe_add, covTensor,
        intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] using h

/-- All future increments of `G` after `t` are independent of its null-augmented past. -/
theorem IsSlBrownian.indep_shift (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0) :
    Indep (⨆ s, MeasurableSpace.comap (fun ω => G (t + s) ω - G t ω) inferInstance)
      (augmentedFiltration P G hG.measurable t) P := by
  have := brownian_measurableSub₂ (d := d)
  have := hG.gaussian.isProbabilityMeasure
  have hm (s : ℝ≥0) : Measurable (fun ω => G (t + s) ω - G t ω) :=
    (hG.measurable _).fun_sub (hG.measurable _)
  let future (b : ℝ≥0) : MeasurableSpace Ω :=
    ⨆ s ≤ b, MeasurableSpace.comap (fun ω => G (t + s) ω - G t ω) inferInstance
  have hall : (⨆ b, future b) = ⨆ s, MeasurableSpace.comap
      (fun ω => G (t + s) ω - G t ω) inferInstance := by
    refine le_antisymm (iSup_le fun b => iSup₂_le fun s _ => le_iSup (fun u : ℝ≥0 => MeasurableSpace.comap (fun ω => G (t + u) ω - G t ω) inferInstance) s) ?_
    exact iSup_le fun s => le_iSup_of_le s (le_iSup₂_of_le s le_rfl le_rfl)
  rw [← hall]
  refine indep_iSup_of_monotone ?_ (fun b => iSup₂_le fun s _ => (hm s).comap_le)
    ((augmentedFiltration P G hG.measurable).le t)
    (fun _ _ hab => iSup₂_le fun s hs => le_iSup₂_of_le s (hs.trans hab) le_rfl)
  intro b
  let driver := hG.isEulerDriver 1 (t + b)
  have ht : t ≤ t + b := le_self_add
  have hind : IndepFun (fun ω (v : Set.Icc t (t + b)) => G v ω - G t ω)
      (fun ω (u : Set.Iic t) => G u ω) P := by
    have h := (driver.indepFun_past_future ht).symm
    simp only [one_smul] at h
    refine h.congr .rfl ?_
    filter_upwards [hG.zero] with ω hω
    simp only [hω, sub_zero]
  rw [IndepFun_iff_Indep] at hind
  have hf : future b ≤ MeasurableSpace.comap
      (fun ω (v : Set.Icc t (t + b)) => G v ω - G t ω) inferInstance := by
    rw [MeasurableSpace.comap_process_pi]
    exact iSup₂_le fun s hs => le_iSup_of_le ⟨t + s, le_self_add, add_le_add_right hs t⟩ le_rfl
  have hp : (⨆ s ≤ t, MeasurableSpace.comap (G s) inferInstance) ≤ MeasurableSpace.comap (fun ω (u : Set.Iic t) => G u ω) inferInstance := by
    rw [MeasurableSpace.comap_process_pi]
    exact iSup₂_le fun s hs => le_iSup_of_le ⟨s, hs⟩ le_rfl
  exact Indep.sup_nullSets (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hf) hp)

/-- The cross moment at times `s,t` equals the common covariance tensor times `min s t`. -/
theorem IsSlBrownian.integral_mul_apply (hG : IsSlBrownian P G σS2 σΩ2)
    (s t : ℝ≥0) (i j k l : Fin d) :
    ∫ ω, G s ω i j * G t ω k l ∂P = (min s t : ℝ≥0) * isoTensor d σS2 σΩ2 i j k l := by
  have ordered (s t : ℝ≥0) (hst : s ≤ t) (i j k l : Fin d) :
      ∫ ω, G s ω i j * G t ω k l ∂P = (s : ℝ) * isoTensor d σS2 σΩ2 i j k l := by
    have hS := ((hG.cov s).1 i j).1
    have hS' := ((hG.cov s).1 k l).1
    have hT := ((hG.cov t).1 k l).1
    have hI : MemLp (fun ω => (G t ω - G s ω) k l) 2 P := hT.sub hS'
    have h := hG.indepIncrements.indepFun_eval_sub (r := 0) zero_le hst hG.zero
    have h := h.comp (φ := fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
      (ψ := fun M : Matrix (Fin d) (Fin d) ℝ => M k l)
      (show Measurable (fun M : Fin d → Fin d → ℝ => M i j) from
        (measurable_pi_apply j).comp (measurable_pi_apply i))
      (show Measurable (fun M : Fin d → Fin d → ℝ => M k l) from
        (measurable_pi_apply l).comp (measurable_pi_apply k))
    have cross := h.integral_fun_mul_eq_mul_integral hS.aestronglyMeasurable hI.aestronglyMeasurable
    simp only [Function.comp_apply, Pi.sub_apply, ((hG.cov s).1 i j).2, zero_mul] at cross
    calc
      _ = ∫ ω, (G s ω i j * G s ω k l + G s ω i j * (G t ω - G s ω) k l) ∂P := by
        congr 1
        funext ω
        rw [Matrix.sub_apply]
        ring
      _ = _ := by
        have hSS : Integrable (fun ω => G s ω i j * G s ω k l) P := hS.integrable_mul hS'
        have hSI : Integrable (fun ω => G s ω i j * (G t ω - G s ω) k l) P := hS.integrable_mul hI
        rw [integral_add hSS hSI, cross, add_zero]
        exact congrFun (congrFun (congrFun (congrFun (hG.cov s).2 i) j) k) l
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]
    exact ordered s t hst i j k l
  · rw [min_eq_right hts]
    have hsym : (t : ℝ) * isoTensor d σS2 σΩ2 k l i j =
        (t : ℝ) * isoTensor d σS2 σΩ2 i j k l := by
      calc
        _ = ∫ ω, G t ω k l * G t ω i j ∂P := (ordered t t le_rfl k l i j).symm
        _ = ∫ ω, G t ω i j * G t ω k l ∂P := integral_congr_ae (.of_forall fun _ => mul_comm _ _)
        _ = _ := ordered t t le_rfl i j k l
    rw [← hsym, ← ordered t s hts k l i j]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

private theorem brownian_gaussian_fdd (hG : IsSlBrownian P G σS2 σΩ2)
    {n : ℕ} (t : Fin n → ℝ≥0) : HasGaussianLaw (fun ω i => G (t i) ω) P := by
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  let I : Finset (Fin n) := Finset.univ
  let L : (I → Fin d → Fin d → ℝ) →L[ℝ]
      (Fin n → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i, Finset.mem_univ _⟩
  exact ((hg.comp_right t).hasGaussianLaw Finset.univ).map L

/-- The finite-dimensional laws are determined by the two covariance parameters. -/
theorem IsSlBrownian.identDistrib_fdd (hG : IsSlBrownian P G σS2 σΩ2)
    (hG' : IsSlBrownian P' G' σS2 σΩ2) {n : ℕ} (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => G (t i) ω) (fun ω i => G' (t i) ω) P P' := by
  have := hG.gaussian.isProbabilityMeasure
  have := hG'.gaussian.isProbabilityMeasure
  exact Gaussian.identDistrib_pi_of_cov (brownian_gaussian_fdd hG t) (brownian_gaussian_fdd hG' t)
    (fun a i j => ((hG.cov (t a)).1 i j).2) (fun a i j => ((hG'.cov (t a)).1 i j).2)
    (fun a b i j k l => (hG.integral_mul_apply (t a) (t b) i j k l).trans
      (hG'.integral_mul_apply (t a) (t b) i j k l).symm)

end MatrixChaos
