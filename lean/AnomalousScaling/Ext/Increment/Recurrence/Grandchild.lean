module

public import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.Bounded
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Stationarity of the grandchild observations

Proposition 14.18 Step 3 uses the same expected average for every pair, both
for the scalar moment and for the matrix tested against the mean slope.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {n L' L m : ℤ} {r : ℝ} {e' : Vec d}
variable {hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)}
variable {he' : Book.Ch02.vecNorm e' = 1}

/-- The grandchild increment indexed by a pair and one of its fine cells. -/
@[expose] noncomputable def incrementGrand (M : ABKModel d) (hl : n + 2 ≤ L')
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he' : Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d) : Vec d :=
  haveI := neZero_of_model M
  incrementVector M.nu_pos n L' hl i.1.2 y.1 y.2 ϑ r hr e' he' ω

/-- The expected cell average of a measurable test of the grandchild vector
equals its centered analogue, independently of the pair. -/
theorem incrementGrand_expected_cellAvg (hd : 2 ≤ d) (M : ABKModel d)
    (hR : IsRotationInvariant M) (hl : n + 2 ≤ L')
    (i : pairIndex d n L' L m) (ϑ : cube (0 : Vec d) 0)
    {F : Vec d → ℝ} (hF : Measurable F) :
    let _ := neZero_of_model M
    cellAvg _ (fun y : pairCells d n L' i.1 ↦
      ∫ ω, F (incrementGrand M hl i y ϑ hr he' ω) ∂M.P.toMeasure) =
      cellAvg _ (fun y : cellIndex d n (L' - 2) ↦
        ∫ ω, F (incrementVector M.nu_pos n L' hl 0 y (by simpa only [sub_zero] using y.2)
          ϑ r hr e' he' ω) ∂M.P.toMeasure) := by
  classical
  let : NeZero d := neZero_of_model M
  let s := cellIndex d n (L' - 2)
  let t := pairCells d n L' i.1
  let E : t ≃ s := Proof.pairCellOffsetEquiv i.1
  let X (ω : ℤ → ShellField d) (y : s) :=
    incrementVector M.nu_pos n L' hl i.1.2 (i.1.2 + y.1) (by simp) ϑ r hr e' he' ω
  let Y (ω : ℤ → ShellField d) (y : s) :=
    incrementVector M.nu_pos n L' hl 0 y (by simp) ϑ r hr e' he' ω
  obtain ⟨hX, hY, hXY⟩ :
    AEMeasurable X M.P.toMeasure ∧ AEMeasurable Y M.P.toMeasure ∧
      Measure.map X M.P.toMeasure = Measure.map Y M.P.toMeasure :=
    increment_family_stationary hd M hR hl i.1.2 ϑ hr he'
  have htest (y : s) :
      (∫ ω, F (X ω y) ∂M.P.toMeasure) = ∫ ω, F (Y ω y) ∂M.P.toMeasure := by
    let f (z : s → Vec d) := F (z y)
    have hf : Measurable f := hF.comp (measurable_pi_apply y)
    change (∫ ω, f (X ω) ∂M.P.toMeasure) = ∫ ω, f (Y ω) ∂M.P.toMeasure
    rw [← integral_map hX hf.aestronglyMeasurable, hXY, integral_map hY hf.aestronglyMeasurable]
  have hx (y : t) (ω : ℤ → ShellField d) :
      incrementGrand M hl i y ϑ hr he' ω = X ω (E y) := by
    have hh := E.symm_apply_apply y
    change incrementGrand M hl i y ϑ hr he' ω = incrementGrand M hl i (E.symm (E y)) ϑ hr he' ω
    rw [hh]
  let : Fintype s := (finite_cellIndex d n (L' - 2)).fintype
  let : Fintype t := @Fintype.ofFinite t (Proof.finite_pairCells i.1)
  change cellAvg t (fun y ↦ ∫ ω, F (incrementGrand M hl i y ϑ hr he' ω) ∂M.P.toMeasure) =
    cellAvg s (fun y ↦ ∫ ω, F (Y ω y) ∂M.P.toMeasure)
  simp_rw [hx, htest]
  rw [cellAvg, cellAvg, Nat.card_congr E, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact congrArg (· / (Nat.card s : ℝ))
    (Equiv.sum_comp E fun y ↦ ∫ ω, F (Y ω y) ∂M.P.toMeasure)

/-- Each increment has a finite moment at every nonnegative order. -/
theorem incrementGrand_integrable (hd : 2 ≤ d) (M : ABKModel d)
    (hl : n + 2 ≤ L') (i : pairIndex d n L' L m) (ϑ : cube (0 : Vec d) 0)
    {p : ℝ} (hp : 0 ≤ p) (y : pairCells d n L' i.1) :
    Integrable (fun ω ↦ Book.Ch02.vecNorm (incrementGrand M hl i y ϑ hr he' ω) ^ p)
      M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let g (ω : ℤ → ShellField d) := Book.Ch02.vecNorm (incrementGrand M hl i y ϑ hr he' ω) ^ p
  have hF : Measurable (fun v : Vec d ↦ Book.Ch02.vecNorm v ^ p) :=
    (Fresh.Vector.continuous_euclideanVecNorm.rpow_const (fun _ ↦ Or.inr hp)).measurable
  have hm : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] g :=
    hF.comp (incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M hl i.1.2 y.1 y.2 ϑ)
  have hmeas : AEMeasurable g M.P.toMeasure :=
    NullMeasurable.aemeasurable (hm.mono (Root.sigmaLE_le_completedSigma M L' _) le_rfl)
  refine (integrable_const ((1 + 2 * Real.sqrt d * (3 : ℝ) ^ L' / r) ^ p)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)]
  exact Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _)
    (incrementVector_norm_le hd M.nu_pos hl i.1.2 y.1 y.2 ϑ hr he' ω) hp

/-- The mean over the cells of the moments of the grandchild vectors is `𝒟(L')`. -/
theorem incrementGrand_cellAvg_mean (hd : 2 ≤ d) (M : ABKModel d)
    (hR : IsRotationInvariant M) (hl : n + 2 ≤ L')
    (i : pairIndex d n L' L m) (ϑ : cube (0 : Vec d) 0) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ω, cellAvg _ (fun y : pairCells d n L' i.1 ↦
      Book.Ch02.vecNorm (incrementGrand M hl i y ϑ hr he' ω) ^ p) ∂M.P.toMeasure) =
      (incrementCellStructure M n r hr ϑ e' he' p hp ⟨L', hl⟩).toReal := by
  classical
  let : NeZero d := neZero_of_model M
  let t := pairCells d n L' i.1
  let s := cellIndex d n (L' - 2)
  let E : t ≃ s := Proof.pairCellOffsetEquiv i.1
  let : Finite t := Proof.finite_pairCells i.1
  let : Fintype t := Fintype.ofFinite t
  let : Fintype s := (finite_cellIndex d n (L' - 2)).fintype
  let f (y : t) (ω : ℤ → ShellField d) :=
    Book.Ch02.vecNorm (incrementGrand M hl i y ϑ hr he' ω) ^ p
  have hint (y : t) : Integrable (f y) M.P.toMeasure :=
    incrementGrand_integrable (hr := hr) (he' := he') hd M hl i ϑ (zero_le_two.trans hp) y
  have hD := incrementCellStructure_lt_top hd M n hr ϑ he' hp ⟨L', hl⟩
  have hm := (increment_shifted_moments hd M hR hl i.1.2 ϑ hp hD).2
  have heq : cellAvg t (fun y ↦ ∫ ω, f y ω ∂M.P.toMeasure) =
      cellAvg s (fun y ↦ ∫ ω, f (E.symm y) ω ∂M.P.toMeasure) := by
    rw [cellAvg, cellAvg, Nat.card_congr E, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact congrArg (· / (Nat.card s : ℝ))
      (Equiv.sum_comp E.symm fun y ↦ ∫ ω, f y ω ∂M.P.toMeasure).symm
  change (∫ ω, cellAvg t (fun y ↦ f y ω) ∂M.P.toMeasure) = _
  rw [Proof.recurrence_integral_cellAvg hint, heq]
  exact hm

/-- The normalized grandchild moment is a nonnegative local random variable of mean one. -/
theorem incrementGrand_normalized_mean (hd : 2 ≤ d) (M : ABKModel d)
    (hR : IsRotationInvariant M) (hl : n + 2 ≤ L')
    (i : pairIndex d n L' L m) (ϑ : cube (0 : Vec d) 0) {p : ℝ} (hp : 2 ≤ p)
    (hD : 0 < incrementCellStructure M n r hr ϑ e' he' p hp ⟨L', hl⟩) :
    let D := (incrementCellStructure M n r hr ϑ e' he' p hp ⟨L', hl⟩).toReal
    let w (ω : ℤ → ShellField d) := D⁻¹ * cellAvg _ (fun y : pairCells d n L' i.1 ↦
      Book.Ch02.vecNorm (incrementGrand M hl i y ϑ hr he' ω) ^ p)
    (∀ ω, 0 ≤ w ω) ∧ Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] w ∧
      Integrable w M.P.toMeasure ∧ (∫ ω, w ω ∂M.P.toMeasure) = 1 := by
  classical
  let : NeZero d := neZero_of_model M
  let D := incrementCellStructure M n r hr ϑ e' he' p hp ⟨L', hl⟩
  let t := pairCells d n L' i.1
  let : Finite t := Proof.finite_pairCells i.1
  let : Fintype t := Fintype.ofFinite t
  let F (v : Vec d) := Book.Ch02.vecNorm v ^ p
  let g (ω : ℤ → ShellField d) (y : t) := F (incrementGrand M hl i y ϑ hr he' ω)
  have hp₀ := zero_le_two.trans hp
  have hF : Measurable F :=
    (Fresh.Vector.continuous_euclideanVecNorm.rpow_const (fun _ ↦ Or.inr hp₀)).measurable
  have hm (y : t) : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
      (fun ω ↦ g ω y) :=
    hF.comp (incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M hl i.1.2 y.1 y.2 ϑ)
  have hFin : D < ⊤ := incrementCellStructure_lt_top hd M n hr ϑ he' hp ⟨L', hl⟩
  have hpos : 0 < D.toReal := ENNReal.toReal_pos hD.ne' hFin.ne
  have hG (ω : ℤ → ShellField d) (y : t) : 0 ≤ g ω y :=
    Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hint (y : t) : Integrable (fun ω ↦ g ω y) M.P.toMeasure :=
    incrementGrand_integrable (hr := hr) (he' := he') hd M hl i ϑ hp₀ y
  change (∀ ω, 0 ≤ D.toReal⁻¹ * cellAvg t (g ω)) ∧
    Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
      (fun ω ↦ D.toReal⁻¹ * cellAvg t (g ω)) ∧
    Integrable (fun ω ↦ D.toReal⁻¹ * cellAvg t (g ω)) M.P.toMeasure ∧
    (∫ ω, D.toReal⁻¹ * cellAvg t (g ω) ∂M.P.toMeasure) = 1
  refine ⟨fun ω ↦ mul_nonneg (inv_nonneg.2 hpos.le)
    (div_nonneg (finsum_nonneg (hG ω)) (Nat.cast_nonneg _)), ?_,
    (Proof.recurrence_integrable_cellAvg hint).const_mul _, ?_⟩
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt n i.1.2) L')
    apply Measurable.const_mul _ _
    simpa only [cellAvg, finsum_eq_sum_of_fintype] using
      (Finset.univ.measurable_fun_sum fun y _ ↦ hm y).div_const (Nat.card t : ℝ)
  rw [integral_const_mul]
  have hmean : (∫ ω, cellAvg t (g ω) ∂M.P.toMeasure) = D.toReal :=
    incrementGrand_cellAvg_mean (hr := hr) (he' := he') hd M hR hl i ϑ hp
  rw [hmean, inv_mul_cancel₀ hpos.ne']

end AnomalousScaling
