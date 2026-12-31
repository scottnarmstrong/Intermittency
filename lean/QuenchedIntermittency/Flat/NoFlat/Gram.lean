module

public import QuenchedIntermittency.Flat.Analytic.Step1.Data
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The oscillation determinant as a polynomial of square-integrable profiles -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

private def qinoflat_one (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)] :
    Lp ℝ 2 (volume.restrict Q) :=
  (memLp_const (μ := volume.restrict Q) (p := 2) (1 : ℝ)).toLp (fun _ ↦ 1)

private theorem qinoflat_one_ae (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)] :
    (qinoflat_one Q : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict Q] fun _ ↦ 1 :=
  MemLp.coeFn_toLp _

private def qinoflat_center (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)] :
    Lp ℝ 2 (volume.restrict Q) →L[ℝ] Lp ℝ 2 (volume.restrict Q) :=
  ContinuousLinearMap.id ℝ _ -
    ((volume Q).toReal⁻¹ • innerSL ℝ (qinoflat_one Q)).smulRight (qinoflat_one Q)

private theorem qinoflat_center_ae (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    (v : Lp ℝ 2 (volume.restrict Q)) {f : (Fin d → ℝ) → ℝ}
    (hv : (v : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict Q] f) :
    (qinoflat_center Q v : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ f x - ⨍ y in Q, f y := by
  have hmean : ⟪qinoflat_one Q, v⟫_ℝ = ∫ y in Q, f y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [qinoflat_one_ae Q, hv] with y hy hy'
    simp [hy, hy']
  change (↑(v - ((volume Q).toReal⁻¹ * ⟪qinoflat_one Q, v⟫_ℝ) • qinoflat_one Q) :
    (Fin d → ℝ) → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub v (((volume Q).toReal⁻¹ * ⟪qinoflat_one Q, v⟫_ℝ) • qinoflat_one Q),
    Lp.coeFn_smul ((volume Q).toReal⁻¹ * ⟪qinoflat_one Q, v⟫_ℝ) (qinoflat_one Q),
    qinoflat_one_ae Q, hv] with x hx hs h1 hf
  rw [hx, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one, hf, hmean,
    average_eq, measureReal_restrict_apply_univ, Measure.real, smul_eq_mul]

public section

/-- The determinant of the centred Gram matrix, evaluated using L²(Q) profiles. -/
def qinoflat_det (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    (u : Fin d → Lp ℝ 2 (volume.restrict Q)) : ℝ :=
  (Matrix.of fun a b ↦ (volume Q).toReal⁻¹ *
    ⟪qinoflat_center Q (u a), qinoflat_center Q (u b)⟫_ℝ).det

theorem qinoflat_det_eq (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    (u : Fin d → Lp ℝ 2 (volume.restrict Q)) (U : Fin d → (Fin d → ℝ) → ℝ)
    (hu : ∀ i, (u i : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict Q] U i) :
    qinoflat_det Q u = (qigramMatrix Q U).det := by
  unfold qinoflat_det
  congr 1
  ext a b
  simp only [Matrix.of_apply, qigramMatrix, average_eq, smul_eq_mul, Measure.real,
    Measure.restrict_apply_univ]
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [qinoflat_center_ae Q (u a) (hu a), qinoflat_center_ae Q (u b) (hu b)] with x ha hb
  simp [ha, hb, qigramOsc, mul_comm]

private theorem qinoflat_entry_analytic (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    (a b : Fin d) (u : Fin d → Lp ℝ 2 (volume.restrict Q)) :
    AnalyticAt ℝ (fun v ↦ (volume Q).toReal⁻¹ *
      ⟪qinoflat_center Q (v a), qinoflat_center Q (v b)⟫_ℝ) u := by
  let L := Lp ℝ 2 (volume.restrict Q)
  have hc (j : Fin d) : AnalyticAt ℝ (fun v : Fin d → L ↦ qinoflat_center Q (v j)) u := by
    let P : (Fin d → L) →L[ℝ] L := ContinuousLinearMap.proj j
    let T : (Fin d → L) →L[ℝ] L := (qinoflat_center Q).comp P
    change AnalyticAt ℝ (⇑T) u
    exact T.analyticAt u
  have hi : AnalyticAt ℝ (fun p : L × L ↦ ⟪p.1, p.2⟫_ℝ)
      (qinoflat_center Q (u a), qinoflat_center Q (u b)) :=
    (innerSL ℝ (E := L)).analyticAt_bilinear _
  exact analyticAt_const.mul (hi.comp₂ (hc a) (hc b))

theorem qinoflat_det_analytic (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)] :
    AnalyticOnNhd ℝ (qinoflat_det Q) univ := by
  intro u _
  unfold qinoflat_det
  simp only [Matrix.det_apply', Matrix.of_apply]
  let term (σ : Equiv.Perm (Fin d)) (v : Fin d → Lp ℝ 2 (volume.restrict Q)) : ℝ :=
    (Equiv.Perm.sign σ : ℝ) *
      ∏ i, (volume Q).toReal⁻¹ * ⟪qinoflat_center Q (v (σ i)), qinoflat_center Q (v i)⟫_ℝ
  change AnalyticAt ℝ (fun v ↦ ∑ σ, term σ v) u
  exact Finset.analyticAt_fun_sum (f := term) Finset.univ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ qinoflat_entry_analytic Q (σ i) i u)

/-- The L²(Q) class of a little Hölder profile extended by clamping to the closed unit cube. -/
def qinoflat_profile (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)] :
    qiLittleHolder d →L[ℝ] Lp ℝ 2 (volume.restrict Q) :=
  (BoundedContinuousFunction.toLp 2 (volume.restrict Q) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨_, qiflatS1_continuous_clamp⟩).comp
      (qiholder_toBCF.comp (qiholder_little d).subtypeL))

theorem qinoflat_profile_ae (Q : Set (Fin d → ℝ)) [IsFiniteMeasure (volume.restrict Q)]
    (u : qiLittleHolder d) :
    (qinoflat_profile Q u : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict Q] fun x ↦ u (qiflatS1_clamp x) :=
  BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict Q) ℝ _

end

end QuenchedIntermittency.Flat
