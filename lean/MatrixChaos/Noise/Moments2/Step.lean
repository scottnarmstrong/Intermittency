module

public import MatrixChaos.Noise.Moments.Step
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Separable.Var.SpatialL2

/-! Conditional Schur bounds for coefficients with separately adapted sections. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Jointly measurable coefficients adapted at each spatial point suffice for the
conditional Schur bound when the filtration contains the ambient null sets. -/
theorem condMoments_noiseSchur_of_sections (hd : 1 ≤ d)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict A)]
    {W : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hW : Measurable (Function.uncurry W))
    (hG : IsGaussianProcess (fun x ω => W ω x) P) (hW0 : ∀ x, ∫ ω, W ω x ∂P = 0)
    {c : ℝ} (hc : 0 ≤ c)
    (hcov : ∀ x y, |∫ ω, W ω x * W ω y ∂P| ≤ c * (kernelK k₀ t x y - kernelK k₀ s x y))
    {a : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hLp : MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a z.1 z.2 * W z.1 z.2)
      (ENNReal.ofReal p) (P.prod (volume.restrict A)))
    (ha2 : ∀ᵐ ω ∂P, IntegrableOn (fun x => a ω x ^ 2) A)
    (hfreeze : ∀ᵐ ω ∂P, MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a ω z.2 * W z.1 z.2)
      2 (P.prod (volume.restrict A)))
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ)
    (hnull : MeasurableSpace.generateFrom {D | MeasurableSet[mΩ] D ∧ P D = 0} ≤ ℱ)
    (hind : Indep (MeasurableSpace.comap W inferInstance) ℱ P)
    (ha : Measurable[mΩ.prod inferInstance] (Function.uncurry a)) (hasec : ∀ x, Measurable[ℱ] (fun ω => a ω x)) :
    let ξ (ω : Ω) := ∫ x in A, a ω x * W ω x
    let V (ω : Ω) := c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
      ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s) * ∫ x in A, a ω x ^ 2
    MemLp ξ (ENNReal.ofReal p) P ∧ StronglyMeasurable[ℱ] V ∧ (∀ ω, 0 ≤ V ω) ∧
      P[ξ | ℱ] =ᵐ[P] 0 ∧ P[fun ω => ξ ω ^ 2 | ℱ] ≤ᵐ[P] V ∧
      P[fun ω => |ξ ω| ^ p | ℱ] ≤ᵐ[P]
        fun ω => (∫ x, |x| ^ p ∂gaussianReal 0 1) * V ω ^ (p / 2) := by
  let : MeasurableSpace Ω := mΩ
  let S := EuclideanSpace ℝ (Fin d)
  let μ : Measure S := volume.restrict A
  obtain ⟨b, hb, hba⟩ := exists_measurable_prod_ae_eq (P := P) hℱ μ ha hasec
  have hb' : Measurable (Function.uncurry b) :=
    hb.mono (sup_le_sup (MeasurableSpace.comap_mono hℱ) le_rfl) le_rfl
  have hprod : (fun z : Ω × S => b z.1 z.2 * W z.1 z.2) =ᵐ[P.prod μ]
      fun z => a z.1 z.2 * W z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hb'.mul hW) (ha.mul hW))).2
      (hba.mono fun ω hω => hω.mono fun x hx => congrArg (· * W ω x) hx)
  have hb2 : ∀ᵐ ω ∂P, IntegrableOn (fun x => b ω x ^ 2) A := by
    filter_upwards [hba, ha2] with ω he hi
    exact hi.congr (he.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx.symm)
  have hf : ∀ᵐ ω ∂P, MemLp (fun z : Ω × S => b ω z.2 * W z.1 z.2) 2 (P.prod μ) := by
    filter_upwards [hba, hfreeze] with ω he hi
    exact hi.ae_eq ((Measure.quasiMeasurePreserving_snd.ae he).mono fun z hz =>
      congrArg (· * W z.1 z.2) hz.symm)
  obtain ⟨hLp', hVm, -, h0, h2, hq⟩ :=
    condMoments_noiseSchur hd hk hst hA hW hG hW0 hc hcov hp (hLp.ae_eq hprod.symm)
      hb2 hf hℱ hind hb
  let C := c * (volume (Metric.ball (0 : S) 1)).toReal *
      ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s)
  let V (ω : Ω) := C * ∫ x, a ω x ^ 2 ∂μ
  let V' (ω : Ω) := C * ∫ x, b ω x ^ 2 ∂μ
  let ξ (ω : Ω) := ∫ x, a ω x * W ω x ∂μ
  let ξ' (ω : Ω) := ∫ x, b ω x * W ω x ∂μ
  have hV : V' =ᵐ[P] V := hba.mono fun ω he =>
    congrArg (C * ·) (integral_congr_ae (he.mono fun _ hx => congrArg (· ^ (2 : ℕ)) hx))
  have hξ : ξ' =ᵐ[P] ξ := hba.mono fun ω he =>
    integral_congr_ae (he.mono fun x hx => congrArg (· * W ω x) hx)
  have hVm' : StronglyMeasurable[ℱ] V := by
    have H := measurable_sup_nullSets_of_ae_eq hℱ
      ((ha.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := μ).measurable.const_mul C)
      (show StronglyMeasurable[ℱ] V' from hVm).measurable hV.symm
    rw [sup_eq_left.mpr hnull] at H
    exact H.stronglyMeasurable
  refine ⟨hLp'.ae_eq hξ, hVm', fun ω => mul_nonneg ?_ (integral_nonneg fun _ => sq_nonneg _),
    (condExp_congr_ae hξ.symm).trans h0, ?_, ?_⟩
  · have H : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.2 hst)
    positivity
  · exact (condExp_congr_ae (hξ.symm.mono fun _ he => congrArg (· ^ (2 : ℕ)) he)).le.trans
      (h2.trans hV.le)
  · refine (condExp_congr_ae (hξ.symm.mono fun _ he => congrArg (fun r : ℝ => |r| ^ p) he)).le.trans ?_
    exact hq.trans (hV.mono fun ω he =>
      (congrArg (fun r : ℝ => (∫ x, |x| ^ p ∂gaussianReal 0 1) * r ^ (p / 2)) he).le)

end MatrixChaos.Noise
