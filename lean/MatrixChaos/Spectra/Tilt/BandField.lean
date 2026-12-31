module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Spectra.Brownian.Band
import Mathlib.Topology.Instances.Matrix
import MatrixChaos.Spectra.FlowSpace

/-! The space-time field of the bands after an integer time (`12-spectra.tex:86`): its law after
rescaling, its independence of the past, and spatial continuity. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The flow at integer times as a field on `ℝ^d`. -/
@[expose] noncomputable def flowField (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) (j : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  detOneFlow σS2 σΩ2 β E' j ω y

/-- The bands `Γ_{n,n+j}(e^{-n} y)` as a field on `ℝ^d`. -/
@[expose] noncomputable def bandField (hE' : IsSmoothContVersion hX β E') (n : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) (j : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  bandFlow σS2 σΩ2 β E' n (n + j) ω (Real.exp (-(n : ℝ)) • y) le_self_add
    (detOneFlow_det_ne_zero hE' n ω (Real.exp (-(n : ℝ)) • y))

theorem continuous_flowField (hE' : IsSmoothContVersion hX β E') (ω : Ω) :
    Continuous (flowField σS2 σΩ2 β E' ω) :=
  continuous_pi fun j => continuous_detOneFlow hE' j ω

theorem continuous_bandField (hE' : IsSmoothContVersion hX β E') (n : ℕ) (ω : Ω) :
    Continuous (bandField hE' n ω) := by
  refine continuous_pi fun j => ?_
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(n : ℝ)) • y :=
    continuous_const_smul _
  have h (t : ℝ≥0) : Continuous fun y => detOneFlow σS2 σΩ2 β E' t ω (Real.exp (-(n : ℝ)) • y) :=
    (continuous_detOneFlow hE' t ω).comp hc
  change Continuous fun y => detOneFlow σS2 σΩ2 β E' (n + j) ω (Real.exp (-(n : ℝ)) • y) *
    (detOneFlow σS2 σΩ2 β E' n ω (Real.exp (-(n : ℝ)) • y))⁻¹
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h _).matrix_mul (((h n).matrix_det.inv₀ fun y => detOneFlow_det_ne_zero hE' n ω _).smul
    (h n).matrix_adjugate)

theorem measurable_flowField (hE' : IsSmoothContVersion hX β E') :
    Measurable (flowField σS2 σΩ2 β E') :=
  Measurable.of_eval fun y => Measurable.of_eval fun j =>
    ((hE'.1.2.2.1 j).comp (measurable_id.prodMk measurable_const) :
      Measurable fun ω => E' j ω y).const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2))

theorem measurable_bandField (hE' : IsSmoothContVersion hX β E') (n : ℕ) :
    Measurable (bandField hE' n) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun j => measurable_bandFlow hE' n j _

/-- The field of the bands after time `n`, in rescaled coordinates, has the law of the flow. -/
theorem identDistrib_bandField (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') (n : ℕ) :
    IdentDistrib (bandField hE' n) (flowField σS2 σΩ2 β E') P P := by
  let V := EuclideanSpace ℝ (Fin d)
  let c (j : ℕ) := Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2)
  let Φ (z : ℝ≥0 × V → Matrix (Fin d) (Fin d) ℝ) (y : V) (j : ℕ) := c j • z (j, y)
  have hΦ : Measurable Φ := Measurable.of_eval fun y => Measurable.of_eval fun j =>
    (measurable_pi_apply ((j : ℝ≥0), y)).const_smul (c j)
  have hlaw := (Separable.identDistrib_sepChaos_restart_center hX hk₀ β n 0).comp hΦ
  have hb (y : V) : (fun ω => bandField hE' n ω y) =ᵐ[P] fun ω => Φ (fun p =>
      sepChaos (Separable.isSepNoise_restart hX n hk₀.1) β p.1
        (Real.exp ((n : ℝ≥0) : ℝ) • (0 + Real.exp (-((n : ℝ≥0) : ℝ)) • p.2)) ω) y := by
    filter_upwards [ae_all_iff.2 fun j : ℕ =>
      bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' n j (Real.exp (-(n : ℝ)) • y)] with ω hω
    funext j
    simp only [Φ, zero_add]
    exact hω j
  have hf (y : V) : (fun ω => flowField σS2 σΩ2 β E' ω y) =ᵐ[P]
      fun ω => Φ (fun p => sepChaos hX β p.1 p.2 ω) y := by
    filter_upwards [ae_all_iff.2 fun j : ℕ => hE'.1.2.2.2 j y] with ω hω
    funext j
    exact congrArg (c j • ·) (hω j)
  refine identDistrib_of_fdd (measurable_bandField hE' n).aemeasurable
    (measurable_flowField hE').aemeasurable fun s => ?_
  have hr := hlaw.comp (u := fun z (y : s) => z y)
    (Measurable.of_eval fun y : s => measurable_pi_apply y.1)
  have h₁ := (ae_all_iff.2 fun y : s => hb y).mono fun _ h => funext h
  have h₂ := (ae_all_iff.2 fun y : s => hf y).mono fun _ h => funext h
  exact ((IdentDistrib.of_ae_eq hr.aemeasurable_fst (Filter.EventuallyEq.symm h₁)).symm.trans
    hr).trans (IdentDistrib.of_ae_eq hr.aemeasurable_snd (Filter.EventuallyEq.symm h₂))

/-- The field of the bands after time `n` is independent of the past. -/
theorem indep_bandField_past (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (n : ℕ) :
    Indep (MeasurableSpace.comap (bandField hE' n) inferInstance)
      (augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n) P := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let F (ω : Ω) (p : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
    sepChaos (Separable.isSepNoise_restart hX n hk₀.1) β p.1 (Real.exp ((n : ℝ≥0) : ℝ) • p.2) ω
  have hFm : Measurable F := Measurable.of_eval fun p => (sepChaos _ β p.1 _).measurable
  refine indep_of_indep_of_le_left (Indep.sup_nullSets
    (Separable.indep_sepChaos_restart_past hX hk₀ hk₀1 β n).symm).symm ?_
  refine Measurable.comap_le ?_
  refine @Measurable.of_eval _ _ _ (_) _ _ fun y => @Measurable.of_eval _ _ _ (_) _ _ fun j => ?_
  have hF : Measurable[MeasurableSpace.comap F inferInstance] F := Measurable.of_comap_le le_rfl
  exact measurable_sup_nullSets_of_ae_eq hFm.comap_le (measurable_bandFlow hE' n j _)
    (((measurable_pi_apply ((j : ℝ≥0), Real.exp (-(n : ℝ)) • y)).comp hF).const_smul
      (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (j : ℝ≥0) / 2)))
    (bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' n j _)

end MatrixChaos.Spectra
