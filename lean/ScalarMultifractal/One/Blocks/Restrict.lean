module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Measure.Assembly.Polar
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.DimMeasurable

/-! # The matrix measure restricted to a set of local dimension pairs (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:45-46`. For a matrix measure `A` with trace `τ` and a Borel set `S` of
pairs, `A^S = 1_{A_* ∩ {L(τ, ·) ∈ S}} A`, `A_* = □_{-2}`. Its values depend measurably on `A`, and
`L(tr A^S, ·) ∈ S` at `tr A^S`-almost every point. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling MatrixChaos QuenchedIntermittency
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The pair `L(p, x) = (dim_loc(p, x), Dim_loc(p, x))` of Step 0. -/
@[expose] noncomputable def localDims (p : Measure (Vec d)) (x : Vec d) : EReal × EReal :=
  (lowerLocalDim p x, upperLocalDim p x)

/-- The set `A_* ∩ {L(τ, ·) ∈ S}`, `τ = tr A`. -/
@[expose] def dimSet (S : Set (EReal × EReal)) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : Set (Vec d) :=
  cube 0 (-2) ∩ localDims (traceMeasure A hA) ⁻¹' S

/-- `A^S`, the restriction of `A` to `A_* ∩ {L(tr A, ·) ∈ S}`. -/
@[expose] noncomputable def dimRestrict (S : Set (EReal × EReal)) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : VectorMeasure (Vec d) (Mat d) :=
  A.restrict (dimSet S A hA)

variable {S : Set (EReal × EReal)}

section Family

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → VectorMeasure (Vec d) (Mat d)}
  (hA : ∀ ω E, MeasurableSet E → (A ω E).PosSemidef)

private theorem measurable_traceMeasure (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ A ω E) :
    Measurable fun ω ↦ traceMeasure (A ω) (hA ω) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  simp only [traceMeasure_apply (hA _) hE]
  exact (Finset.measurable_sum _ fun i _ ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (hm E hE))).ennreal_ofReal

private theorem measurableSet_prod_dimSet (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ A ω E)
    (hS : MeasurableSet S) : MeasurableSet {p : Ω × Vec d | p.2 ∈ dimSet S (A p.1) (hA p.1)} :=
  ((measurableSet_cube 0 (-2)).preimage measurable_snd).inter
    ((measurable_localDim (fun ω ↦ isFiniteMeasure_traceMeasure _ (hA ω)) (measurable_traceMeasure hA hm)) hS)

/-- The values of `A^S` depend measurably on `ω`, for any `σ`-algebra for which those of `A` do. -/
theorem measurable_dimRestrict (hm : ∀ E, MeasurableSet E → Measurable fun ω ↦ A ω E)
    (hS : MeasurableSet S) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable fun ω ↦ dimRestrict S (A ω) (hA ω) E := by
  let F (ω : Ω) : Set (Vec d) := E ∩ dimSet S (A ω) (hA ω)
  have hP := measurableSet_prod_dimSet hA hm hS
  have hF (ω : Ω) : MeasurableSet (F ω) := hE.inter (measurable_prodMk_left hP)
  have hq (ξ : Vec d) : Measurable fun ω ↦ vecDot ξ (matVecMul (A ω (F ω)) ξ) := by
    have h := measurable_measure_section (κ := fun ω ↦ slopeEnergyMeasure ξ (A ω))
      (fun _ ↦ inferInstance)
      (Measure.measurable_of_measurable_coe _ fun G hG ↦ by
        simp only [slopeEnergyMeasure_apply (hA _) ξ hG]
        refine Measurable.ennreal_ofReal ?_
        simp only [vecDot, matVecMul]
        exact Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hm G hG))).mul_const _)).const_mul _)
      ((hE.preimage measurable_snd).inter hP)
    convert h.ennreal_toReal using 1
    funext ω
    change _ = (slopeEnergyMeasure ξ (A ω) (F ω)).toReal
    rw [slopeEnergyMeasure_apply (hA ω) ξ (hF ω), ENNReal.toReal_ofReal]
    exact (hA ω _ (hF ω)).dotProduct_mulVec_nonneg ξ
  refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
  convert (((hq (Pi.single a 1 + Pi.single b 1)).sub (hq (Pi.single a 1))).sub
    (hq (Pi.single b 1))).div_const 2 using 1
  funext ω
  have hr : dimRestrict S (A ω) (hA ω) E = A ω (F ω) :=
    VectorMeasure.restrict_apply _ (measurable_prodMk_left hP) hE
  have hs : A ω (F ω) b a = A ω (F ω) a b := by
    simpa using (hA ω _ (hF ω)).1.apply a b
  have hB (i j : Fin d) : vecDot (Pi.single i 1) (matVecMul (A ω (F ω)) (Pi.single j 1)) =
      A ω (F ω) i j := by simp [vecDot, matVecMul, Pi.single_apply]
  have hadd (u v w : Vec d) : vecDot (u + v) w = vecDot u w + vecDot v w := add_dotProduct u v w
  have hadd' (u v w : Vec d) : vecDot w (u + v) = vecDot w u + vecDot w v := dotProduct_add w u v
  have hmv (u v : Vec d) : matVecMul (A ω (F ω)) (u + v) = matVecMul (A ω (F ω)) u +
      matVecMul (A ω (F ω)) v := Matrix.mulVec_add _ u v
  rw [hr, Pi.sub_apply, Pi.sub_apply, hmv, hadd, hadd', hadd', hB, hB, hB, hB, hs]
  ring

end Family

variable {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)

theorem measurableSet_dimSet (hS : MeasurableSet S) : MeasurableSet (dimSet S A hA) :=
  measurable_prodMk_left (x := ()) (measurableSet_prod_dimSet (Ω := Unit) (A := fun _ ↦ A)
    (fun _ ↦ hA) (fun _ _ ↦ measurable_const) hS)

theorem dimRestrict_apply (hS : MeasurableSet S) {E : Set (Vec d)} (hE : MeasurableSet E) :
    dimRestrict S A hA E = A (E ∩ dimSet S A hA) :=
  VectorMeasure.restrict_apply _ (measurableSet_dimSet hA hS) hE

theorem posSemidef_dimRestrict (hS : MeasurableSet S) (E : Set (Vec d)) (hE : MeasurableSet E) :
    (dimRestrict S A hA E).PosSemidef := by
  rw [dimRestrict_apply hA hS hE]
  exact hA _ (hE.inter (measurableSet_dimSet hA hS))

/-- `A^S` lives on `A_*`. -/
theorem dimRestrict_inter (hS : MeasurableSet S) {E F : Set (Vec d)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hF' : cube 0 (-2) ⊆ F) :
    dimRestrict S A hA E = dimRestrict S A hA (E ∩ F) := by
  have h : F ∩ dimSet S A hA = dimSet S A hA :=
    Set.inter_eq_self_of_subset_right (Set.inter_subset_left.trans hF')
  rw [dimRestrict_apply hA hS hE, dimRestrict_apply hA hS (hE.inter hF), Set.inter_assoc, h]

/-- `tr A^S` is the restriction of `τ = tr A` to `A_* ∩ {L(τ, ·) ∈ S}`. -/
theorem traceMeasure_dimRestrict (hS : MeasurableSet S) :
    traceMeasure (dimRestrict S A hA) (posSemidef_dimRestrict hA hS) =
      (traceMeasure A hA).restrict (dimSet S A hA) := by
  ext E hE
  rw [traceMeasure_apply _ hE, dimRestrict_apply hA hS hE, Measure.restrict_apply hE,
    traceMeasure_apply hA (hE.inter (measurableSet_dimSet hA hS))]

/-- `L(tr A^S, ·) ∈ S` at `tr A^S`-almost every point, by (e.one0.diff). -/
theorem ae_localDims_dimRestrict (hS : MeasurableSet S) :
    ∀ᵐ x ∂traceMeasure (dimRestrict S A hA) (posSemidef_dimRestrict hA hS),
      localDims (traceMeasure (dimRestrict S A hA) (posSemidef_dimRestrict hA hS)) x ∈ S := by
  rw [traceMeasure_dimRestrict hA hS]
  filter_upwards [Dimension.Measures.ae_localDim_eq_of_le
    (Measure.restrict_le_self (μ := traceMeasure A hA) (s := dimSet S A hA)),
    ae_restrict_mem (measurableSet_dimSet hA hS)] with x hx hx'
  rw [localDims, hx.1, hx.2]
  exact hx'.2

end ScalarMultifractal.One.Blocks
