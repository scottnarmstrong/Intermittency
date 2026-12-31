module

public import SpontaneousStochasticity.Cellprob.CoefficientMeasurable
public import SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity
import all SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl

/-! # The cell defect as a continuous functional of its skew coefficient -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

/-- Continuous skew coefficients on the closure of a cell. -/
abbrev CellCompactSkew {d : ℕ} (Q : Homogenization.TriadicCube d) :=
  {u : C(closure (openCubeSet Q), Mat d) // ∀ x, matTranspose (u x) = -u x}

/-- The Lebesgue representative of a continuous skew coefficient on a cell. -/
@[expose] noncomputable def cellCompactSkewLp {d : ℕ} (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))] (u : CellCompactSkew Q) :
    CutoffSkewLp (openCubeSet Q) := by
  classical
  let f := cellLpFromCompact Q u.1
  refine ⟨f, ?_⟩
  let g (x : Vec d) : Mat d := if hx : x ∈ closure (openCubeSet Q) then u.1 ⟨x, hx⟩ else 0
  have he : f =ᵐ[volumeMeasureOn (openCubeSet Q)] g := by
    refine cellLpFromCompact_ae_eq_on Q u.1 g (fun x => ?_)
    simp only [g, dite_eq_left x.2]
  filter_upwards [he, ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx hU
  have hC : x ∈ closure (openCubeSet Q) := subset_closure hU
  rw [hx]
  simpa only [g, dite_eq_left hC] using u.2 ⟨x, hC⟩

/-- Use the full skew coefficient family on the Lebesgue class of the compact continuous
coefficient. -/
noncomputable def cellCompactCoeffFamily {d : ℕ} [NeZero d] (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (nu : {v : ℝ // 0 < v}) (u : CellCompactSkew Q) : TriadicCoeffFamily d :=
  cutoffLinfFullTriadicFamily Q nu (cellCompactSkewLp Q u)

/-- The compact coefficient family agrees with the given full field on
every descendant of the cell. -/
theorem cellCompactCoeffFamily_ae_eq_descendant {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (nu : {v : ℝ // 0 < v}) (u : CellCompactSkew Q)
    (k : Vec d → Mat d) (hk : ∀ x : closure (openCubeSet Q), u.1 x = k x.1)
    {R : Homogenization.TriadicCube d} (hR : openCubeSet R ⊆ openCubeSet Q) :
    ((cellCompactCoeffFamily Q nu u).coeffOn R).toCoeffField
      =ᵐ[volumeMeasureOn (openCubeSet R)] fun x => nu.1 • (1 : Mat d) + k x := by
  let v := cellCompactSkewLp Q u
  have he : v.1 =ᵐ[volumeMeasureOn (openCubeSet Q)] k :=
    cellLpFromCompact_ae_eq_on Q u.1 k hk
  have hfamily := cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR nu ‖v.1‖
    ⟨v.1, le_rfl, v.2⟩
  unfold cellCompactCoeffFamily cutoffLinfFullTriadicFamily
  refine hfamily.trans ?_
  exact (he.filter_mono (ae_mono (Measure.restrict_mono hR le_rfl))).mono
    (fun _ hx => congrArg (nu.1 • (1 : Mat d) + ·) hx)

/-- In the compact sup norm the homogenization error is continuous, keeping
viscosity and the comparator fixed. -/
theorem continuous_cellCompactDefect {d : ℕ} [NeZero d] (Q : Homogenization.TriadicCube d)
    [CompactSpace (closure (openCubeSet Q))]
    [IsFiniteMeasure (volumeMeasureOn (openCubeSet Q))]
    (nu : {v : ℝ // 0 < v}) (a₀ : Mat d) :
    Continuous (fun u : CellCompactSkew Q =>
      Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
        (cellCompactCoeffFamily Q nu u) a₀) := by
  have h : Continuous (cellCompactSkewLp Q) :=
    ((cellLpFromCompact Q).continuous.comp continuous_subtype_val).subtype_mk
      (fun u => (cellCompactSkewLp Q u).2)
  exact ((continuous_cutoffLinfFull_multiscale Q nu (by norm_num : (0 : ℝ) < 1 / 4)
    a₀ .infinity (.finite 2) (by trivial) (by norm_num [MultiscaleExponent.IsAdmissible])).2.2).comp h

/-- The diagonal error depends only on the family on the descendants of the
observation cube. -/
theorem cellprob_defect_eq_of_descendant_aeeq {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a b : TriadicCoeffFamily d) (a₀ : Mat d)
    (h : ∀ R, openCubeSet R ⊆ openCubeSet Q → CoeffOn.AEEq (a.coeffOn R) (b.coeffOn R)) :
    Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2) a a₀ =
      Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2) b a₀ := by
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  have he (n : ℕ) :
      maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) a a₀ =
        maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (n : ℤ)) b a₀ := by
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale Book.Ch02.finsetSupReal
    congr 1
    apply Set.image_congr
    intro R hR
    unfold Book.Ch02.normalizedBlockResponseMax Book.Ch02.normalizedBlockResponseValueSet
    simp only [doubledResponseJ_eq_ofAEEq (h R
      (openCubeSet_subset_of_mem_descendantsAtScale (sub_le_self _ (by positivity)) hR))]
  have hl := homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs a a₀
  have hr := homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q hs b a₀
  simp_rw [he] at hl
  have hsq := hl.trans hr.symm
  have hnonneg (f : TriadicCoeffFamily d) :
      0 ≤ Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2) f a₀ := by
    change 0 ≤ Real.rpow _ (1 / 2)
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_nonneg _
  simpa only [Real.sqrt_sq (hnonneg a), Real.sqrt_sq (hnonneg b)] using congrArg Real.sqrt hsq

end SpontaneousStochasticity.Cellprob
