module

public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
import IntermittentField.Common.DesignTuple
import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Lower integrals against `designLaw` and `designPairLaw`

`∫⁻ G d(designLaw) = |𝒞_{n_*}(□_{s-2})|⁻¹ ∑_x ∑_T π(T) ∫⁻ G(tuple_{x,T}) dP`, and the first and second
marginals of `designPairLaw` are `designLaw`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

/-- `∫⁻ G d(designLaw)` as the mean over the ambient cells `x` and the tuples `T`. -/
theorem pglaw_lintegral_designLaw (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {G : (Fin r → Mat d) → ℝ≥0∞} (hG : Measurable G) :
    haveI := neZero_of_model M
    haveI : Fintype (cellIndex d D.ambient (s - 2)) := (finite_cellIndex d _ _).fintype
    haveI : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) := fun _ ↦ (finite_cellIndex d _ _).fintype
    ∫⁻ U, G U ∂designLaw M D s hs =
      (Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞)⁻¹ * ∑ x : cellIndex d D.ambient (s - 2),
        ∑ T, D.law T * ∫⁻ ω, G (fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω) ∂M.P.toMeasure := by
  have := neZero_of_model M
  let : Fintype (cellIndex d D.ambient (s - 2)) := (finite_cellIndex d _ _).fintype
  let : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) := fun j ↦ (finite_cellIndex d _ _).fintype
  simp only [designLaw, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  exact lintegral_map hG (measurable_designTuple M D s hs x T)

/-- The same for the two copies. -/
theorem pglaw_lintegral_designPairLaw (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {G : (Fin r → Mat d) × (Fin r → Mat d) → ℝ≥0∞} (hG : Measurable G) :
    haveI := neZero_of_model M
    haveI : Fintype (cellIndex d D.ambient (s - 2)) := (finite_cellIndex d _ _).fintype
    haveI : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) := fun _ ↦ (finite_cellIndex d _ _).fintype
    ∫⁻ U, G U ∂designPairLaw M D s hs =
      (Nat.card (cellIndex d D.ambient (s - 2)) : ℝ≥0∞)⁻¹ * ∑ x : cellIndex d D.ambient (s - 2),
        ∑ T, D.law T * ∫⁻ ω, G ((fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω.1), (fun j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
          (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
            (D.slot j)) ω.2)) ∂(M.P.toMeasure.prod M.P.toMeasure) := by
  have := neZero_of_model M
  let : Fintype (cellIndex d D.ambient (s - 2)) := (finite_cellIndex d _ _).fintype
  let : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) := fun j ↦ (finite_cellIndex d _ _).fintype
  simp only [designPairLaw, lintegral_smul_measure, lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  exact lintegral_map hG (((measurable_designTuple M D s hs x T).comp
    measurable_fst).prodMk ((measurable_designTuple M D s hs x T).comp measurable_snd))

/-- The first marginal of `designPairLaw` is `designLaw`. -/
theorem pglaw_lintegral_pair_fst (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {H : (Fin r → Mat d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ U, H U.1 ∂designPairLaw M D s hs = ∫⁻ U, H U ∂designLaw M D s hs := by
  have := neZero_of_model M
  rw [pglaw_lintegral_designPairLaw M D s hs (G := fun U ↦ H U.1) (hH.comp measurable_fst),
    pglaw_lintegral_designLaw M D s hs hH]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  exact (measurePreserving_fst (μ := M.P.toMeasure) (ν := M.P.toMeasure)).lintegral_comp
    (hH.comp (measurable_designTuple M D s hs x T))

/-- The second marginal of `designPairLaw` is `designLaw`. -/
theorem pglaw_lintegral_pair_snd (M : ABKModel d) (D : Design d r) (s : ℤ) (hs : D.ambient + 2 ≤ s)
    {H : (Fin r → Mat d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ U, H U.2 ∂designPairLaw M D s hs = ∫⁻ U, H U ∂designLaw M D s hs := by
  have := neZero_of_model M
  rw [pglaw_lintegral_designPairLaw M D s hs (G := fun U ↦ H U.2) (hH.comp measurable_snd),
    pglaw_lintegral_designLaw M D s hs hH]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  exact (measurePreserving_snd (μ := M.P.toMeasure) (ν := M.P.toMeasure)).lintegral_comp
    (hH.comp (measurable_designTuple M D s hs x T))

end IntermittentField
