module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.cellOf
public import Mathlib.Probability.Independence.Basic
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Split.Start.Dens

/-! # The remark at `06:34` for the product space `Vec d × Ω` (Step 4 of Lemma 9.2, `06:84`)

For the starting point `U ∼ μ` (density at most `K |□_{s-2}|⁻¹`, `U + r ∈ □_{s-2}` a.s.) independent of the shells,
the expectation of `F(cell of U + r, ω)` is at most `K` times the expected cell average of `F(·, ω)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem gnsplit_lintegral_cell_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K) {n s : ℤ} (hn : n ≤ s - 2)
    (hdens : μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (s - 2))) •
      volume.restrict (cube (0 : Vec d) (s - 2)))
    (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2))
    (F : (Fin d → ℤ) → Ω → ℝ) (hF : ∀ y, AEMeasurable (F y) P) (hF0 : ∀ y w, 0 ≤ F y w) :
    ∫⁻ p, ENNReal.ofReal (F (cellOf n (p.1 + r)) p.2) ∂μ.prod P ≤
      ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω) ∂P := by
  have hx : Measurable fun p : Vec d × Ω ↦ p.1 + r := measurable_fst.add_const r
  have hmap : (μ.prod P).map (fun p : Vec d × Ω ↦ p.1 + r) = μ.map (· + r) := by
    rw [show (fun p : Vec d × Ω ↦ p.1 + r) = (· + r) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_add_const r) measurable_fst, Measure.map_fst_prod]
    simp
  have hmap2 : (μ.prod P).map (Prod.snd : Vec d × Ω → Ω) = P := by
    rw [Measure.map_snd_prod]; simp
  have := gndesc_lintegral_point (P := μ.prod P) (x := fun p : Vec d × Ω ↦ p.1 + r) (Y := Prod.snd) hx
    measurable_snd (indepFun_prod (X := (· + r)) (Y := id) (measurable_add_const r) measurable_id) hK hn
    (by rw [hmap]; exact gnsplit_map_add_dens hdens r hr) F (by rw [hmap2]; exact hF) hF0
  refine this.trans (le_of_eq ?_)
  congr 1
  have hg : AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω)) P := by
    exact (gndesc_aemeasurable_cellAvg (finite_cellIndex d n (s - 2)) fun y ↦ hF (y : Fin d → ℤ)).ennreal_ofReal
  have := lintegral_map' (μ := μ.prod P)
    (f := fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω)) (g := Prod.snd)
    (by rw [hmap2]; exact hg) measurable_snd.aemeasurable
  rw [hmap2] at this
  exact this.symm

/-- The remark at `06:34` for the starting point: `E F(cell of U + r, ω) ≤ K E ⨍_Q F(Q, ω)`, for `F ≥ 0` measurable
on the cells `Q ∈ 𝒞_n(□_{s-2})`. -/
theorem gnsplit_lintegral_cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Vec d)} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K) {n s : ℤ} (hn : n ≤ s - 2)
    (hdens : μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (s - 2))) •
      volume.restrict (cube (0 : Vec d) (s - 2)))
    (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2))
    (F : (Fin d → ℤ) → Ω → ℝ) (hF : ∀ y ∈ cellIndex d n (s - 2), AEMeasurable (F y) P)
    (hF0 : ∀ y w, 0 ≤ F y w) :
    ∫⁻ p, ENNReal.ofReal (F (cellOf n (p.1 + r)) p.2) ∂μ.prod P ≤
      ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω) ∂P := by
  classical
  have h := gnsplit_lintegral_cell_aux hK hn hdens r hr
    (fun y ω ↦ if y ∈ cellIndex d n (s - 2) then F y ω else 0)
    (fun y ↦ by
      by_cases hy : y ∈ cellIndex d n (s - 2)
      · simpa [hy] using hF y hy
      · simp [hy])
    (fun y w ↦ by by_cases hy : y ∈ cellIndex d n (s - 2) <;> simp [hy, hF0])
  have e : ∀ᵐ p ∂μ.prod P, (if cellOf n (p.1 + r) ∈ cellIndex d n (s - 2) then F (cellOf n (p.1 + r)) p.2 else 0) =
      F (cellOf n (p.1 + r)) p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with p hp
    simp [gndesc_cellOf_mem hn hp]
  rw [lintegral_congr_ae (by filter_upwards [e] with p hp using by rw [hp])] at h
  simpa using h

end IntermittentField
