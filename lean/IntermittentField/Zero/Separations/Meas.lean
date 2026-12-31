module

public import IntermittentField.Corollaries.Separations.Integrand
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic

/-! # The integrand of Corollary 3.11 for a general measurable family of cell matrices (09:6)

`zsepF` is the integrand `1_𝒢 ψ((C_{Q_i})_i)` of `crsepnF` with the cell matrices `C` an arbitrary family
indexed by the cell index; it is jointly measurable in `(ω, x₁, G)` when `C` is jointly measurable in
(cell index, `ω`). `zsepMk` is a jointly measurable version of a family which is a.e. measurable in `ω`
for each cell index.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- `1_{x₁ + r_j ∈ □_{m-2} ∀ j} ψ((C_{Q_i})_i)`, `Q_i` the cell of scale `n` of `x₁ + r_i`. -/
@[expose] def zsepF [NeZero d] (Φ : Fin r → ℝ → ℝ) (ξ : Vec d) (m n : ℤ) (s : Fin (r - 1) → ℤ)
    (C : (Fin d → ℤ) → Ω → Mat d) (ω : Ω) (x₁ : Vec d) (G : Fin (r - 1) → Vec d) : ℝ :=
  if ∀ j : Fin r, x₁ + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2) then
    crsepnPsi Φ ξ (fun i ↦ C (cellOf n (x₁ + crsepnOff s G i)) ω)
  else 0

omit [MeasurableSpace Ω] in
theorem zsepF_abs_le [NeZero d] {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ)
    (ξ : Vec d) (m n : ℤ) (s : Fin (r - 1) → ℤ) (C : (Fin d → ℤ) → Ω → Mat d) (ω : Ω)
    (x₁ : Vec d) (G : Fin (r - 1) → Vec d) : |zsepF Φ ξ m n s C ω x₁ G| ≤ |CΦ| ^ r := by
  unfold zsepF
  split_ifs
  · exact crsepnPsi_abs_le hΦb ξ _
  · simp

theorem measurable_zsepF [NeZero d] {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} (hΦb : ∀ i x, |Φ i x| ≤ CΦ)
    (hΦc : ∀ i, Continuous (Φ i)) (ξ : Vec d) (m n : ℤ) (s : Fin (r - 1) → ℤ)
    {C : (Fin d → ℤ) → Ω → Mat d} (hC : Measurable fun p : (Fin d → ℤ) × Ω ↦ C p.1 p.2) :
    Measurable fun p : Ω × Vec d × (Fin (r - 1) → Vec d) ↦ zsepF Φ ξ m n s C p.1 p.2.1 p.2.2 := by
  have hx : ∀ j : Fin r, Measurable fun p : Ω × Vec d × (Fin (r - 1) → Vec d) ↦
      p.2.1 + crsepnOff s p.2.2 j := fun j ↦
    (measurable_fst.comp measurable_snd).add
      ((measurable_crsepnOff s j).comp (measurable_snd.comp measurable_snd))
  have hset : MeasurableSet {p : Ω × Vec d × (Fin (r - 1) → Vec d) |
      ∀ j : Fin r, p.2.1 + crsepnOff s p.2.2 j ∈ cube (0 : Vec d) (m - 2)} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ hx j (gnsplit_measurableSet_cube _ _)
  have hmat : Measurable fun p : Ω × Vec d × (Fin (r - 1) → Vec d) ↦
      (fun i ↦ C (cellOf n (p.2.1 + crsepnOff s p.2.2 i)) p.1) :=
    measurable_pi_iff.2 fun i ↦
      hC.comp (((gndesc_measurable_cellOf n).comp (hx i)).prodMk measurable_fst)
  unfold zsepF
  exact Measurable.ite hset ((continuous_crsepnPsi hΦb hΦc ξ).measurable.comp hmat) measurable_const

open Classical in
/-- A version of `f z` measurable in `(z, ω)` (and `0` where `f z` is not a.e. measurable). -/
@[expose] def zsepMk (P : Measure Ω) (f : (Fin d → ℤ) → Ω → Mat d) (z : Fin d → ℤ) (ω : Ω) : Mat d :=
  if h : AEMeasurable (f z) P then h.mk _ ω else 0

theorem measurable_zsepMk (P : Measure Ω) (f : (Fin d → ℤ) → Ω → Mat d) :
    Measurable fun p : (Fin d → ℤ) × Ω ↦ zsepMk P f p.1 p.2 := by
  refine measurable_from_prod_countable_right fun z ↦ ?_
  by_cases h : AEMeasurable (f z) P
  · simp only [zsepMk, h, dite_true]
    exact h.measurable_mk
  · simp only [zsepMk, h, dite_false]
    exact measurable_const

theorem zsepMk_ae (P : Measure Ω) (f : (Fin d → ℤ) → Ω → Mat d) (I : Set (Fin d → ℤ))
    (h : ∀ z ∈ I, AEMeasurable (f z) P) : ∀ᵐ ω ∂P, ∀ z ∈ I, zsepMk P f z ω = f z ω := by
  rw [ae_all_iff]
  intro z
  by_cases hz : z ∈ I
  · filter_upwards [(h z hz).ae_eq_mk] with ω hω _
    simpa only [zsepMk, h z hz, dite_true] using hω.symm
  · exact Filter.Eventually.of_forall fun ω h' ↦ absurd h' hz

end

end IntermittentField
