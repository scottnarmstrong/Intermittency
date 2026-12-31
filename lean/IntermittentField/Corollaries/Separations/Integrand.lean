module

public import IntermittentField.Corollaries.Separations.Meas
public import IntermittentField.Corollaries.Separations.Pair
public import IntermittentField.Corollaries.Separations.Psi
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic

/-! # The integrand of Corollary 3.11 with the measurable version of the cell matrices

`crsepnF` is `1_{x_j ∈ □_{m-2} ∀ j} ψ((𝔹_{Q_i})_i)` with `Q_i` the cell of `x_i = x₁ + r_i`, as a
function of `(ω, x₁, G)`; it is bounded and jointly measurable.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

open Classical in
/-- `1_{x_j ∈ □_M ∀ j} ψ((𝔹_{Q_i})_i)`, `Q_i` the cell of scale `n` of `x₁ + r_i`. -/
@[expose] def crsepnF [NeZero d] (M : ABKModel d) (Φ : Fin r → ℝ → ℝ) (ξ : Vec d) (m n : ℤ)
    (s : Fin (r - 1) → ℤ) (ω : ℤ → ShellField d) (x₁ : Vec d) (G : Fin (r - 1) → Vec d) : ℝ :=
  if ∀ j : Fin r, x₁ + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2) then
    crsepnPsi Φ ξ (fun i ↦ crsepnC M m n (cellOf n (x₁ + crsepnOff s G i)) ω)
  else 0

theorem crsepnF_abs_le [NeZero d] {M : ABKModel d} {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ}
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (ξ : Vec d) (m n : ℤ) (s : Fin (r - 1) → ℤ) (ω : ℤ → ShellField d)
    (x₁ : Vec d) (G : Fin (r - 1) → Vec d) : |crsepnF M Φ ξ m n s ω x₁ G| ≤ |CΦ| ^ r := by
  unfold crsepnF
  split_ifs
  · exact crsepnPsi_abs_le hΦb ξ _
  · simp

theorem measurable_crsepnOff (s : Fin (r - 1) → ℤ) (j : Fin r) :
    Measurable fun G : Fin (r - 1) → Vec d ↦ crsepnOff s G j := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  simp only [crsepnOff, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_) _
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  · exact measurable_const

theorem measurable_crsepnF [NeZero d] {M : ABKModel d} {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ}
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦc : ∀ i, Continuous (Φ i)) (ξ : Vec d) (m n : ℤ)
    (s : Fin (r - 1) → ℤ) :
    Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦
      crsepnF M Φ ξ m n s p.1 p.2.1 p.2.2 := by
  have hx : ∀ j : Fin r, Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦
      p.2.1 + crsepnOff s p.2.2 j := fun j ↦ by
    have h1 : Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦ p.2.1 :=
      measurable_fst.comp measurable_snd
    have h2 : Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦
        crsepnOff s p.2.2 j := (measurable_crsepnOff s j).comp (measurable_snd.comp measurable_snd)
    exact h1.add h2
  have hset : MeasurableSet {p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) |
      ∀ j : Fin r, p.2.1 + crsepnOff s p.2.2 j ∈ cube (0 : Vec d) (m - 2)} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ hx j (gnsplit_measurableSet_cube _ _)
  have hmat : Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦
      (fun i ↦ crsepnC M m n (cellOf n (p.2.1 + crsepnOff s p.2.2 i)) p.1) :=
    measurable_pi_iff.2 fun i ↦ by
      have h1 : Measurable fun p : (ℤ → ShellField d) × Vec d × (Fin (r - 1) → Vec d) ↦
          cellOf n (p.2.1 + crsepnOff s p.2.2 i) := (gndesc_measurable_cellOf n).comp (hx i)
      have h2 := (crsepnC_measurable M m n).comp (h1.prodMk measurable_fst)
      exact h2
  have hpsi := (continuous_crsepnPsi hΦb hΦc ξ).measurable.comp hmat
  unfold crsepnF
  exact Measurable.ite hset hpsi measurable_const

end

end IntermittentField
