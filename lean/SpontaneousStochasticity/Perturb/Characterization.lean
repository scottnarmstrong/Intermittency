module

public import SpontaneousStochasticity.Perturb.Depth
public import SpontaneousStochasticity.Perturb.SmoothData
public import SpontaneousStochasticity.Classical.CampanatoAverages
public import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # The spatial formulas for the aggregate depth and perturbation size -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization Homogenization.Book.Ch02 Set MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLatticeAt)
open scoped NNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The finite enumeration computes exactly the supremum over spatial grid
points in the paper. -/
theorem perturbDepth_eq_spatial_sup {gamma cstar : ℝ} {μ : ProbabilityMeasure (ShellSequence d)}
    (hμ : ShellLaw d gamma cstar μ) (nu : {r : ℝ // 0 < r})
    (Creg : ℝ) (m : ℤ) (ω : ShellSequence d) :
    perturbDepth hμ nu Creg m ω =
      ⨆ l : ℕ, ⨆ y ∈ triadicLatticeAt (0 : Vec d) ((3 : ℝ) ^ (m - (l : ℤ) - 2)),
        ⨆ _ : y ∈ openCube 0 ((3 : ℝ) ^ (m + 2)),
          CutoffRegularity.localCutoffDepth hμ nu (1 - Creg * Real.sqrt gamma)
            Creg (m - (l : ℤ)) m y ω - ((perturbDepthSlope d Creg * l : ℕ) : ℕ∞) := by
  unfold perturbDepth
  apply iSup_congr
  intro l
  let j := m - (l : ℤ) - 2
  apply le_antisymm
  · apply iSup_le
    intro v
    have hv : triadicLatticePoint j v.1 ∈ triadicLatticeAt (0 : Vec d) ((3 : ℝ) ^ j) :=
      (Gridholder.gridholder_mem_lattice_iff_exists_index 0 _ j).2 ⟨v.1, (zero_add _).symm⟩
    exact le_iSup_of_le (triadicLatticePoint j v.1) (le_iSup_of_le hv
      (le_iSup_of_le (mem_perturbGrid_iff.mp v.2) le_rfl))
  · apply iSup_le
    intro y
    apply iSup_le
    intro hy
    apply iSup_le
    intro hQ
    obtain ⟨v, rfl⟩ := (Gridholder.gridholder_mem_lattice_iff_exists_index 0 y j).mp hy
    rw [zero_add] at hQ ⊢
    exact le_iSup_of_le ⟨v, mem_perturbGrid_iff.mpr hQ⟩ le_rfl

private theorem perturb_sSup_insert_zero_eq_iSup {ι : Type*} (f : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (hbd : BddAbove (range f)) :
    sSup (insert 0 (range f)) = ⨆ i, f i := by
  classical
  by_cases h : Nonempty ι
  · let : Nonempty ι := h
    obtain ⟨i⟩ := h
    have hI : 0 ≤ ⨆ i, f i := (h₀ i).trans (le_ciSup hbd i)
    have hB : BddAbove (insert 0 (range f)) := bddAbove_insert.mpr hbd
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) ?_
    · rintro a (rfl | ⟨j, rfl⟩)
      · exact hI
      · exact le_ciSup hbd j
    · exact ciSup_le fun j => le_csSup hB (mem_insert_of_mem _ (mem_range_self j))
  · let : IsEmpty ι := not_nonempty_iff.mp h
    rw [iSup_of_empty', range_eq_empty, Real.sSup_empty]
    simp

private theorem perturb_deriv_values_range (U : Set (Vec d))
    (D : Vec d → ShellField.MatrixDerivative d) :
    {a | ∃ x ∈ U, a = ShellField.matrixDerivativeNorm (D x)} =
      range (fun x : U => ShellField.matrixDerivativeNorm (D x.1)) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

private theorem perturb_deriv_quotients_range (U : Set (Vec d))
    (D : Vec d → ShellField.MatrixDerivative d) :
    {a | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        a = ShellField.matrixDerivativeNorm (D x - D y) / vecNorm (x - y)} =
      range (fun xy : {xy : U × U // xy.1 ≠ xy.2} =>
        ShellField.matrixDerivativeNorm (D xy.1.1.1 - D xy.1.2.1) /
          euclideanDist xy.1.1.1 xy.1.2.1) := by
  ext a
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), fun he => hxy (congrArg Subtype.val he)⟩, ?_⟩
    change _ / euclideanNorm (x - y) = _ / vecNorm (x - y)
    rw [Viscous.viscous_vecNorm_eq_euclideanNorm]
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    refine ⟨x.1, x.2, y.1, y.2, fun he => hxy (Subtype.ext he), ?_⟩
    change _ / euclideanNorm (x.1 - y.1) = _ / vecNorm (x.1 - y.1)
    rw [Viscous.viscous_vecNorm_eq_euclideanNorm]

/-- The derivative size uses the supremum over the cube for its first term
and over distinct point pairs for its second term. -/
theorem perturbSize_eq_spatial_sup (m : ℤ) (z : Vec d) (s : ℝ) (h : CoeffField d)
    (hLip : ∃ J : ℝ≥0,
      LipschitzOnWith J (fderivWithin ℝ h (closure (openCube z ((3 : ℝ) ^ (m + 2)))))
        (closure (openCube z ((3 : ℝ) ^ (m + 2))))) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let D := fderivWithin ℝ h (closure U)
    perturbSize m z s h =
      s⁻¹ * ((3 : ℝ) ^ m * (⨆ x : U, ShellField.matrixDerivativeNorm (D x.1)) +
        (3 : ℝ) ^ (2 * m) *
          (⨆ xy : {xy : U × U // xy.1 ≠ xy.2},
            ShellField.matrixDerivativeNorm (D xy.1.1.1 - D xy.1.2.1) /
              euclideanDist xy.1.1.1 xy.1.2.1)) := by
  intro U D
  obtain ⟨hDc, J, hJ, hL⟩ := perturb_smooth_derivatives hLip
  obtain ⟨_, _, hval, hdlip⟩ := perturb_deriv_bounds (by positivity) hJ hDc hL
  let f (x : U) := ShellField.matrixDerivativeNorm (D x.1)
  have hf : BddAbove (range f) := ⟨perturbDerivSize U D, by
    rintro a ⟨x, rfl⟩
    exact hval x.1 x.2⟩
  let g (xy : {xy : U × U // xy.1 ≠ xy.2}) :=
    ShellField.matrixDerivativeNorm (D xy.1.1.1 - D xy.1.2.1) /
      euclideanDist xy.1.1.1 xy.1.2.1
  have hg : BddAbove (range g) := ⟨perturbDerivLip U D, by
    rintro a ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    have hne : x.1 ≠ y.1 := fun hh => hxy (Subtype.ext hh)
    have hp : 0 < euclideanDist x.1 y.1 :=
      lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hne))
    apply (div_le_iff₀ hp).mpr
    change ShellField.matrixDerivativeNorm (D x.1 - D y.1) ≤ _ * euclideanNorm (x.1 - y.1)
    rw [← Viscous.viscous_vecNorm_eq_euclideanNorm]
    exact hdlip x.1 x.2 y.1 y.2⟩
  have f₁ : perturbDerivSize U D = ⨆ x, f x := by
    rw [← perturb_sSup_insert_zero_eq_iSup f (fun _ => ShellField.matrixDerivativeNorm_nonneg _) hf]
    rw [perturbDerivSize, perturb_deriv_values_range]
  have g₁ : perturbDerivLip U D = ⨆ xy, g xy := by
    rw [← perturb_sSup_insert_zero_eq_iSup g
      (fun _ => div_nonneg (ShellField.matrixDerivativeNorm_nonneg _) (euclideanDist_nonneg _ _)) hg]
    rw [perturbDerivLip, perturb_deriv_quotients_range]
  change s⁻¹ * ((3 : ℝ) ^ m * perturbDerivSize U D + (3 : ℝ) ^ (2 * m) * perturbDerivLip U D) = _
  rw [f₁, g₁]

end SpontaneousStochasticity.Perturb
