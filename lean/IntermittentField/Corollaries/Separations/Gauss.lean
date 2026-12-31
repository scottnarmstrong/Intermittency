module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! # A nonzero Gaussian sum is almost surely nonzero

For independent standard Gaussian vectors `G l` in `ℝ^d` (`d ≥ 1`) and a nonempty finite set `L` of
indices, `∑_{l∈L} G l ≠ 0` almost surely (`06-genealogy.tex:148`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace IntermittentField

variable {d : ℕ}

/-- The sum of the coordinates `G l` over a nonempty finite set `L` is a.s. nonzero. -/
theorem crsepn_ae_sum_ne_zero [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Finset ι) (hL : L.Nonempty) :
    ∀ᵐ G : ι → Fin d → ℝ ∂Measure.pi (fun _ : ι ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1),
      ∑ l ∈ L, G l ≠ 0 := by
  obtain ⟨l₀, hl₀⟩ := hL
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 with hγ
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass γ := Measure.pi_nullSingletonClass (0 : Fin d)
  have : NullSingletonClass (Measure.pi fun _ : {i // i = l₀} ↦ γ) :=
    Measure.pi_nullSingletonClass (⟨l₀, rfl⟩ : {i // i = l₀})
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Fin d → ℝ) (fun i ↦ i = l₀)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ γ) (fun i ↦ i = l₀)
  set s : Set (({i // i = l₀} → Fin d → ℝ) × ({i // ¬ i = l₀} → Fin d → ℝ)) :=
    {q | ∑ l ∈ L, e.symm q l = 0} with hs
  have hsm : MeasurableSet s := by
    refine measurableSet_eq_fun ?_ measurable_const
    exact Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).comp e.symm.measurable
  have hnull : (Measure.pi fun _ : ι ↦ γ) (e ⁻¹' s) = 0 := by
    rw [hmp.measure_preimage_equiv, Measure.prod_apply_symm hsm]
    have hsec : ∀ y, (Measure.pi fun _ : {i // i = l₀} ↦ γ)
        ((fun x ↦ (x, y)) ⁻¹' s) = 0 := fun y ↦ by
      refine Set.Subsingleton.measure_zero (fun x hx x' hx' ↦ ?_) _
      simp only [hs, Set.mem_preimage, Set.mem_ofPred_eq] at hx hx'
      have key : ∀ x : {i // i = l₀} → Fin d → ℝ, ∑ l ∈ L, e.symm (x, y) l =
          x ⟨l₀, rfl⟩ + ∑ l ∈ L.erase l₀, e.symm (x, y) l := fun x ↦ by
        rw [← Finset.add_sum_erase _ _ hl₀]
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      have key2 : ∀ l ∈ L.erase l₀, e.symm (x, y) l = e.symm (x', y) l := fun l hl ↦ by
        have : ¬ l = l₀ := (Finset.mem_erase.1 hl).1
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, this]
      rw [key, Finset.sum_congr rfl key2] at hx
      rw [key] at hx'
      funext ⟨i, hi⟩
      subst hi
      exact add_right_cancel (hx.trans hx'.symm)
    refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
    convert hsec y
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with G hG
  simpa [hs] using hG

end IntermittentField
