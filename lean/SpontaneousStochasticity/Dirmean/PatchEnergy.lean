module

public import SpontaneousStochasticity.Dirmean.CellTiling
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Summing the interior energies over overlapping patches -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory

private theorem dirichlet_setIntegral_overlap {d : ℕ} (T : Finset (Fin d → ℤ)) (m : ℤ)
    (Q : Set (Vec d)) {g : Vec d → ℝ}
    (hg : IntegrableOn g Q) (hgn : ∀ x, 0 ≤ g x)
    (hsub : ∀ l ∈ T, openCube ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ))
      ((3 : ℝ) ^ (m + 2)) ⊆ Q) :
    let V := fun l : Fin d → ℤ =>
      openCube ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)) ((3 : ℝ) ^ (m + 2))
    (∑ l ∈ T, ∫ x in V l, g x) ≤ (29 : ℝ) ^ d * ∫ x in Q, g x := by
  classical
  intro V
  have hm (l : Fin d → ℤ) : MeasurableSet (V l) :=
    (Resolvent.killed_openCube_domain _ _).isOpen.measurableSet
  have he (l) (hl : l ∈ T) : (volume.restrict Q).restrict (V l) = volume.restrict (V l) := by
    rw [Measure.restrict_restrict (hm l), Set.inter_eq_left.mpr (hsub l hl)]
  have hi (l) (hl : l ∈ T) : Integrable ((V l).indicator g) (volume.restrict Q) := by
    apply (integrable_indicator_iff (hm l)).2
    rw [IntegrableOn, he l hl]
    exact hg.mono_set (hsub l hl)
  have heq : (∑ l ∈ T, ∫ x in V l, g x) =
      ∫ x in Q, (∑ l ∈ T, (V l).indicator g x) := by
    rw [integral_finsetSum T hi]
    apply Finset.sum_congr rfl
    intro l hl
    rw [integral_indicator (hm l), he l hl]
  rw [heq, ← integral_const_mul]
  apply integral_mono (by
    simpa only [Finset.sum_apply] using (integrable_finsetSum T hi)) (hg.const_mul _)
  intro x
  have hcount : ((T.filter fun l => x ∈ V l).card : ℝ) ≤ (29 : ℝ) ^ d := by
    exact_mod_cast dirichlet_patch_overlap_bound T m x
  have hsum : (∑ l ∈ T, (V l).indicator g x) =
      ((T.filter fun l => x ∈ V l).card : ℝ) * g x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => Set.indicator_apply _ _ _
  change (∑ l ∈ T, (V l).indicator g x) ≤ (29 : ℝ) ^ d * g x
  rw [hsum]
  exact mul_le_mul_of_nonneg_right hcount (hgn x)

/-- Bounded overlap controls the sum of squared normalized gradient energies by
the outer squared energy times the volume ratio. -/
theorem dirichlet_sum_patch_energy_sq {d : ℕ} (T : Finset (Fin d → ℤ)) (m : ℤ)
    {Q : Set (Vec d)} (hvol : 0 < (volume Q).toReal) (w : H1Function Q) {ν σ : ℝ}
    (hν : 0 ≤ ν) (hσ : 0 < σ)
    (hsub : ∀ l ∈ T, openCube ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ))
      ((3 : ℝ) ^ (m + 2)) ⊆ Q) :
    let V := fun l : Fin d → ℤ =>
      openCube ((3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)) ((3 : ℝ) ^ (m + 2))
    let v := ((3 : ℝ) ^ (m + 2)) ^ d
    (∑ l ∈ T, (Interfaces.Energy.blockNormalizedEnergy ν σ (V l) w.grad) ^ (2 : ℕ)) ≤
      ((29 : ℝ) ^ d * ((volume Q).toReal / v)) *
        (Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad) ^ (2 : ℕ) := by
  intro V v
  let g := fun x => vecNormSq (w.grad x)
  have hg : IntegrableOn g Q := integrableOn_vecDot_of_memVectorL2
    w.grad_memVectorL2 w.grad_memVectorL2
  have hgn (x : Vec d) : 0 ≤ g x := by
    change 0 ≤ vecDot (w.grad x) (w.grad x)
    rw [← HilbertVec.toVec_ofVec (w.grad x), ← HilbertVec.norm_sq_eq_vecDot]
    positivity
  have hsp := dirichlet_setIntegral_overlap T m Q hg hgn hsub
  have hVl (l) : (volume (V l)).toReal = v := by
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have he (l) (hl : l ∈ T) :
      (Interfaces.Energy.blockNormalizedEnergy ν σ (V l) w.grad) ^ (2 : ℕ) =
        (ν / σ) * (v⁻¹ * ∫ x in V l, g x) := by
    have hh := dirichlet_blockEnergy_sq hν hσ
      (w.restrict (Resolvent.killed_openCube_domain _ _).isOpen (hsub l hl))
    change σ * (Interfaces.Energy.blockNormalizedEnergy ν σ (V l) w.grad) ^ (2 : ℕ) =
      ν * volumeAverage (V l) g at hh
    rw [volumeAverage, hVl] at hh
    apply (mul_left_cancel₀ hσ.ne')
    rw [← mul_assoc, mul_div_cancel₀ _ hσ.ne', hh]
  have houter := dirichlet_blockEnergy_sq hν hσ w
  change σ * (Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad) ^ (2 : ℕ) =
    ν * ((volume Q).toReal⁻¹ * ∫ x in Q, g x) at houter
  have houter' : ν / σ * (∫ x in Q, g x) =
      (volume Q).toReal * (Interfaces.Energy.blockNormalizedEnergy ν σ Q w.grad) ^ (2 : ℕ) := by
    calc
      _ = ((volume Q).toReal / σ) * (ν * ((volume Q).toReal⁻¹ * ∫ x in Q, g x)) := by
        field_simp [hvol.ne', hσ.ne']
      _ = _ := by rw [← houter]; field_simp [hσ.ne']
  calc
    _ = (ν / σ * v⁻¹) * (∑ l ∈ T, ∫ x in V l, g x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl => (he l hl).trans (mul_assoc ..).symm
    _ ≤ (ν / σ * v⁻¹) * ((29 : ℝ) ^ d * ∫ x in Q, g x) :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = (29 : ℝ) ^ d * v⁻¹ * (ν / σ * (∫ x in Q, g x)) := by ring
    _ = _ := by rw [houter']; ring

end SpontaneousStochasticity.Dirmean
