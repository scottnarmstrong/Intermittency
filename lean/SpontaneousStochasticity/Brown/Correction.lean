module

public import SpontaneousStochasticity.Brown.Contraction
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Changing the discount after homogenizing the load

If the undiscounted scalar solution has load `f - λu`, the discrepancy from
the discounted scalar solution is obtained by applying `I - λR̄` to the
undiscounted comparison error.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent
open ZeroTraceSobolev
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} [NeZero d]

/-- The undiscounted scalar solution of the shifted load gives the
one-factor resolvent identity of §9. -/
theorem brownianDirichlet_shift_correction
    (z : Vec d) (r : ℝ) (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (u f : ScalarL2 (openCube z r)) :
    let Q := openCube z r
    let B : ScalarL2 Q →L[ℝ] ScalarL2 Q := toL2.comp (brownianDirichlet z r sigma hlam)
    let w := f - lam • u
    let v := toL2 (brownianDirichlet z r sigma (le_refl 0) w)
    u - B f = (u - v) - lam • B (u - v) := by
  intro Q B w v
  let V := brownianDirichlet z r sigma (le_refl 0) w
  have hw := (brownianDirichlet_weak_iff z r sigma (le_refl 0) w V).2 rfl
  have hv : IsAlphaShiftedWeakSolution (fun _ => sigma.1 • (1 : Mat d))
      Q lam (f - lam • (u - v)) V := by
    intro test
    have htest := hw test
    simp only [zero_mul, zero_add] at htest
    change lam * inner ℝ v (toL2 test) + _ = _
    rw [htest]
    change lam * inner ℝ v (toL2 test) + inner ℝ (f - lam • u) (toL2 test) = _
    simp only [inner_sub_left, real_inner_smul_left]
    ring
  have hv' := (brownianDirichlet_weak_iff z r sigma hlam (f - lam • (u - v)) V).1 hv
  have hval : v = B f - lam • B (u - v) := by
    have h := congrArg (toL2 (U := Q)) hv'
    change v = B (f - lam • (u - v)) at h
    simpa only [map_sub, map_smul] using h
  calc
    u - B f = u - (v + lam • B (u - v)) :=
      congrArg (u - ·) (eq_sub_iff_add_eq.mp hval).symm
    _ = _ := by abel

/-- The correction costs a factor of at most two in the essential supremum norm. -/
theorem brownianDirichlet_shift_correction_bound
    (z : Vec d) (r : ℝ) (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (u f : ScalarL2 (openCube z r)) :
    let Q := openCube z r
    let mu := volume.restrict Q
    let B : ScalarL2 Q →L[ℝ] ScalarL2 Q := toL2.comp (brownianDirichlet z r sigma hlam.le)
    let w := f - lam • u
    let v := toL2 (brownianDirichlet z r sigma (le_refl 0) w)
    MemLp ⇑(u - v) ∞ mu →
      lpNorm ⇑(lam • u - lam • B f) ∞ mu ≤ 2 * lam * lpNorm ⇑(u - v) ∞ mu := by
  intro Q mu B w v hdiff
  have h := (brownianDirichlet_discounted_contract z r sigma hlam (u - v) hdiff).2
  change lpNorm ⇑(lam • B (u - v)) ∞ mu ≤ _ at h
  have he : u - B f = (u - v) - lam • B (u - v) :=
    brownianDirichlet_shift_correction z r sigma hlam.le u f
  rw [← smul_sub, brownian_lpNorm_smul, abs_of_pos hlam, he]
  calc
    _ ≤ lam * (lpNorm ⇑(u - v) ∞ mu + lpNorm ⇑(lam • B (u - v)) ∞ mu) :=
      mul_le_mul_of_nonneg_left (brownian_lpNorm_sub_le _ _ hdiff) hlam.le
    _ ≤ lam * (lpNorm ⇑(u - v) ∞ mu + lpNorm ⇑(u - v) ∞ mu) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h) hlam.le
    _ = _ := by ring

end SpontaneousStochasticity.Brown
