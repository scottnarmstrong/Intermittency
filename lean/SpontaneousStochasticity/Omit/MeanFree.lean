module

public import SpontaneousStochasticity.Omit.HessianPoincare
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Mathlib.MeasureTheory.Function.L2Space

/-! # Mean-free oscillation on the expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- Subtracting the spatial mean minimizes oscillation. Compared with
any other potential, the mean-free norm is at most the uncentered
difference plus the other potential's mean-free norm. -/
theorem omission_centered_oscillation_le {d : ℕ} {U : Set (Vec d)}
    (hpos : 0 < volume U) (hfin : volume U ≠ ⊤)
    {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    normalizedL2On U (fun x => f x - volumeAverage U f) ≤
      normalizedL2On U (fun x => f x - g x) + normalizedL2On U (fun x => g x - volumeAverage U g) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  have hf₂ : IntegrableOn (fun x => f x ^ 2) U :=
    by simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let c := volumeAverage U g
  have h := normalizedL2On_sub_average_le_sub_const hpos hfin (hf.integrable one_le_two) hf₂ c
  have he (x : Vec d) : f x - c = (f x - g x) + (g x - c) := by ring
  simp_rw [he] at h
  exact h.trans (normalizedL2On_add_le (hf.sub hg) (hg.sub (memLp_const c)))

/-- The box Poincaré estimate is bounded by the Euclidean gradient norm
in the normalized spatial L² convention. -/
theorem exists_omission_scalar_oscillation_gradient_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      let U := openCube z r
      ∀ f : H1Function U,
        normalizedL2On U (fun x => f.toFun x - volumeAverage U f.toFun) ≤
          C * r * normalizedL2On U (fun x => ‖HilbertVec.ofVec (f.grad x)‖) := by
  obtain ⟨C, hC, HC⟩ := exists_omission_hessian_poincare d
  refine ⟨C, hC, ?_⟩
  intro z r hr U f
  have hm : MemLp (fun x => HilbertVec.ofVec (f.grad x)) 2 (volume.restrict U) :=
    by
      rw [memLp_piLp_iff]
      exact f.gradMemL2
  exact HC z r hr f _ hm.norm (fun i => ae_of_all _ fun x => by
    rw [norm_norm]
    exact PiLp.norm_apply_le (HilbertVec.ofVec (f.grad x)) i)

end SpontaneousStochasticity.Omit
