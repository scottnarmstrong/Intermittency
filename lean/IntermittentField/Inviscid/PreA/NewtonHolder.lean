module

public import IntermittentField.Inviscid.PreA.Adjoint
public import SpontaneousStochasticity.Perturb.HolderCalculus
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # The Hölder seminorms of the Newtonian lift of a bounded load -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open SpontaneousStochasticity SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The Newtonian lift `G` of a load bounded by one on the unit cube is Euclidean `θ`-Hölder
on the closed cube, for every `θ ∈ (0,1)`, with constant `K/(1-θ)` and `K` dimensional. -/
theorem ivpre_newton_holder (hd : 2 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ g : Vec d → ℝ,
    MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) →
    lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
    ∀ x ∈ closure (openCube (0 : Vec d) 1), ∀ z ∈ closure (openCube (0 : Vec d) 1),
      euclideanDist (WithLp.ofLp (newtonField 0 1 g x)) (WithLp.ofLp (newtonField 0 1 g z)) ≤
        K / (1 - θ) * euclideanDist x z ^ θ := by
  obtain ⟨C, hC, h⟩ := newtonian_field d hd
  refine ⟨C, hC, fun θ hθ hθ1 g hg hg1 x hx z hz ↦ ?_⟩
  rw [ivpre_cube_eq_openCube] at hg hg1
  have H := (h 0 0 g hg).2.2.2 θ hθ hθ1 x hx z hz
  simp only [zpow_zero, Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at H
  have e1 (a b : Vec d) : euclideanDist a b = ‖(WithLp.toLp 2 (a - b) : EuclideanSpace ℝ (Fin d))‖ := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
  rw [e1, e1]
  have hn : (0 : ℝ) ≤ ‖(WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ ^ θ :=
    Real.rpow_nonneg (norm_nonneg _) _
  refine le_trans (le_of_eq rfl) (H.trans ?_)
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg1 (by have := sub_pos.2 hθ1; positivity : 0 ≤ C / (1 - θ) * 1)) hn
  exact this.trans (le_of_eq (by ring))

end IntermittentField
