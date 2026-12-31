module

public import IntermittentField.Inviscid.Sobolev.Energy.Approx
import IntermittentField.Inviscid.Sobolev.Energy.Eval

/-!
# Real parts of the bilinear and sesquilinear pairings agree on real functions

`sections/07-inviscid.tex:244`. For `Z ∈ L²` and a real `g ∈ H^θ` with compact support
(`J^θ g = p`), `Re ∫ Z p = Re ⟪Z, p⟫` (`ivsob_re_pairing`): true for smooth `g`
(`ivsob_dist_re_eval`), and both sides are continuous in `p`.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization
open scoped ComplexInnerProductSpace

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- **`Re ∫ Z p = Re ⟪Z, p⟫`** for `p = J^θ g`, `g` real with compact support (07:244). -/
theorem ivsob_re_pairing {θ : ℝ} (Z : L2 d) {g : Vec d → ℝ} (hgc : HasCompactSupport g) (v p : L2 d)
    (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (g (WithLp.ofLp x)))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution p) :
    (∫ x, Z x * p x).re = (⟪Z, p⟫ : ℂ).re := by
  obtain ⟨φ, S, V, h, hlim⟩ := ivsob_approx θ isOpen_univ hgc (Set.subset_univ _) v p hv hp
  let e : (Eucl d) ≃ₜ Vec d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hJ : besselPotential (Eucl d) ℂ (-θ) (besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistribution Z)) =
      Lp.toTemperedDistribution Z := (besselPotential_neg_apply_eq_iff θ _ _).2 rfl
  have hk k : (∫ x, Z x * V k x).re = (⟪Z, V k⟫ : ℂ).re := by
    have := ivsob_dist_re_eval hJ (φ := fun x ↦ φ k (WithLp.ofLp x))
      ((h k).1.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff)
      ((h k).2.1.comp_homeomorph e) (h k).2.2.2.1 (h k).2.2.2.2
    rw [← this.1, this.2]
  have h1 : Tendsto (fun k ↦ (∫ x, Z x * V k x).re) atTop (𝓝 (∫ x, Z x * p x).re) := by
    simp only [ivsob_integral_eq_inner]
    exact (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hlim)
  have h2 : Tendsto (fun k ↦ (⟪Z, V k⟫ : ℂ).re) atTop (𝓝 (⟪Z, p⟫ : ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hlim)
  exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hk k).symm)
end IntermittentField
