module

public import IntermittentField.Second.Frac.Comparison
import IntermittentField.Second.Frac.Energy
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Negative.Cells

/-!
# Scalar functions as vector fields `h e` and their intrinsic `H^s(D)` norms

A scalar function `h` is measured on `D` through the vector field `h e` for a unit vector `e`
(`fracFullNorm s 0 D (h e)`, which does not depend on the choice of `e`). If `h` has SS's Bessel
bound on `ℝ^d` then `‖h e‖_{W^{s,2}(D)} ≤ K C` (`sofrac_scalar_le`), and for `s ≤ s'` the norms on
`D` increase with the order (`sofrac_mono`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity
open scoped ENNReal Matrix

variable {d : ℕ}

/-- **Scalar functions with a Bessel bound on `D`.** For `0 < s < 1` there is `K = K(d, s)` such that
`HasSobolevNormLE s (𝟙_D h) C` gives `‖h e‖_{W^{s,2}(D)} ≤ K C` and a finite Gagliardo seminorm, for every
unit vector `e`. -/
theorem sofrac_scalar_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : Vec d → ℝ) (C : ℝ) (e : Vec d), e ⬝ᵥ e = 1 →
      HasSobolevNormLE s ((cube (0 : Vec d) 0).indicator h) C →
      fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≤ K * C := by
  obtain ⟨K, hK, H⟩ := sofrac_fullNorm_le (d := d) hs0 hs1
  refine ⟨K, hK, fun h C e he hC => ?_⟩
  have hae : (fun x ↦ h x • e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ (cube (0 : Vec d) 0).indicator h x • e :=
    ae_restrict_of_forall_mem ivneg_measurableSet_cube fun x hx => by simp [Set.indicator_of_mem hx]
  rw [sofrac_seminorm_congr hae, sofrac_fullNorm_congr hae]
  generalize (cube (0 : Vec d) 0).indicator h = h at hC
  have hn : ∑ i, e i ^ 2 = 1 := by simpa [dotProduct, sq] using he
  have hcomp i : HasSobolevNormLE s (fun x ↦ (h x • e) i) (|e i| * C + |0| * C) := by
    have := ivreg_hasSobolevNormLE_lin (e i) 0 hC hC
    convert this using 2
    simp [mul_comm]
  obtain ⟨H1, H2⟩ := H _ _ hcomp
  refine ⟨H1, H2.trans ?_⟩
  have : ∑ i, (|e i| * C + |(0 : ℝ)| * C) ^ 2 = C ^ 2 := by
    simp only [abs_zero, zero_mul, add_zero, mul_pow, sq_abs, ← Finset.sum_mul, hn, one_mul]
  rw [this, Real.sqrt_sq ((ivflux_bound_nonneg hC))]

end IntermittentField
